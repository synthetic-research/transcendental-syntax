import Experiments.CaseTyped.HubChains
import Experiments.CaseTyped.CopyLaw
import Experiments.CaseTyped.PointBiorthogonals

/-!
# R_c⁺: the executions of D-5's `×` form

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves what D-5's `×` form needs of its
constructions, for every execution, every principal unifier and every `f × f`, and the target
`copyLawProductExecutions`, in the order that the review of #493 sets (§2: "expose intermediate
adequacy as separate lemmas ... Prove existence/adequacy before the iff"). After the review of #519
(item 7) it also holds the general forms that `f × g` and the pairing by execution
(`CaseTyped.ProductPairing`) share with the `×` form: the joint refinement of two operands with
their own locations and output sorts, the diagonal-in cut at any output site, and the projections
at the arrows' placement. The `×` form's lemmas are their instances, their statements unchanged.
After the review of #527 (item 6) the projections' cut, the joint refinement's typing, `f × g`
unfolded and the diagonal-in cut are also stated for per-star arrows (`PerStarArrow`: typed,
finite, of the arrows' shape, with no condition on their splits), without the clause on the
splits; the R_c-shaped lemmas are those with that clause added, their statements unchanged. The
module also reads an upstream hub cut whose arrow side has no star, for the pairing's empty
factors.

**What it proves.** For a non-empty R_c-shaped `f : A → B` between sorts with inhabitants:
- *`f ∘ π_j`* (`projCut`, an upstream hub chain, `projChain`): every execution, for every
  representative and principal solution that `IsExecution` admits, has one star per star of `f`,
  by an injective key onto the stars of `f`, each an arrow star from `(5, [])` to `(1, [])`
  (`projCut_isArrowStar`), with the projected-away factor free: its tuples are those of its star
  of `f` with the input paired with any value (`proj_starJointRel_iff`, `projCut_execution_keys`);
  the execution is typed, finite, with well-shaped splits, at `{(5, []) : A × A, (1, []) : B}`
  (`projCut_execution`). The per-source-key normal form, in short.
- *The joint refinement*, of any two such executions, for every principal unifier: each star has
  the joint shape and typing at `{(5, []) : A × A, (3, []) : B × B}` (`jointRefinement_star`,
  `jointRefinement_universe`), every ordered pair of source keys whose guards unify keys a star
  (`IsJointRefinement` reads the pairs; the diagonal restriction is later), and the joint relation
  is the pairs of tuples with one input (`jointRefinement_jointRel_iff`); the unifier's scopes are
  read through the unscoped principal family (`jointAt`, `jointAt_principal`, `jointAt_ctx`).
  These are the one-location cases of *the joint refinement of two operands, each with its own
  location and output sort*, `o₁ : τ₁` and `o₂ : τ₂` into `o' : τ₁ × τ₂`
  (`jointStar_typed_of_ctx_two`, `starJointRel_jointStar_iff_two`, `jointRefinement_star_two`,
  `jointRefinement_jointRel_iff_two`, `jointRefinement_universe_two`), which `f × g` needs.
- *`f × f` exists* under `HMGU` (`exists_jointRefinement`, `exists_prodTwice`), and every `f × f`
  has the relation `{(pair(c, d), pair(e₁, e₂)) : (c, e₁), (d, e₂) ∈ R_f}`
  (`prodTwice_execution`). Both are the case `g = f`, at the output `(3, [])`, of *`f × g`
  unfolded*: an execution of `f ∘ π₁`, one of `g ∘ π₂` and a joint refinement of the two into any
  output site exist under `HMGU` (`exists_jointProjections`), and every such refinement is a
  non-empty, typed, finite arrow with disjoint guards and the relation `R_f × R_g`
  (`jointProjections_execution`); `f × g` (`CaseTyped.ProductPairing`'s `ProdOf`) is the case at
  `(1, [])`.
- *`Diag_B ∘ f`* (`diagOutCut`, a downstream hub chain): every execution has the joint shape with
  the output `(3, [])` and the relation `{(x, pair(y, y)) : (x, y) ∈ R_f}` (`diagOut_execution`).
- *`(f × f) ∘ Diag_A`* (`diagInCut`, an upstream hub chain over `F`): every execution has the
  joint shape and `F`'s relation restricted to the diagonal (`diagIn_execution`), its cut wire
  typed at `A × A` from its payload (`diagInSorted`), not from the cut's atom; only this cut
  restricts the pairs of keys to equal ones, by the guards' disjointness. It is the case, at the
  output `(3, [])` (`diagInTyping_prod`), of *the diagonal-in cut `F ∘ Diag_A` for a typed `F` of
  the shape of an arrow from `(5, [])` to any output site* `o`, of any sort `τ`, with `F` and the
  composite at any two locations that type them (`DiagInTyping`): a sorted hub chain
  (`diagInAtChain`, `diagInAtSorted`, `jointShape_typed_diagInAt`) whose classes have the shape of
  an arrow from `(0, [])` to `o` (`diagInAt_starShape`) and relate `x` to `w` exactly when `x` is
  a value of `A` and `(pair(x, x), w)` a tuple of their star of `F`
  (`diagInAt_starJointRel_iff`); it has an execution under `HMGU` (`diagInAt_exists_execution`),
  every execution is keyed by the stars of `F` whose guard meets the diagonal
  (`diagInAt_execution_keys`), is typed and finite with disjoint guards and `F`'s relation on the
  diagonal (`diagInAt_execution`), and keeps the output's variables in the input when `F`'s stars
  do (`diagInAt_outputVarsInInput`). The pairing's cut is its case at `(1, [])`.
- *The projections at the arrows' placement* (`projArrow`, the supplied `projFirstStar` and
  `projSecondStar` from `(0, [])` to `(1, [])`, `projArrow_false`, `projArrow_true`, with
  `projArrow_apply`): typed at `⊢ (B × C)^⊥, B` or `C` (`projSort`, `projArrowCtx`,
  `projArrow_typed`), relating `pair(b, c)` to `b`, and to `c` (`arrowRel_projArrow`).
- *For per-star arrows* (the suffix `_perStar`; the review of #527, item 6), with a star each and
  no condition on the splits: `f ∘ π_j` is the same hub chain (`upArrow_of_perStarArrow`,
  `projChainPerStar`, `projSortedPerStar`, `perStarArrow_typed_proj`), with the same classes
  (`proj_starShape_perStar`, `proj_starJointRel_iff_perStar`, `proj_chainSolves_perStar`), the
  same per-source-key normal form (`projCut_execution_keys_perStar`), executions under `HMGU`
  (`projCut_exists_execution_perStar`) and arrow stars (`projCut_isArrowStar_perStar`); every
  execution is a non-empty, typed, finite single-leaf arrow whose relation is `f`'s on the kept
  factor, with any value of `A` for the other (`projCut_execution_perStar`). A joint refinement
  of two typed, finite operands of the arrows' shape is typed and finite, of the joint shape
  (`jointRefinement_universe_two_perStar`); `f × g` unfolded exists under `HMGU`
  (`exists_jointProjections_perStar`), and every one is non-empty, typed, finite, of the joint
  shape, with the relation `R_f × R_g` (`jointProjections_execution_perStar`); every execution of
  `F ∘ Diag_A`, for a typed, finite `F` of the joint shape, is typed, finite and of the joint
  shape, with `F`'s relation on the diagonal (`diagInAt_execution_perStar`); a star of a per-star
  arrow realises a pair of its relation (`exists_arrowRel_of_occurs_perStar`). Each R_c-shaped
  statement above is its per-star form with the clause on the splits added: that the splits are
  well-shaped is proved from the factors' splits, under `RcShaped` only.
- *An upstream hub cut whose arrow side has no star* (the hub and the wire alone,
  `upCut_rayRef_of_empty`): its one link is the hub's output with the wire
  (`upCut_link_of_empty`), so it has a correct saturated diagram
  (`upCut_exists_correctSaturated_of_empty`); every diagram leaves a ray free at a cut site
  (`upCut_exists_freeCutPort_of_empty`); and the site rays of every output star are the hub's
  input's (`upCut_outputStar_siteRay_of_empty`), the wire's free end being frozen.
  `CaseTyped.ProductPairing` reads the pairing's empty factors from these.
- *The target*: `copyLawProduct_executions`, `copyLawProductExecutions_holds`.

**Source contract.** The review of #493, §1 ("The proof must type the actual wire payload at A×A;
the arbitrary formula-atom label is not a typing witness") and §2 (quoted above; "matching pairs
are all ordered pairs of source keys, not just the diagonal at this stage. Only the subsequent
diagonal cut restricts to equal keys by disjointness"). DT's final report §0, l. 58, and §1.8,
l. 273 and l. 285; TFb's report l. 168 and record 7230026267 §2 (R7). The review of #519, item 7:
"Consolidate the generalized two-output-sort joint-refinement and diagonal-in cut APIs in
ProductExecutions, derive old one-location/self specializations without statement changes"; "Move
… projArrow and its relation/typing to the projection owner"; "No broad new framework; preserve
public API wrappers, avoid a third duplicate when generalizing to N". The review of #527
(6164192233), item 6: "separate typed shape/support/relational adequacy from SplitsWellShaped
closure; an ill-split factor may give an ill-split result. Reuse jointProjections, hub cuts and
key machinery, not a new semantics. Treat empty factors separately with explicit
selection/absorption and nonempty conservativity if needed; do not infer ordinary execution
emptiness from selected composition."

**What is not claimed.** That `f × f` is unique up to presentation, R_c-shaped or a member; the
universal property of products; the `×` form's laws (in `CaseTyped.ProductCopyLaw` and, not
claimed, R1's `×` pair). That the projections are case-defined arrows: `CaseTyped.ProductPairing`'s
`caseArrow_projArrow`, which needs the determinacy criterion. Joint refinements of more than two
operands, or diagonal cuts of other shapes than `Diag_A` against one joint shape. For per-star
factors: that the splits of a projection's execution, of `f × g` or of a diagonal-in execution
are well-shaped (they need not be: `CaseTyped.ProductPairing`'s `prodOf_splitsWellShaped_iff` and
`pairing_splitsWellShaped_iff`). For a factor with no star: more than the diagrams and the output
stars of its cut; what the pairing gives there is `CaseTyped.ProductPairing`'s.

**Choices made here.**
- *The joint refinement's codes* are `(M₂ + 1) k₁ + k₂` (`pairCode_inj`), for an `f × f` built
  from two executions with supports below `M₁` and `M₂` (`exists_jointRefinement`).
- *The sorts are read through `SortOracle`*, as `CaseTyped.CopyLaw` reads them, and inhabited
  sorts are assumed where the generated types give them (`sortInhabited_gen`).
- *The general forms are the proofs, and the `×` form's lemmas their instances* (the review of
  #519, item 7): `jointStar_typed_of_ctx`, `starJointRel_jointStar_iff`, `jointRefinement_star`,
  `jointRefinement_jointRel_iff` and `jointRefinement_universe` are the `_two` lemmas with both
  operands at one location, `exists_prodTwice` and `prodTwice_execution` are
  `exists_jointProjections` and `jointProjections_execution` with `g = f`, and the `diagIn` lemmas
  are the `diagInAt` lemmas at `diagInTyping_prod`, `diagIn_execution` adding a star from its
  diagonal pair. `diagInChain` and `diagInSorted` are definitionally their former bodies. Each
  lemma is in a section with the variables of its statement, so that no implicit argument moves.
- *The typing of a diagonal-in cut is one structure* (`DiagInTyping`), eight facts about the two
  locations and the output site, so that each instance states them once. It is a record of
  hypotheses, not a framework: no lemma is about it alone.
- *The per-star forms are the proofs, and the R_c-shaped lemmas their instances* (the review of
  #527, item 6): each R_c-shaped lemma on the projections' cut and on `f × g` unfolded is its
  `_perStar` form at `perStarArrow_of_rcShaped`, and `jointRefinement_universe_two` and
  `diagInAt_execution` are theirs with the operand's splits; the clause on the splits, where a
  statement has one, is proved from the operands' splits as before. No statement changed.
  `projChain` and `projSorted` keep their bodies; `projChainPerStar` and `projSortedPerStar` are
  abbreviations that agree with them by definition, a chain's hypotheses being proofs.
- *The general forms take the suffix `_perStar`* (`PerStar` in a definition's name), as
  `CaseTyped.Composition`'s do.
- *The cut with no star is read on its diagrams*, not as a hub chain: a site chain needs a star
  in each slot. Its lemmas are stated for any upstream cut union, and are here beside the hub
  cuts that they complete.

**Choice.** The executions' stars and keys (through Gate 0's `outputStar` and
`Classical.choose`), the hub chains of the cuts and their sorted contexts (`projChain`,
`projSorted`, `diagOutChain`, `diagOutSorted`, `diagInAtChain`, `diagInAtSorted`, `diagInChain`,
`diagInSorted`), the joint refinement's construction (`Classical.choose` of each star's guard and
output, `Classical.choice` of each pair's unifier), `jointRefinement_universe_two`,
`jointRefinement_universe`, `exists_jointProjections`, `jointProjections_execution`,
`pairCode_inj`, the relations, the `diagInAt` lemmas but `jointShape_typed_diagInAt`, and the
target use `Classical.choice`. The locations, the projections' hubs and contexts, `projArrow` with
its typing and relation, `exists_arrowRel_of_occurs`, the stars' typing lemmas
(`arrow_typed_proj`, `arrow_typed_diagOut`, `jointShape_typed_diagInAt`, `jointShape_typed_diagIn`,
`jointStar_typed_of_ctx_two`, `jointStar_typed_of_ctx`), `DiagInTyping` and `diagInTyping_prod`,
the arrow-star lemmas, `eq_of_starJointRel_of_splits` and the joint refinement's star-by-star
lemmas (`jointAt*`, `jointStar_*`, `starJointRel_jointStar_iff_two`, `starJointRel_jointStar_iff`,
`jointRefinement_star_two`, `jointRefinement_star`, `jointRefinement_jointRel_iff_two`,
`jointRefinement_jointRel_iff`) use none. Of the per-star forms, `upArrow_of_perStarArrow`,
`perStarArrow_typed_proj` and `exists_arrowRel_of_occurs_perStar` use none, and the others use it
as their R_c-shaped forms do: `projChainPerStar`, `projSortedPerStar`, `proj_starShape_perStar`,
`proj_starJointRel_iff_perStar`, `proj_chainSolves_perStar`, `projCut_execution_keys_perStar`,
`projCut_exists_execution_perStar`, `projCut_execution_perStar`, `projCut_isArrowStar_perStar`,
`jointRefinement_universe_two_perStar`, `exists_jointProjections_perStar`,
`jointProjections_execution_perStar` and `diagInAt_execution_perStar`. Of the cut with no star,
`upCut_outputStar_siteRay_of_empty` uses it, through `outputStar`; `upCut_rayRef_of_empty`,
`upCut_link_of_empty`, `upCut_exists_correctSaturated_of_empty` and
`upCut_exists_freeCutPort_of_empty` use none.

**Ledger** (plan §4). Scope: base. Generated here: `copyLawProduct_executions` and
`copyLawProductExecutions_holds` (G1.D4, given S0.*, S1.syntax, S1.wire and L.hMGU). Support rows
(S0.exec, S0.sequent, S0.universe, S0.interface, S0.sorts, S1.syntax, S0.H3c, L.encoding), proved.
Supplied here: nothing. After the review of #519, item 7: the general diagonal-in cut's rows are
new (`DiagInTyping` and `diagInTyping_prod`, S0.interface; `diagInAtChain`,
`diagInAt_exists_execution`, `diagInAt_execution_keys`, `diagInAt_execution` and
`diagInAt_outputVarsInInput`, S0.exec; `jointShape_typed_diagInAt` and `diagInAtSorted`,
S0.universe; `diagInAt_starShape` and `diagInAt_starJointRel_iff`, S0.sequent), so are those of
`f × g` unfolded (`exists_jointProjections`, S1.syntax; `jointProjections_execution`, S0.sequent),
and the rows of the five `_two` lemmas and of the `projArrow` family came with them from
`CaseTyped.ProductPairing`, unchanged. After the review of #527, item 6: the sixteen per-star
forms are new rows, each with its R_c-shaped form's values (S0.exec, S0.sequent, S0.universe,
S1.syntax), and so are the five lemmas on the cut with no star (S0.exec). All support, proved.

**Imports.** `CaseTyped.HubChains` (the hub chains, and `OutputVarsInInput` with the line's
lemma, `HubChain.Line.outputVarsInInput`; through it `CaseTyped.Grounding`'s `hasVar_pairTerm`);
`CaseTyped.CopyLaw` (`starAt_eq_of_eq_some`, `eq_of_starJointRel_input`, and through it the
one-input arrows' lemmas of `CaseTyped.ArrowPlacement`, with `PerStarArrow` and
`perStarArrow_of_rcShaped`, and D1-d's `CaseTyped.JointRelations`);
`CaseTyped.PointBiorthogonals`, for `pairTerm_inj`, the injectivity of `pair`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Two-site locations, and arrows from the joint shape -/

section Helpers

theorem union_single_sortAt_left {i o : StableSite} {τi τo : CaseSort S.Base} :
    ((Location.single i τi).union (Location.single o τo)).sortAt i = some τi := by
  simp [Location.union, Location.single]

theorem union_single_sortAt_right {i o : StableSite} {τi τo : CaseSort S.Base} (h : o ≠ i) :
    ((Location.single i τi).union (Location.single o τo)).sortAt o = some τo := by
  simp [Location.union, Location.single, h]

/-- **A constellation of the joint shape with one output has the shape of a single-leaf arrow**
(support; ledger S0.sequent): the converse of `ArrowShape.jointShape`. -/
theorem ArrowShape.of_jointShape {i o : StableSite} {Φ : RawConstellation signature}
    (h : JointShape i [o] Φ) : ArrowShape i o Φ where
  sign hr := (h.sign hr).imp id fun ⟨hc, hℓ⟩ => ⟨hc, List.mem_singleton.mp hℓ⟩
  input := h.input
  output k hk := h.output k hk o (List.mem_singleton.mpr rfl)
  uniq := h.uniq

/-- **A typed star of the shape with one output is an arrow star** (support; ledger S1.syntax; the
review of #493, §5: "prove the small bridge/equivalence at the actual consumer"): `IsArrowStar`'s
`+` ray at `i` and `−` ray at `o`, every other ray a pad, as `StarShape i [o]` and typing give
them. -/
theorem isArrowStar_of_starShape {L : Location S} {i o : StableSite} {s : RawStar signature}
    (h : StarShape i [o] s) (ht : StarTyped S L s) : ∃ π t, IsArrowStar i o s π t := by
  obtain ⟨Γ, hΓ⟩ := ht
  obtain ⟨p, π, hp⟩ := h.input
  obtain ⟨q, t, hq⟩ := h.output o (List.mem_singleton.mpr rfl)
  refine ⟨π, t, p, q, hp, hq, fun j hjp hjq => ?_⟩
  rcases hΓ j with ⟨b, ℓ, u, hj, -, -⟩ | hpad
  · rcases h.sign hj with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · exact absurd (h.uniq hj hp) hjp
    · rw [List.mem_singleton.mp hℓ] at hj
      exact absurd (h.uniq hj hq) hjq
  · exact hpad.1

/-- **An arrow star's input and output are unique** (support; ledger S1.syntax). -/
theorem IsArrowStar.unique {i o : StableSite} {s : RawStar signature} {π t π' t' : Term signature}
    (h : IsArrowStar i o s π t) (h' : IsArrowStar i o s π' t') : π = π' ∧ t = t' := by
  obtain ⟨p, q, hp, hq, hpl⟩ := h
  obtain ⟨p', q', hp', hq', -⟩ := h'
  have e₁ : p' = p := by
    refine Decidable.byContradiction fun hne => ?_
    by_cases hq'q : p' = q
    · rw [hq'q, hq] at hp'
      exact absurd (LocalisedStellar.siteRay_inj hp').1 (by decide)
    · have := hpl p' hne hq'q
      rw [hp'] at this
      exact LocalisedStellar.siteRay_not_plain this
  have e₂ : q' = q := by
    refine Decidable.byContradiction fun hne => ?_
    by_cases hq'p : q' = p
    · rw [hq'p, hp] at hq'
      exact absurd (LocalisedStellar.siteRay_inj hq').1 (by decide)
    · have := hpl q' hq'p hne
      rw [hq'] at this
      exact LocalisedStellar.siteRay_not_plain this
  subst e₁ e₂
  exact ⟨(LocalisedStellar.siteRay_inj (hp.symm.trans hp')).2.2,
    (LocalisedStellar.siteRay_inj (hq.symm.trans hq')).2.2⟩

/-- **`pair(x, y)` is a plain payload** (support; ledger L.encoding). -/
theorem plainTerm_pairXY : PlainTerm (pairTerm X (.var 1) : Term signature) :=
  plainTerm_ctorTerm (plainTerm_dot (.var 0) (.var 1))

/-- **`pair(x, x)` is a plain payload** (support; ledger L.encoding). -/
theorem plainTerm_pairXX : PlainTerm (pairTerm X X : Term signature) :=
  plainTerm_ctorTerm (plainTerm_dot (.var 0) (.var 0))

/-- **A typed constellation of the shape with one output is the arrow side of an upstream chain**
(support; ledger S0.exec): its `+` rays are its inputs at `w'`, its other site rays `−` rays at its
output `o`, apart from the cut and from the hub's free site, and its payloads plain. The arrow side
of the diagonal-in cut (`diagInAtChain`) and, for a per-star arrow, of the projections' cut
(`upArrow_of_perStarArrow`). -/
theorem upArrow_of_jointShape {L : Location S} {w w' : SequentVertex} {ℓh o : StableSite}
    {Φ : RawConstellation signature} (hJ : JointShape (.address w') [o] Φ) (hT : Typed S L Φ)
    (ho : o ≠ .address w ∧ o ≠ .address w' ∧ o ≠ ℓh) : UpArrow w w' ℓh Φ where
  rays j p x hx := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hx)
    obtain ⟨Γ, hΓ⟩ := hT j s hs
    obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
    rcases hi ▸ hΓ i with ⟨bb, ℓ, t, rfl, -, hpay⟩ | hpad
    · have ht : PlainTerm t := by
        rcases hpay with ⟨_, _, h⟩ | ⟨_, h⟩
        · exact InTWith.plainTerm h
        · exact h.1
      rcases hJ.sign hx with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
      · exact .inl ⟨t, rfl, ht⟩
      · rw [List.mem_singleton.mp hℓ]
        exact .inr (.inl ⟨o, t, rfl, ht, ho.1, ho.2.1, ho.2.2⟩)
    · exact .inr (.inr hpad.1)
  input := hJ.input
  uniq _ _ _ _ _ h h' := hJ.uniq h h'

end Helpers

/-! ## The projection composites `f ∘ π₁` and `f ∘ π₂` -/

/-- **The projection `π₁` or `π₂` from `(5, [])` to `(6, [])`, as a hub** (support; ledger
S1.syntax): `[+(5)(pair(x, y)), −(6)(x)]` for `j = false`, `[+(5)(pair(x, y)), −(6)(y)]` for
`j = true`, `x` the variable `0` and `y` the variable `1` (`projHub_false`, `projHub_true`). -/
def projHub (j : Bool) : RawConstellation signature :=
  twoRayStar (rootSite 5) (pairTerm X (.var 1)) (rootSite 6) (.var j.toNat)

theorem projHub_false : projFirstStar (rootSite 5) (.address (6, [])) = projHub false := rfl

theorem projHub_true : projSecondStar (rootSite 5) (.address (6, [])) = projHub true := rfl

/-- **The pair a projection reads its factor from** (support; ledger S1.syntax): `pair(c, d)` for
the first projection, `pair(d, c)` for the second, `c` being the factor that `f` consumes. -/
def projPair (j : Bool) (c d : Term signature) : Term signature :=
  if j then pairTerm d c else pairTerm c d

section Projections

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **An R_c-shaped arrow is the arrow side of the projections' cut** (support; ledger S0.exec):
its input at `(0, [])`, its output at `(1, [])`, apart from the cut `(6, [])`, `(0, [])` and from
the projections' input `(5, [])`. -/
theorem upArrow_of_rcShaped (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) :
    UpArrow (6, []) (0, []) (rootSite 5) f where
  rays j p x hx := by
    rcases arrow_rays hA hf hx with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
    · exact .inl ⟨π, rfl, hπ⟩
    · exact .inr (.inl ⟨rootSite 1, t, rfl, ht, by decide, by decide, by decide⟩)
    · exact .inr (.inr hp)
  input j hj := arrow_input_exists hA hf hj
  uniq j p p' π π' h h' := arrow_ray_unique hA hf h h'

/-- **The cut union of `f ∘ π_j`** (support; ledger S0.exec): the projection, the wire
`[+(6)(z), −(0)(z)]`, and `f`. -/
abbrev projCut (a : Nat) (j : Bool) (f : RawConstellation signature) :
    RawConstellation signature :=
  cutUnion (.negAtom a) (6, []) (0, []) (projHub j) f

/-- **`f ∘ π_j` is a hub chain** (support; ledger S0.exec). -/
abbrev projChain (j : Bool) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) : HubChain (projCut a j f) :=
  upChain (upArrow_of_rcShaped hA hf) hne (by decide) (by decide) (by decide) plainTerm_pairXY
    (.var j.toNat)

/-- **The location of the projection composites** `{(5, []) : A × A, (1, []) : B}` (support;
ledger S0.interface). -/
abbrev projLoc (A B : CaseSort S.Base) : Location S :=
  (Location.single (rootSite 5) (.prod A A)).union (Location.single (rootSite 1) B)

/-- **The context of the projection hub** (support; ledger S0.universe): `x` and `y` of sort `A`.
-/
def projHubCtx (A : CaseSort S.Base) : SortCtx S :=
  fun y => if y = 0 then some A else if y = 1 then some A else none

theorem projHubCtx_inT (hinh : ∀ τ, SortInhabited S τ) (A : CaseSort S.Base) (j : Bool) :
    InT S (projHubCtx A) A (.var j.toNat) :=
  .var ⟨by cases j <;> rfl, hinh A⟩

theorem projHubCtx_rayTyped (hinh : ∀ τ, SortInhabited S τ) (A B : CaseSort S.Base) :
    RayTyped S (projLoc A B) (projHubCtx A)
      (LocalisedStellar.siteRay true (rootSite 5) (pairTerm X (.var 1))) :=
  .inl ⟨true, rootSite 5, _, rfl, .inl rfl, .inl ⟨.prod A A, union_single_sortAt_left,
    .pair (.var ⟨rfl, hinh A⟩) (.var ⟨rfl, hinh A⟩)⟩⟩

/-- **A per-star arrow is the arrow side of the projections' cut** (support; ledger S0.exec): its
shape and its typing give `upArrow_of_jointShape`'s hypotheses, with no split condition. The
per-star form of `upArrow_of_rcShaped`. -/
theorem upArrow_of_perStarArrow (hf : PerStarArrow κ a b f) :
    UpArrow (6, []) (0, []) (rootSite 5) f :=
  upArrow_of_jointShape hf.shape.jointShape hf.typed ⟨by decide, by decide, by decide⟩

/-- **`f ∘ π_j` is a hub chain, for a per-star arrow** (support; ledger S0.exec): the per-star
form of `projChain`, which is, by definition, its case at an R_c-shaped arrow, the two proofs of
`UpArrow` being one. -/
abbrev projChainPerStar (j : Bool) (hf : PerStarArrow κ a b f) (hne : ∃ k, Occurs f k) :
    HubChain (projCut a j f) :=
  upChain (upArrow_of_perStarArrow hf) hne (by decide) (by decide) (by decide) plainTerm_pairXY
    (.var j.toNat)

/-- **A star of a per-star arrow, typed for the projections' cut** (support; ledger S0.universe):
under the context that types it at the arrow's location, its input is in `T_A` and its other rays
are typed at `{(5, []) : A × A, (1, []) : B}`. The signs and the sites are the arrow shape's. -/
theorem perStarArrow_typed_proj (hA : κ a = some A) (hB : κ b = some B)
    (hf : PerStarArrow κ a b f) {k : Nat} {Γ : SortCtx S}
    (hΓ : ∀ p x, f.rayRef k p = some x → RayTyped S (arrowLocation κ a b) Γ x) :
    (∀ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (.address (0, [])) π) →
      InT S Γ A π) ∧
    ∀ p x, f.rayRef k p = some x →
      (∀ π, x ≠ LocalisedStellar.siteRay true (.address (0, [])) π) →
        RayTyped S (projLoc A B) Γ x := by
  refine ⟨fun p π hp => inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hΓ p _ hp),
    fun p x hx hnot => ?_⟩
  rcases hΓ p x hx with ⟨bb, ℓ, t, rfl, -, -⟩ | hpad
  · rcases hf.shape.sign hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl (hnot t)
    · exact .inl ⟨false, rootSite 1, t, rfl, .inr rfl, .inl ⟨B,
        union_single_sortAt_right (by decide),
        inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hΓ p _ hx)⟩⟩
  · exact .inr hpad

/-- **A star of an arrow, typed for the projections' cut** (support; ledger S0.universe): under the
context that types it at the arrow's location, its input is in `T_A` and its other rays are typed
at `{(5, []) : A × A, (1, []) : B}`. `perStarArrow_typed_proj` at an R_c-shaped arrow. -/
theorem arrow_typed_proj (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} {Γ : SortCtx S}
    (hΓ : ∀ p x, f.rayRef k p = some x → RayTyped S (arrowLocation κ a b) Γ x) :
    (∀ p π, f.rayRef k p = some (LocalisedStellar.siteRay true (.address (0, [])) π) →
      InT S Γ A π) ∧
    ∀ p x, f.rayRef k p = some x →
      (∀ π, x ≠ LocalisedStellar.siteRay true (.address (0, [])) π) →
        RayTyped S (projLoc A B) Γ x :=
  perStarArrow_typed_proj hA hB (perStarArrow_of_rcShaped hA hf) hΓ

/-- **`f ∘ π_j` is sorted** (support; ledger S0.universe): both boundaries of sort `A`. -/
abbrev projSorted (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    (projChain j hA hf hne).C.Sorted (projLoc A B) (cutSites (.negAtom a) (6, []) (0, [])) :=
  upSorted (upArrow_of_rcShaped hA hf) hne (by decide) (by decide) (by decide) plainTerm_pairXY
    (.var j.toNat) A (hinh A)
    (fun k hk => by
      obtain ⟨Γ, hΓ⟩ := arrow_typed hf hk
      exact ⟨Γ, arrow_typed_proj hA hB hf hΓ⟩)
    ⟨projHubCtx A, projHubCtx_inT hinh A j, projHubCtx_rayTyped hinh A B⟩

/-- **`f ∘ π_j` is sorted, for a per-star arrow** (support; ledger S0.universe): both boundaries
of sort `A`, each star typed under the context of its typing. The per-star form of `projSorted`,
which is, by definition, its case at an R_c-shaped arrow. -/
abbrev projSortedPerStar (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A)
    (hB : κ b = some B) (hf : PerStarArrow κ a b f) (hne : ∃ k, Occurs f k) :
    (projChainPerStar j hf hne).C.Sorted (projLoc A B) (cutSites (.negAtom a) (6, []) (0, [])) :=
  upSorted (upArrow_of_perStarArrow hf) hne (by decide) (by decide) (by decide) plainTerm_pairXY
    (.var j.toNat) A (hinh A)
    (fun k hk => by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
      obtain ⟨Γ, hΓ⟩ := hf.typed k s hs
      exact ⟨Γ, perStarArrow_typed_proj hA hB hf fun p x hx => by
        obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
        exact hi ▸ hΓ i⟩)
    ⟨projHubCtx A, projHubCtx_inT hinh A j, projHubCtx_rayTyped hinh A B⟩

/-- **The output star of a class of `f ∘ π_j` has the shape of an arrow from `(5, [])` to
`(1, [])`, for a per-star arrow** (support; ledger S0.sequent): its free rays are the hub's
`+(5)(pair(x, y))` and the rays of `f`'s star but its input, that is its output and its pads. Only
the star's shape and its typing are read: no split condition. -/
theorem proj_starShape_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A) (hB : κ b = some B)
    (hf : PerStarArrow κ a b f) (hne : ∃ k, Occurs f k)
    {δ : LinkDiagram (projCut a j f) DualD} (hsat : δ.Saturated)
    (l : (projChainPerStar j hf hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 5) [rootSite 1]
      (δ.outputStar u (cutSites (.negAtom a) (6, []) (0, []))) := by
  obtain ⟨k, hk, hfk⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  refine l.starShape (projSortedPerStar hinh j hA hB hf hne) O K hinh hsat u
    (fun p c ℓ t h => ?_) (fun p c ℓ t h => ?_) (.inr ⟨0, _, upChain_freeHub.mpr ⟨rfl, rfl⟩⟩)
    (fun o ho => ?_) (fun p p' c ℓ t t' h h' => ?_) (fun p p' c ℓ t t' h h' => ?_)
    (fun p p' c ℓ t t' h h' => ?_)
  · rw [hk] at h
    obtain ⟨hx, hnot⟩ := upChain_free₀.mp h
    rcases hf.shape.sign hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl (hnot t)
    · exact .inr ⟨rfl, List.mem_singleton.mpr rfl⟩
  · obtain ⟨-, he⟩ := upChain_freeHub.mp h
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inl ⟨rfl, rfl⟩
  · rw [List.mem_singleton.mp ho]
    obtain ⟨q, t, hq⟩ := hf.shape.output k hfk
    refine .inl ⟨q, t, ?_⟩
    rw [hk]
    exact upChain_free₀.mpr ⟨hq, fun π he => absurd (LocalisedStellar.siteRay_inj he).1
      (by decide)⟩
  · rw [hk] at h h'
    exact hf.shape.uniq (upChain_free₀.mp h).1 (upChain_free₀.mp h').1
  · rw [(upChain_freeHub.mp h).1, (upChain_freeHub.mp h').1]
  · rw [hk] at h
    obtain ⟨-, he'⟩ := upChain_freeHub.mp h'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    obtain ⟨hx, -⟩ := upChain_free₀.mp h
    rcases hf.shape.sign hx with ⟨-, h5⟩ | ⟨h0, -⟩
    · exact absurd h5 (by decide)
    · cases h0

/-- **The output star of a class of `f ∘ π_j` has the shape of an arrow from `(5, [])` to
`(1, [])`** (support; ledger S0.sequent): its free rays are the hub's `+(5)(pair(x, y))` and the
rays of `f`'s star but its input, that is its output and its pads. `proj_starShape_perStar` at an
R_c-shaped arrow. -/
theorem proj_starShape (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (j : Bool) (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {δ : LinkDiagram (projCut a j f) DualD} (hsat : δ.Saturated)
    (l : (projChain j hA hf hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 5) [rootSite 1]
      (δ.outputStar u (cutSites (.negAtom a) (6, []) (0, []))) :=
  proj_starShape_perStar O K hinh j hA hB (perStarArrow_of_rcShaped hA hf) hne hsat l u

/-- **The joint tuples of a class of `f ∘ π_j`, from its star of `f`, for a per-star arrow**
(support; ledger S0.sequent; the review of #493, §2: "the correct per-source-key normal form"): a
tuple `(x, e)` at `(5, [])` and `(1, [])` is the class's exactly when `x` is the pair
`projPair j c d` of a tuple `(c, e)` of `f`'s star and a value `d` of `A`, the projected-away
factor, free. Under every principal solution: (⇒) by `HubChain.Line.solutions_of_starJointRel`,
(⇐) by `HubChain.Line.starJointRel_of_solutions`. Star by star, so with no split condition. -/
theorem proj_starJointRel_iff_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A) (hB : κ b = some B)
    (hf : PerStarArrow κ a b f) (hne : ∃ k, Occurs f k)
    {δ : LinkDiagram (projCut a j f) DualD} (hsat : δ.Saturated)
    (l : (projChainPerStar j hf hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {k : Nat} (hk : δ.map.vertex l.v₀ = 2 * k + 1) {s : RawStar signature} (hs : f k = some s)
    (v : Nat → Term signature) :
    StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1]
        (δ.outputStar u (cutSites (.negAtom a) (6, []) (0, []))) v ↔
      ∃ c d, IsValue S A d ∧ v 0 = projPair j c d ∧
        StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s (pairValues c (v 1)) := by
  have hfk : (f k).isSome = true := by rw [hs]; rfl
  obtain ⟨p₀, π₀, hp₀⟩ := hf.shape.input k hfk
  obtain ⟨q₀, t₀, hq₀⟩ := hf.shape.output k hfk
  have hio : ∀ o ∈ [rootSite 1], (projLoc A B).sortAt o = some B := fun o ho => by
    rw [List.mem_singleton.mp ho]
    exact union_single_sortAt_right (by decide)
  constructor
  · intro h
    obtain ⟨Γf, hΓfs⟩ := hf.typed k s hs
    have hΓf : ∀ p x, f.rayRef k p = some x → RayTyped S (arrowLocation κ a b) Γf x :=
      fun p x hx => by
        obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
        exact hi ▸ hΓfs i
    have hctx := perStarArrow_typed_proj hA hB hf hΓf
    have hΓ₀ : (projChainPerStar j hf hne).C.SortedCtx (projSortedPerStar hinh j hA hB hf hne)
        (δ.map.vertex l.v₀) Γf := by
      rw [hk]
      exact upSorted_sortedCtx_arrow hctx.1 hctx.2
    have hΓ₂ : (projChainPerStar j hf hne).C.SortedCtx (projSortedPerStar hinh j hA hB hf hne)
        (projChainPerStar j hf hne).hub (projHubCtx A) :=
      upSorted_sortedCtx_hub (projHubCtx_inT hinh A j) (projHubCtx_rayTyped hinh A B)
    obtain ⟨α, β, hα, hβ, hport, -, hinH, hout₀, -⟩ :=
      l.solutions_of_starJointRel (projSortedPerStar hinh j hA hB hf hne) O K hinh hsat u
        union_single_sortAt_left hio hΓ₀ hΓ₂ h
    have e₀ : Term.subst α π₀ = β j.toNat :=
      hport p₀ π₀ 1 (.var j.toNat) (by rw [hk]; exact upChain_rPort_arrow.mpr hp₀)
        (upChain_lPort_hub.mpr ⟨rfl, rfl⟩)
    have e₁ : pairTerm (β 0) (β 1) = v 0 := by
      have := hinH 0 _ (upChain_freeHub.mpr ⟨rfl, rfl⟩)
      rwa [subst_pairTerm] at this
    have e₂ : Term.subst α t₀ = v 1 :=
      hout₀ 0 (by decide) q₀ t₀ (by
        rw [hk]
        exact upChain_free₀.mpr ⟨hq₀, fun π he => absurd (LocalisedStellar.siteRay_inj he).1
          (by decide)⟩)
    refine ⟨β j.toNat, β (!j).toNat, hβ _ A (by cases j <;> rfl), ?_, Γf, hΓfs, α, hα,
      fun i π hi => ?_, fun n hn i t hi => ?_⟩
    · rw [← e₁]
      cases j <;> rfl
    · have h' : f.rayRef k i.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hi]
      obtain rfl := hf.shape.uniq h' hp₀
      rw [(LocalisedStellar.siteRay_inj (Option.some.inj (h'.symm.trans hp₀))).2.2, e₀]
      rfl
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      have h' : f.rayRef k i.val = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hi]
        rfl
      obtain rfl := hf.shape.uniq h' hq₀
      rw [(LocalisedStellar.siteRay_inj (Option.some.inj (h'.symm.trans hq₀))).2.2, e₂]
      rfl
  · rintro ⟨c, d, hd, hv0, Γ, hΓ, σ, hσ, hin, hout⟩
    obtain ⟨i₀, hi₀, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p₀).symm.trans hp₀)
    obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q₀).symm.trans hq₀)
    have hc : Term.subst σ π₀ = c := hin i₀ π₀ hi₀
    have hv1 : Term.subst σ t₀ = v 1 := hout 0 (by decide) i₁ t₀ hi₁
    have hcA : IsValue S A c := hc ▸ isValue_subst_of_closedSorted hσ
      (inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hi₀ ▸ hΓ i₀))
    have hv1B : IsValue S B (v 1) := hv1 ▸ isValue_subst_of_closedSorted hσ
      (inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hi₁ ▸ hΓ i₁))
    refine l.starJointRel_of_solutions (projSortedPerStar hinh j hA hB hf hne) O K hinh hsat u
      (τi := .prod A A) (τo := B) union_single_sortAt_left hio ?_ ?_
      (α := σ) (β := fun y => if y = j.toNat then c else d)
      (fun p t q t' hR hL => ?_) (fun p π h => ?_) (fun p π h => ?_) (fun n hn p t h => ?_)
      (fun n hn p t h => ?_)
    · rw [hv0]
      cases j
      · exact .pair hcA hd
      · exact .pair hd hcA
    · intro n hn
      have : n = 0 := by simp at hn; exact hn
      subst this
      exact hv1B
    · rw [hk] at hR
      have hR' := upChain_rPort_arrow.mp hR
      obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
      have ht : t = π₀ := by
        obtain rfl := hf.shape.uniq hR' hp₀
        exact (LocalisedStellar.siteRay_inj (Option.some.inj (hR'.symm.trans hp₀))).2.2
      rw [ht, hc]
      show c = if j.toNat = j.toNat then c else d
      rw [ite_eq_left rfl]
    · rw [hk] at h
      obtain ⟨hx, -⟩ := upChain_free₀.mp h
      rcases hf.shape.sign hx with ⟨-, h5⟩ | ⟨h0, -⟩
      · exact absurd h5 (by decide)
      · cases h0
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      rw [subst_pairTerm, hv0]
      cases j <;> rfl
    · have : n = 0 := by simp at hn; exact hn
      subst this
      rw [hk] at h
      obtain ⟨hx, -⟩ := upChain_free₀.mp h
      obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
      exact hout 0 (by decide) i t hi
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The joint tuples of a class of `f ∘ π_j`, from its star of `f`** (support; ledger
S0.sequent; the review of #493, §2: "the correct per-source-key normal form"): a tuple `(x, e)` at
`(5, [])` and `(1, [])` is the class's exactly when `x` is the pair `projPair j c d` of a tuple
`(c, e)` of `f`'s star and a value `d` of `A`, the projected-away factor, free. Under every
principal solution. `proj_starJointRel_iff_perStar` at an R_c-shaped arrow. -/
theorem proj_starJointRel_iff (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (j : Bool) (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {δ : LinkDiagram (projCut a j f) DualD} (hsat : δ.Saturated)
    (l : (projChain j hA hf hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {k : Nat} (hk : δ.map.vertex l.v₀ = 2 * k + 1) {s : RawStar signature} (hs : f k = some s)
    (v : Nat → Term signature) :
    StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1]
        (δ.outputStar u (cutSites (.negAtom a) (6, []) (0, []))) v ↔
      ∃ c d, IsValue S A d ∧ v 0 = projPair j c d ∧
        StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s (pairValues c (v 1)) :=
  proj_starJointRel_iff_perStar O K hinh j hA hB (perStarArrow_of_rcShaped hA hf) hne hsat l u hk
    hs v

/-- **Every star of `f` keys a solvable class of `f ∘ π_j`, for a per-star arrow** (support;
ledger S0.exec): the projection's output is a variable, which takes `f`'s input guard. -/
theorem proj_chainSolves_perStar (j : Bool) (hf : PerStarArrow κ a b f)
    (hne : ∃ k, Occurs f k) {k : Nat} (hk : (f k).isSome = true) :
    ∃ θ, (projChainPerStar j hf hne).C.ChainSolves θ
      ((projChainPerStar j hf hne).key (2 * k + 1)) := by
  obtain ⟨p₀, π₀, hp₀⟩ := hf.shape.input k hk
  refine (projChainPerStar j hf hne).exists_chainSolves_key (upCut_isSome_arrow hk)
    (upSlot_arrow (by omega)) (α := Term.var) (β := fun _ => π₀) fun p t q u hR hL => ?_
  have hR' := upChain_rPort_arrow.mp hR
  obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
  obtain rfl := hf.shape.uniq hR' hp₀
  rw [(LocalisedStellar.siteRay_inj (Option.some.inj (hR'.symm.trans hp₀))).2.2, Term.subst_var]
  rfl

/-- **Every star of `f` keys a solvable class of `f ∘ π_j`** (support; ledger S0.exec): the
projection's output is a variable, which takes `f`'s input guard. `proj_chainSolves_perStar` at an
R_c-shaped arrow. -/
theorem proj_chainSolves (j : Bool) (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {k : Nat} (hk : (f k).isSome = true) :
    ∃ θ, (projChain j hA hf hne).C.ChainSolves θ ((projChain j hA hf hne).key (2 * k + 1)) :=
  proj_chainSolves_perStar j (perStarArrow_of_rcShaped hA hf) hne hk

/-- **Every execution of `f ∘ π_j`, star by star, for a per-star arrow: the per-source-key normal
form** (support; ledger S0.exec, S0.sequent; the review of #493, §2: every execution of `f∘π_j`
should have "the correct per-source-key normal form"; the review of #527, item 6: "a
provenance-keyed correspondence valid for per-star factors"): for every representative and every
principal solution that `IsExecution` admits, the stars of the execution correspond one to one, by
an injective key onto the stars of `f`, to the stars of `f`; each has the shape of an arrow from
`(5, [])` to `(1, [])`, and its tuples are those of its star of `f` with the projected-away factor
free (`proj_starJointRel_iff_perStar`). The key is by provenance, the first star of the
occurrence's line, so two equal stars of `f` key two occurrences. The key is a function, taken by
`Classical.choose`. -/
theorem projCut_execution_keys_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A) (hB : κ b = some B)
    (hf : PerStarArrow κ a b f) (hne : ∃ k, Occurs f k)
    {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) :
    ∃ key : G.Occurrence → Nat, (∀ o o', key o = key o' → o = o') ∧
      (∀ k, Occurs f k → ∃ o, key o = k) ∧
      ∀ o, ∃ s, f (key o) = some s ∧ StarShape (rootSite 5) [rootSite 1] (G.starAt o) ∧
        ∀ v, StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1] (G.starAt o) v ↔
          ∃ c d, IsValue S A d ∧ v 0 = projPair j c d ∧
            StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
              (pairValues c (v 1)) := by
  let P : Nat → RawStar signature → Prop := fun k s => ∃ k' s₀, k = 2 * k' + 1 ∧ f k' = some s₀ ∧
    StarShape (rootSite 5) [rootSite 1] s ∧
    ∀ v, StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1] s v ↔
      ∃ c d, IsValue S A d ∧ v 0 = projPair j c d ∧
        StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s₀ (pairValues c (v 1))
  obtain ⟨key, hinj, hP, hon⟩ := (projChainPerStar j hf hne).execution_keys hG P
    (fun δ l u hδ => by
      obtain ⟨k', hk, hfk⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp hfk
      exact ⟨k', s₀, hk, hs₀, proj_starShape_perStar O K hinh j hA hB hf hne hδ.2 l u,
        proj_starJointRel_iff_perStar O K hinh j hA hB hf hne hδ.2 l u hk hs₀⟩)
    (fun k s s' hv ⟨k', s₀, hk, hs₀, hsh, hrel⟩ =>
      ⟨k', s₀, hk, hs₀, hsh.variant hv.symm, fun v =>
        ⟨fun h => (hrel v).mp (StarJointRel.variant S hv h),
          fun h => StarJointRel.variant S hv.symm ((hrel v).mpr h)⟩⟩)
  have hodd : ∀ o, ∃ k' s₀, key o = 2 * k' + 1 ∧ f k' = some s₀ ∧
      StarShape (rootSite 5) [rootSite 1] (G.starAt o) ∧
      ∀ v, StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1] (G.starAt o) v ↔
        ∃ c d, IsValue S A d ∧ v 0 = projPair j c d ∧
          StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s₀ (pairValues c (v 1)) :=
    fun o => (hP o).2.2
  refine ⟨fun o => key o / 2, fun o o' h => hinj o o' ?_, fun k hk => ?_, fun o => ?_⟩
  · obtain ⟨k₁, -, h₁, -⟩ := hodd o
    obtain ⟨k₂, -, h₂, -⟩ := hodd o'
    simp only at h
    omega
  · obtain ⟨o, ho⟩ := hon (2 * k + 1) (upCut_isSome_arrow hk) (upSlot_arrow (by omega))
      (proj_chainSolves_perStar j hf hne hk)
    exact ⟨o, by simp only [ho]; omega⟩
  · obtain ⟨k', s₀, hk, hs₀, hsh, hrel⟩ := hodd o
    refine ⟨s₀, ?_, hsh, hrel⟩
    simp only [hk, show (2 * k' + 1) / 2 = k' by omega]
    exact hs₀

/-- **Every execution of `f ∘ π_j`, star by star: the per-source-key normal form** (support;
ledger S0.exec, S0.sequent; the review of #493, §2: every execution of `f∘π_j` should have "the
correct per-source-key normal form"): for every representative and every principal solution that
`IsExecution` admits, the stars of the execution correspond one to one, by an injective key onto
the stars of `f`, to the stars of `f`; each has the shape of an arrow from `(5, [])` to `(1, [])`,
and its tuples are those of its star of `f` with the projected-away factor free
(`proj_starJointRel_iff`). The key is a function, taken by `Classical.choose`.
`projCut_execution_keys_perStar` at an R_c-shaped arrow. -/
theorem projCut_execution_keys (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) :
    ∃ key : G.Occurrence → Nat, (∀ o o', key o = key o' → o = o') ∧
      (∀ k, Occurs f k → ∃ o, key o = k) ∧
      ∀ o, ∃ s, f (key o) = some s ∧ StarShape (rootSite 5) [rootSite 1] (G.starAt o) ∧
        ∀ v, StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1] (G.starAt o) v ↔
          ∃ c d, IsValue S A d ∧ v 0 = projPair j c d ∧
            StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
              (pairValues c (v 1)) :=
  projCut_execution_keys_perStar O K hinh j hA hB (perStarArrow_of_rcShaped hA hf) hne hG

/-- **`f ∘ π_j` has an execution, for a per-star arrow** (support; ledger S0.exec, L.hMGU), under
`HMGU`. -/
theorem projCut_exists_execution_perStar (hMGU : HMGU) (j : Bool) (hf : PerStarArrow κ a b f)
    (hne : ∃ k, Occurs f k) :
    ∃ G, WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G := by
  obtain ⟨N, hN⟩ := hf.support
  exact (projChainPerStar j hf hne).exists_execution hMGU _ (upCut_supportBelow hN)

/-- **`f ∘ π_j` has an execution** (support; ledger S0.exec), under `HMGU`.
`projCut_exists_execution_perStar` at an R_c-shaped arrow. -/
theorem projCut_exists_execution (hMGU : HMGU) (j : Bool) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    ∃ G, WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G :=
  projCut_exists_execution_perStar hMGU j (perStarArrow_of_rcShaped hA hf) hne

/-- **Every execution of `f ∘ π_j` of a per-star arrow is a non-empty, typed, finite single-leaf
arrow from `A × A` to `B`, whose relation is `R_f` on one factor** (support; ledger S0.exec,
S0.sequent, S0.universe; the review of #527, item 6: "separate typed shape/support/relational
adequacy from SplitsWellShaped closure"): for every execution, under every representative and
principal solution that `IsExecution` admits,
- the shape of an arrow from `(5, [])` to `(1, [])`;
- typed at `{(5, []) : A × A, (1, []) : B}`, with finite support;
- a star;
- its relation: `(x, e)` exactly when `x = projPair j c d`, `(c, e) ∈ R_f` and `d` a value of `A`.
No split condition is asked, and none is concluded: two guards of the execution unify when their
stars of `f` do (`projCut_execution` adds the well-shaped splits of an R_c-shaped `f`). The
per-key normal form is `projCut_execution_keys_perStar`. -/
theorem projCut_execution_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A) (hB : κ b = some B)
    (hf : PerStarArrow κ a b f) (hne : ∃ k, Occurs f k) {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) :
    ArrowShape (rootSite 5) (rootSite 1) G ∧ MemberUniverse (projLoc A B) G ∧
      (∃ k, Occurs G k) ∧
      ∀ x e, ArrowRel S (projLoc A B) (rootSite 5) (rootSite 1) G x e ↔
        ∃ c d, IsValue S A d ∧ x = projPair j c d ∧
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f c e := by
  obtain ⟨key, hinj, hon, hper⟩ := projCut_execution_keys_perStar O K hinh j hA hB hf hne hG
  obtain ⟨N, hN⟩ := hf.support
  have hsh : ∀ k s, G k = some s → StarShape (rootSite 5) [rootSite 1] s := fun k s hs => by
    obtain ⟨-, -, hsh, -⟩ := hper ⟨k, by rw [hs]; rfl⟩
    rwa [starAt_eq_of_eq_some hs] at hsh
  have hJS : JointShape (rootSite 5) [rootSite 1] G := JointShape.of_starShape hsh
  have hAS : ArrowShape (rootSite 5) (rootSite 1) G := ArrowShape.of_jointShape hJS
  have hU : MemberUniverse (projLoc A B) G :=
    (projChainPerStar j hf hne).C.memberUniverse_of_execution
      (projSortedPerStar hinh j hA hB hf hne) O K hinh (upCut_supportBelow hN) HubChain.keyedBy hG
  have hfA := hf.shape
  -- the relation, star by star
  have hrelG : ∀ x e, JointRel S (projLoc A B) (rootSite 5) [rootSite 1] G (pairValues x e) ↔
      ∃ c d, IsValue S A d ∧ x = projPair j c d ∧
        JointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] f (pairValues c e) := by
    intro x e
    constructor
    · rintro ⟨k, s, hs, hsv⟩
      obtain ⟨s₀, hs₀, -, hrel⟩ := hper ⟨k, by rw [hs]; rfl⟩
      rw [starAt_eq_of_eq_some hs] at hrel
      obtain ⟨c, d, hd, hx, hc⟩ := (hrel _).mp hsv
      exact ⟨c, d, hd, hx, _, s₀, hs₀, hc⟩
    · rintro ⟨c, d, hd, hx, k, s₀, hs₀, hc⟩
      obtain ⟨o, ho⟩ := hon k (by show (f k).isSome = true; rw [hs₀]; rfl)
      obtain ⟨s₁, hs₁, -, hrel⟩ := hper o
      rw [ho, hs₀] at hs₁
      cases hs₁
      exact ⟨o.val, G.starAt o, (Option.some_get o.property).symm,
        (hrel _).mpr ⟨c, d, hd, hx, hc⟩⟩
  refine ⟨hAS, hU, ?_, fun x e => ?_⟩
  · obtain ⟨k₀, hk₀⟩ := hne
    obtain ⟨o, -⟩ := hon k₀ hk₀
    exact ⟨o.val, o.property⟩
  · show ArrowRel S (projLoc A B) (rootSite 5) (rootSite 1) G (pairValues x e 0)
      (pairValues x e 1) ↔ _
    rw [← jointRel_singleton_iff hAS (pairValues x e), hrelG]
    constructor
    · rintro ⟨c, d, hd, hx, h⟩
      exact ⟨c, d, hd, hx, (jointRel_singleton_iff hfA (pairValues c e)).mp h⟩
    · rintro ⟨c, d, hd, hx, h⟩
      exact ⟨c, d, hd, hx, (jointRel_singleton_iff hfA (pairValues c e)).mpr h⟩

/-- **Every execution of `f ∘ π_j` is a non-empty, typed, finite single-leaf arrow from
`A × A` to `B` with disjoint guards, whose relation is `R_f` on one factor** (support; ledger
S0.exec, S0.sequent, S0.universe, S0.H3c; the review of #493, §2, "P2 proof-interface
recommendation": "Every execution of f∘π_j should have a nonempty, typed finite single-leaf arrow
shape at A×A→B with disjoint guards, and the correct per-source-key normal form"): for every
execution, under every representative and principal solution that `IsExecution` admits,
- the shape of an arrow from `(5, [])` to `(1, [])`;
- typed at `{(5, []) : A × A, (1, []) : B}`, with finite support;
- well-shaped splits: two of its stars whose guards unify are one, their stars of `f` realising
  one input;
- a star;
- its relation: `(x, e)` exactly when `x = projPair j c d`, `(c, e) ∈ R_f` and `d` a value of `A`.
The per-key normal form is `projCut_execution_keys`. The shape, the typing, the star and the
relation are `projCut_execution_perStar`'s, at an R_c-shaped arrow; the well-shaped splits are
added here, from `f`'s disjoint guards (`eq_of_starJointRel_input`). -/
theorem projCut_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (j : Bool) (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) :
    ArrowShape (rootSite 5) (rootSite 1) G ∧ MemberUniverse (projLoc A B) G ∧
      SplitsWellShaped (projLoc A B) G ∧ (∃ k, Occurs G k) ∧
      ∀ x e, ArrowRel S (projLoc A B) (rootSite 5) (rootSite 1) G x e ↔
        ∃ c d, IsValue S A d ∧ x = projPair j c d ∧
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f c e := by
  obtain ⟨hAS, hU, hGne, hrelG⟩ :=
    projCut_execution_perStar O K hinh j hA hB (perStarArrow_of_rcShaped hA hf) hne hG
  obtain ⟨key, hinj, -, hper⟩ := projCut_execution_keys O K hinh j hA hB hf hne hG
  have hsh : ∀ k s, G k = some s → StarShape (rootSite 5) [rootSite 1] s := fun k s hs => by
    obtain ⟨-, -, hsh, -⟩ := hper ⟨k, by rw [hs]; rfl⟩
    rwa [starAt_eq_of_eq_some hs] at hsh
  refine ⟨hAS, hU, splitsWellShaped_of_inputs O union_single_sortAt_left hsh hU.1
    (fun k k' s s' w w' hs hs' hw hw' h0 => ?_), hGne, hrelG⟩
  obtain ⟨s₀, hs₀, -, hrel⟩ := hper ⟨k, by rw [hs]; rfl⟩
  obtain ⟨s₀', hs₀', -, hrel'⟩ := hper ⟨k', by rw [hs']; rfl⟩
  rw [starAt_eq_of_eq_some hs] at hrel
  rw [starAt_eq_of_eq_some hs'] at hrel'
  obtain ⟨c, d, -, hx, hc⟩ := (hrel w).mp hw
  obtain ⟨c', d', -, hx', hc'⟩ := (hrel' w').mp hw'
  have hcc : c = c' := by
    rw [hx, hx'] at h0
    cases j
    · exact (pairTerm_inj h0).1
    · exact (pairTerm_inj h0).2
  have hkk := eq_of_starJointRel_input hA hf hs₀ hs₀' hc hc' hcc
  exact congrArg Subtype.val (hinj ⟨k, _⟩ ⟨k', _⟩ hkk)

/-- **Every star of an execution of `f ∘ π_j` of a per-star arrow is an arrow star** (support;
ledger S1.syntax): the joint refinement's domain (`IsArrowStar`, through
`isArrowStar_of_starShape`). No split condition. -/
theorem projCut_isArrowStar_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (j : Bool) (hA : κ a = some A) (hB : κ b = some B)
    (hf : PerStarArrow κ a b f) (hne : ∃ k, Occurs f k) {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) (o : G.Occurrence) :
    ∃ π t, IsArrowStar (rootSite 5) (rootSite 1) (G.starAt o) π t := by
  obtain ⟨-, hU, -⟩ := projCut_execution_perStar O K hinh j hA hB hf hne hG
  obtain ⟨key, -, -, hper⟩ := projCut_execution_keys_perStar O K hinh j hA hB hf hne hG
  obtain ⟨-, -, hsh, -⟩ := hper o
  exact isArrowStar_of_starShape hsh (hU.1 o.val _ (Option.some_get o.property).symm)

/-- **Every star of an execution of `f ∘ π_j` is an arrow star** (support; ledger S1.syntax): the
joint refinement's domain (`IsArrowStar`, through `isArrowStar_of_starShape`).
`projCut_isArrowStar_perStar` at an R_c-shaped arrow. -/
theorem projCut_isArrowStar (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (j : Bool) (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) (o : G.Occurrence) :
    ∃ π t, IsArrowStar (rootSite 5) (rootSite 1) (G.starAt o) π t :=
  projCut_isArrowStar_perStar O K hinh j hA hB (perStarArrow_of_rcShaped hA hf) hne hG o

end Projections

/-! ## Pairs in a product sort -/

/-- **A term of `T_{a×b}` with a pair at its head has its components in `T_a` and `T_b`**
(support; ledger S0.sorts), through `InTWith.inv_ctorTerm`. -/
theorem InTWith.prod_pairTerm_inv {V : Nat → CaseSort S.Base → Prop} {a b : CaseSort S.Base}
    {u v : Term signature} (h : InTWith S V (.prod a b) (pairTerm u v)) :
    InTWith S V a u ∧ InTWith S V b v := by
  rcases InTWith.inv_ctorTerm h with ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ |
      ⟨-, a', b', u₁, u₂, hu, hτ, h₁, h₂⟩ | ⟨c, us, hf, -⟩
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · obtain ⟨rfl, rfl⟩ := dot_inj hu
    cases hτ
    exact ⟨h₁, h₂⟩
  · exact absurd hf (by simp [GenCtor.symbol, baseSymbol]; omega)

/-! ## The projections at the arrows' placement

`π₁` and `π₂` from `(0, [])` to `(1, [])`, where `M_c^gen`'s arrows sit, with their typing and
their relations at the generated types. That they are case-defined arrows is
`CaseTyped.ProductPairing`'s `caseArrow_projArrow`, which needs the determinacy criterion. -/

/-- **The projection `π_j` from `B × C`, as an arrow at the arrows' placement** (support; ledger
S1.syntax; TFb record 7230026267 §2, l. 59): `[+(0)(pair(x, y)), −(1)(x)]` for `j = false`, `π₁`,
and `[+(0)(pair(x, y)), −(1)(y)]` for `j = true`, `π₂` (`projArrow_false`, `projArrow_true`): the
supplied `projFirstStar` and `projSecondStar` from `(0, [])` to `(1, [])`, where `M_c^gen`'s
arrows sit, indexed by `j` as `projHub` indexes them at the hub's sites. No new syntax. Moved here
from `CaseTyped.ProductPairing` with its relation and typing (`projSort`, `projArrowCtx`,
`projArrow_apply`, `projArrow_typed`, `arrowRel_projArrow`), their statements unchanged (the
review of #519, item 7). -/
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

section ProjectionArrows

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
    obtain ⟨hc, hd⟩ := InTWith.prod_pairTerm_inv hv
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

end ProjectionArrows

/-! ## The joint refinement -/

section Joint

variable {π₁ π₂ : Term signature}

/-- **A principal unifier of two guards, read unscoped at a scope** (support; ledger S1.syntax):
the image of the scope `v`'s variable `y`, reified scope by scope (`ScopeCode.forFin 2`). -/
def jointAt (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) (v : Fin 2) (y : Nat) :
    Term signature :=
  (u.substitution v y).toSource (ScopeCode.forFin 2)

/-- **A unified term is the term under the unifier, read unscoped** (support; ledger S1.syntax). -/
theorem unifiedTerm_eq (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) (v : Fin 2)
    (t : Term signature) : unifiedTerm u v t = Term.subst (jointAt u v) t :=
  SourceDualDescent.toSource_subst_fromTerm _ _ _ _

/-- **The unifier unifies the two guards** (support; ledger S1.syntax). -/
theorem jointAt_solves (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) :
    Term.subst (jointAt u 0) π₁ = Term.subst (jointAt u 1) π₂ := by
  have h := congrArg (ScopedTerm.toSource (ScopeCode.forFin 2)) u.solves
  change ScopedTerm.toSource _ (ScopedTerm.subst _ (ScopedTerm.fromTerm _ _)) =
    ScopedTerm.toSource _ (ScopedTerm.subst _ (ScopedTerm.fromTerm _ _)) at h
  rw [SourceDualDescent.toSource_subst_fromTerm, SourceDualDescent.toSource_subst_fromTerm] at h
  exact h

/-- **A principal unifier as the principal solution of a one-equation family** (support; ledger
S1.syntax). -/
def principalFamilyOfUnifier {q : ScopedEquation signature (Fin 2)}
    (u : ScopedEquation.PrincipalUnifier q) :
    ScopedEquation.PrincipalFamilySolution (fun _ : Unit => q) :=
  ⟨u.substitution, fun _ => u.solves, fun η hη => u.principal η (hη ())⟩

theorem jointAt_eq_unscoped (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    (v : Fin 2) (y : Nat) :
    jointAt u v y = unscopedSubst (by decide) u.substitution ((ScopeCode.forFin 2).encode v y) :=
  (unscopedSubst_encode (by decide) u.substitution v y).symm

/-- **Every unifier of the two guards is an instance of the principal one** (support; ledger
S1.syntax): two substitutions, one for each guard's variables, that make the guards equal factor
through the principal unifier, scope by scope. -/
theorem jointAt_principal (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    {α₁ α₂ : Nat → Term signature} (h : Term.subst α₁ π₁ = Term.subst α₂ π₂) :
    ∃ μ : Nat → Term signature, (∀ y, α₁ y = Term.subst μ (jointAt u 0 y)) ∧
      ∀ y, α₂ y = Term.subst μ (jointAt u 1 y) := by
  have hn : 0 < 2 := by decide
  let code := ScopeCode.forFin 2
  let ρ : Nat → Term signature := fun k =>
    if (ScopeCode.forFinDecode 2 hn k).1 = 0 then α₁ (ScopeCode.forFinDecode 2 hn k).2
    else α₂ (ScopeCode.forFinDecode 2 hn k).2
  have hρ₀ : ∀ y, ρ (code.encode 0 y) = α₁ y := fun y => by
    show (if (ScopeCode.forFinDecode 2 hn (code.encode 0 y)).1 = 0 then _ else _) = _
    rw [ScopeCode.forFinDecode_encode]
    rfl
  have hρ₁ : ∀ y, ρ (code.encode 1 y) = α₂ y := fun y => by
    show (if (ScopeCode.forFinDecode 2 hn (code.encode 1 y)).1 = 0 then _ else _) = _
    rw [ScopeCode.forFinDecode_encode]
    rfl
  obtain ⟨-, hprin⟩ := principal_unscoped hn (principalFamilyOfUnifier u)
  obtain ⟨μ, hμ⟩ := hprin ρ fun _ => by
    show Term.subst ρ ((ScopedTerm.fromTerm 0 π₁).toSource code) =
      Term.subst ρ ((ScopedTerm.fromTerm 1 π₂).toSource code)
    rw [ScopedTerm.toSource_fromTerm, ScopedTerm.toSource_fromTerm, Term.subst_rename,
      Term.subst_rename]
    simp only [hρ₀, hρ₁]
    exact h
  refine ⟨μ, fun y => ?_, fun y => ?_⟩
  · rw [← hρ₀ y, hμ, jointAt_eq_unscoped]
    rfl
  · rw [← hρ₁ y, hμ, jointAt_eq_unscoped]
    rfl

/-- **One sort context types the unifier's image** (support; ledger S0.universe): for guards of one
sort under their contexts, the principal unifier sends each sorted variable of either scope into the
terms of its sort (`SortOracle.principal_typing`, on the one equation). -/
theorem jointAt_ctx (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) {σ : CaseSort S.Base}
    {Γ₁ Γ₂ : SortCtx S} (h₁ : InT S Γ₁ σ π₁) (h₂ : InT S Γ₂ σ π₂) :
    ∃ Γ' : SortCtx S, (∀ y s, Γ₁ y = some s → InT S Γ' s (jointAt u 0 y)) ∧
      ∀ y s, Γ₂ y = some s → InT S Γ' s (jointAt u 1 y) := by
  have hn : 0 < 2 := by decide
  let code := ScopeCode.forFin 2
  let Γun : SortCtx S := fun k =>
    if (ScopeCode.forFinDecode 2 hn k).1 = 0 then Γ₁ (ScopeCode.forFinDecode 2 hn k).2
    else Γ₂ (ScopeCode.forFinDecode 2 hn k).2
  have hΓ₀ : ∀ y, Γun (code.encode 0 y) = Γ₁ y := fun y => by
    show (if (ScopeCode.forFinDecode 2 hn (code.encode 0 y)).1 = 0 then _ else _) = _
    rw [ScopeCode.forFinDecode_encode]
    rfl
  have hΓ₁ : ∀ y, Γun (code.encode 1 y) = Γ₂ y := fun y => by
    show (if (ScopeCode.forFinDecode 2 hn (code.encode 1 y)).1 = 0 then _ else _) = _
    rw [ScopeCode.forFinDecode_encode]
    rfl
  let E : Unit → Term signature × Term signature := fun _ =>
    (Term.rename (code.encode 0) π₁, Term.rename (code.encode 1) π₂)
  obtain ⟨hσ, hprin⟩ := principal_unscoped hn (principalFamilyOfUnifier u)
  have hsrc : ∀ (ρ : Nat → Term signature),
      Term.subst ρ ((ScopedTerm.fromTerm (0 : Fin 2) π₁).toSource code) =
        Term.subst ρ ((ScopedTerm.fromTerm (1 : Fin 2) π₂).toSource code) ↔
      Term.subst ρ (E ()).1 = Term.subst ρ (E ()).2 := fun ρ => by
    rw [ScopedTerm.toSource_fromTerm, ScopedTerm.toSource_fromTerm]
  obtain ⟨Γ', hΓ'₁, -⟩ := O.principal_typing K E
    (fun _ => ⟨σ, inT_rename h₁ hΓ₀, inT_rename h₂ hΓ₁⟩)
    (σ := unscopedSubst hn u.substitution) (fun _ => (hsrc _).mp (hσ ()))
    (fun ρ hρ => hprin ρ fun _ => (hsrc ρ).mpr (hρ ()))
  refine ⟨Γ', fun y s hy => ?_, fun y s hy => ?_⟩
  · rw [jointAt_eq_unscoped]
    exact hΓ'₁ _ s ((hΓ₀ y).trans hy) (hinh s)
  · rw [jointAt_eq_unscoped]
    exact hΓ'₁ _ s ((hΓ₁ y).trans hy) (hinh s)

variable {i o' : StableSite}

theorem jointStar_ray_zero (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    (t₁ t₂ : Term signature) :
    (jointStar i o' u t₁ t₂).2 ⟨0, show 0 < 2 by decide⟩ =
      LocalisedStellar.siteRay true i (Term.subst (jointAt u 0) π₁) := by
  show LocalisedStellar.siteRay true i (unifiedTerm u 0 π₁) = _
  rw [unifiedTerm_eq]

theorem jointStar_ray_one (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    (t₁ t₂ : Term signature) :
    (jointStar i o' u t₁ t₂).2 ⟨1, show 1 < 2 by decide⟩ =
      LocalisedStellar.siteRay false o' (pairTerm (Term.subst (jointAt u 0) t₁)
        (Term.subst (jointAt u 1) t₂)) := by
  show LocalisedStellar.siteRay false o' (pairTerm (unifiedTerm u 0 t₁) (unifiedTerm u 1 t₂)) = _
  rw [unifiedTerm_eq, unifiedTerm_eq]

theorem jointStar_ray_cases (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    (t₁ t₂ : Term signature) (j : Fin (jointStar i o' u t₁ t₂).1) :
    (j.val = 0 ∧ (jointStar i o' u t₁ t₂).2 j =
        LocalisedStellar.siteRay true i (Term.subst (jointAt u 0) π₁)) ∨
      (j.val = 1 ∧ (jointStar i o' u t₁ t₂).2 j =
        LocalisedStellar.siteRay false o' (pairTerm (Term.subst (jointAt u 0) t₁)
          (Term.subst (jointAt u 1) t₂))) := by
  match j with
  | ⟨0, _⟩ => exact .inl ⟨rfl, jointStar_ray_zero u t₁ t₂⟩
  | ⟨1, _⟩ => exact .inr ⟨rfl, jointStar_ray_one u t₁ t₂⟩

/-- **A joint star has the shape of an arrow from `i` to `o'`** (support; ledger S0.sequent): its
two rays, `+i` and `−o'`. -/
theorem starShape_jointStar (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    (t₁ t₂ : Term signature) : StarShape i [o'] (jointStar i o' u t₁ t₂) := by
  refine ⟨fun {j c ℓ w} hj => ?_, ⟨⟨0, show 0 < 2 by decide⟩, _, jointStar_ray_zero u t₁ t₂⟩,
    fun o ho => ?_, fun {j j' c ℓ w w'} hj hj' => ?_⟩
  · rcases jointStar_ray_cases u t₁ t₂ j with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at hj <;>
      obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hj
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, List.mem_singleton.mpr rfl⟩
  · rw [List.mem_singleton.mp ho]
    exact ⟨⟨1, show 1 < 2 by decide⟩, _, jointStar_ray_one u t₁ t₂⟩
  · rcases jointStar_ray_cases u t₁ t₂ j with ⟨h₁, he⟩ | ⟨h₁, he⟩ <;>
      rcases jointStar_ray_cases u t₁ t₂ j' with ⟨h₂, he'⟩ | ⟨h₂, he'⟩
    · exact Fin.ext (h₁.trans h₂.symm)
    · rw [he] at hj
      rw [he'] at hj'
      exact absurd ((LocalisedStellar.siteRay_inj hj).1.trans
        (LocalisedStellar.siteRay_inj hj').1.symm) (by decide)
    · rw [he] at hj
      rw [he'] at hj'
      exact absurd ((LocalisedStellar.siteRay_inj hj).1.trans
        (LocalisedStellar.siteRay_inj hj').1.symm) (by decide)
    · exact Fin.ext (h₁.trans h₂.symm)

variable {L : Location S} {o : StableSite}

/-- **The joint tuples of an arrow star** (support; ledger S0.sequent): with its one guard and its
one output, a tuple is a closed sorted instance of the two. -/
theorem starJointRel_arrowStar_iff {s : RawStar signature} {π t : Term signature}
    (ha : IsArrowStar i o s π t) (v : Nat → Term signature) :
    StarJointRel S L i [o] s v ↔ ∃ Γ : SortCtx S, (∀ j, RayTyped S L Γ (s.2 j)) ∧
      ∃ α, ClosedSorted S Γ α ∧ Term.subst α π = v 0 ∧ Term.subst α t = v 1 := by
  obtain ⟨p, q, hp, hq, hpl⟩ := ha
  have hin : ∀ j π', s.2 j = LocalisedStellar.siteRay true i π' → π' = π := fun j π' hj => by
    by_cases hjp : j = p
    · subst hjp
      exact (LocalisedStellar.siteRay_inj (hj.symm.trans hp)).2.2
    · by_cases hjq : j = q
      · subst hjq
        exact absurd (LocalisedStellar.siteRay_inj (hj.symm.trans hq)).1 (by decide)
      · have := hpl j hjp hjq
        rw [hj] at this
        exact absurd this LocalisedStellar.siteRay_not_plain
  have hout : ∀ j t', s.2 j = LocalisedStellar.siteRay false o t' → t' = t := fun j t' hj => by
    by_cases hjq : j = q
    · subst hjq
      exact (LocalisedStellar.siteRay_inj (hj.symm.trans hq)).2.2
    · by_cases hjp : j = p
      · subst hjp
        exact absurd (LocalisedStellar.siteRay_inj (hj.symm.trans hp)).1 (by decide)
      · have := hpl j hjp hjq
        rw [hj] at this
        exact absurd this LocalisedStellar.siteRay_not_plain
  constructor
  · rintro ⟨Γ, hΓ, α, hα, hi, ho⟩
    exact ⟨Γ, hΓ, α, hα, hi p π hp, ho 0 (show 0 < 1 by decide) q t hq⟩
  · rintro ⟨Γ, hΓ, α, hα, hi, ho⟩
    refine ⟨Γ, hΓ, α, hα, fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
    · rw [hin j π' hj]
      exact hi
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      rw [hout j t' hj]
      exact ho

end Joint

/-! ### The joint star of two operands, each with its own location and output sort

The operands are typed at two locations, with outputs `o₁ : τ₁` and `o₂ : τ₂`, and the joint
output at `o' : τ₁ × τ₂`, as `f × g` needs (`CaseTyped.ProductPairing`). The one-location forms,
as `f × f` needs them, follow as instances. -/

section JointTwo

variable {π₁ π₂ : Term signature} {i o₁ o₂ o' : StableSite}

/-- **A joint star of typed guards and outputs is typed, two output sorts** (support; ledger
S0.universe): under a context of the unifier's image (`jointAt_ctx`), its guard is in `T_σ` and
its pair of outputs in `T_{τ₁ × τ₂}`. Moved here from `CaseTyped.ProductPairing`, its statement
unchanged (the review of #519, item 7); `jointStar_typed_of_ctx` is its case of one output sort.
-/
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
their guards: (⇒) through the sorted groundings of a closed instance, scope by scope; (⇐) through
principality (`jointAt_principal`), the two instances agreeing on the guards. Moved here from
`CaseTyped.ProductPairing`, its statement unchanged (the review of #519, item 7);
`starJointRel_jointStar_iff` is its case of one location and one output sort. -/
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

/-! ### The one-location forms -/

section JointOne

variable {π₁ π₂ : Term signature}

variable {i o' : StableSite}

variable {L : Location S} {o : StableSite}

/-- **A joint star of typed guards and outputs is typed** (support; ledger S0.universe): under a
context of the unifier's image (`jointAt_ctx`), its guard is in `T_σ` and its pair of outputs in
`T_{τ × τ}`. `jointStar_typed_of_ctx_two` with one output sort. -/
theorem jointStar_typed_of_ctx {σ τ : CaseSort S.Base} (hip : L.sites i)
    (hσi : L.sortAt i = some σ) (ho' : L.sites o') (hτo' : L.sortAt o' = some (.prod τ τ))
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) {t₁ t₂ : Term signature}
    {Γ₁ Γ₂ Γ' : SortCtx S} (hπ₁ : InT S Γ₁ σ π₁) (ht₁ : InT S Γ₁ τ t₁) (ht₂ : InT S Γ₂ τ t₂)
    (h₁ : ∀ y s, Γ₁ y = some s → InT S Γ' s (jointAt u 0 y))
    (h₂ : ∀ y s, Γ₂ y = some s → InT S Γ' s (jointAt u 1 y)) :
    ∀ j, RayTyped S L Γ' ((jointStar i o' u t₁ t₂).2 j) :=
  jointStar_typed_of_ctx_two hip hσi ho' hτo' u hπ₁ ht₁ ht₂ h₁ h₂

/-- **The joint tuples of a joint star** (support; ledger S0.sequent; TFb's R7, TFb report l. 168;
the review of #493, §2: the joint relation at `A×A → B×B`): `(x, pair(e₁, e₂))` exactly when
`(x, e₁)` is a tuple of the first arrow star and `(x, e₂)` of the second, for every principal
unifier of their guards. `starJointRel_jointStar_iff_two` with both operands at one location and
one output sort. -/
theorem starJointRel_jointStar_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) {σ τ : CaseSort S.Base} {L₁ L₂ : Location S}
    (hσ₁ : L₁.sortAt i = some σ) (hτ₁ : L₁.sortAt o = some τ) (hi₂ : L₂.sites i)
    (hσ₂ : L₂.sortAt i = some σ) (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ τ))
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) {s₁ s₂ : RawStar signature}
    {t₁ t₂ : Term signature} (ha₁ : IsArrowStar i o s₁ π₁ t₁) (ha₂ : IsArrowStar i o s₂ π₂ t₂)
    (hT₁ : StarTyped S L₁ s₁) (hT₂ : StarTyped S L₁ s₂) (v : Nat → Term signature) :
    StarJointRel S L₂ i [o'] (jointStar i o' u t₁ t₂) v ↔
      ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧ StarJointRel S L₁ i [o] s₁ (pairValues (v 0) e₁) ∧
        StarJointRel S L₁ i [o] s₂ (pairValues (v 0) e₂) :=
  starJointRel_jointStar_iff_two O K hinh hσ₁ hτ₁ hσ₁ hτ₁ hi₂ hσ₂ ho₂ hτ₂ u ha₁ ha₂ hT₁ hT₂ v

end JointOne

/-! ## A joint refinement, star by star and as a whole -/

/-- **Two stars of a constellation with well-shaped splits that realise one input value are one**
(support; ledger S0.H3c): two distinct stars with a `+` ray at the case-typed input are
alternatives of its split, whose guards do not unify, but a common instance unifies them. -/
theorem eq_of_starJointRel_of_splits {L : Location S} {i : StableSite} {os : List StableSite}
    {G : RawConstellation signature} (hsp : SplitsWellShaped L G) (hJS : JointShape i os G)
    (hct : L.IsCaseTyped i) {k k' : Nat} {s s' : RawStar signature} (hs : G k = some s)
    (hs' : G k' = some s') {w w' : Nat → Term signature} (h : StarJointRel S L i os s w)
    (h' : StarJointRel S L i os s' w') (h0 : w 0 = w' 0) : k = k' := by
  refine Decidable.byContradiction fun hne => ?_
  have hk : Occurs G k := by
    unfold Occurs
    rw [hs]
    rfl
  have hk' : Occurs G k' := by
    unfold Occurs
    rw [hs']
    rfl
  obtain ⟨p, π, hp⟩ := hJS.input k hk
  obtain ⟨p', π', hp'⟩ := hJS.input k' hk'
  have halt : IsAlternative L G k i := ⟨hct, ⟨p, π, hp⟩, k', Ne.symm hne, ⟨p', π', hp'⟩⟩
  have halt' : IsAlternative L G k' i := ⟨hct, ⟨p', π', hp'⟩, k, hne, ⟨p, π, hp⟩⟩
  obtain ⟨-, -, θ, -, hin, -⟩ := h
  obtain ⟨-, -, θ', -, hin', -⟩ := h'
  obtain ⟨j, hj, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨j', hj', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs' p').symm.trans hp')
  exact hsp.disjoint k k' i halt halt' hne p p' π π' hp hp'
    ⟨θ, θ', by rw [hin j π hj, hin' j' π' hj', h0]⟩

/-- **A pair of indices below `M` in the second coordinate is coded injectively** (support; no
ledger item): `M * a + b`. -/
theorem pairCode_inj {M a b a' b' : Nat} (hb : b < M) (hb' : b' < M)
    (h : M * a + b = M * a' + b') : a = a' ∧ b = b' := by
  have hM : 0 < M := by omega
  have e₁ := congrArg (· / M) h
  have e₂ := congrArg (· % M) h
  simp only [Nat.mul_add_div hM, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb', Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at e₁ e₂
  omega

/-! ### Two operands, each with its own location and output sort -/

section JointRefinementTwo

variable {p o₁ o₂ o' : StableSite} {σ τ₁ τ₂ : CaseSort S.Base} {L₁ L₁' L₂ : Location S}
  {G₁ G₂ F : RawConstellation signature}

/-- **Every star of a joint refinement of two operands of their own sorts** (support; ledger
S0.sequent, S0.universe): for an arbitrary joint refinement, whatever its principal unifiers and
variants, each star has the shape of an arrow from `p` to `o'`, is typed at `L₂`, and its tuples
are `(x, pair(e₁, e₂))` with `(x, e₁)` a tuple of its first operand's star, at `L₁`, and
`(x, e₂)` of its second's, at `L₁'`. Moved here from `CaseTyped.ProductPairing`, its statement
unchanged (the review of #519, item 7); `jointRefinement_star` is its case of one location. -/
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
one input is matched, since their guards then unify. Moved here from `CaseTyped.ProductPairing`,
its statement unchanged (the review of #519, item 7); `jointRefinement_jointRel_iff` is its case
of one location. -/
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

/-- **A joint refinement of typed, finite operands of their own sorts is typed, finite and has the
joint shape** (support; ledger S0.universe; the review of #527, item 6: "separate typed
shape/support/relational adequacy from SplitsWellShaped closure"): each star is a variant of a
joint star, of the shape of an arrow from `p` to `o'` and typed (`jointRefinement_star_two`), and
the keys, injective, bound the support by the operands'. No split condition on the operands, and
none concluded: a joint refinement of operands with unifiable guards has unifiable guards
(`jointRefinement_universe_two` adds the well-shaped splits of operands that have them). -/
theorem jointRefinement_universe_two_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁)
    (hσ₁' : L₁'.sortAt p = some σ) (hτ₁' : L₁'.sortAt o₂ = some τ₂) (hp₂ : L₂.sites p)
    (hσ₂ : L₂.sortAt p = some σ) (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂))
    (hU₁ : UniverseOne L₁ G₁) (hU₂ : UniverseOne L₁' G₂)
    (hF : IsJointRefinement p o₁ o₂ o' G₁ G₂ F) :
    JointShape p [o'] F ∧ UniverseOne L₂ F := by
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
  exact ⟨JointShape.of_starShape hsh, hFT, hfin⟩

/-- **A joint refinement of typed, finite operands of their own sorts with well-shaped splits is
typed, finite, has the joint shape and well-shaped splits** (support; ledger S0.universe,
S0.H3c): two of its stars realising one input have operand stars realising it, which each
operand's splits make one, so their keys, and the stars, are one. Moved here from
`CaseTyped.ProductPairing`, its statement unchanged (the review of #519, item 7);
`jointRefinement_universe` is its case of one location. The shape, the typing and the support are
`jointRefinement_universe_two_perStar`'s, which asks no splits; the splits are added here. -/
theorem jointRefinement_universe_two (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁)
    (hct₁ : L₁.IsCaseTyped p) (hσ₁' : L₁'.sortAt p = some σ) (hτ₁' : L₁'.sortAt o₂ = some τ₂)
    (hct₁' : L₁'.IsCaseTyped p) (hp₂ : L₂.sites p) (hσ₂ : L₂.sortAt p = some σ)
    (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂)) (hU₁ : UniverseOne L₁ G₁)
    (hU₂ : UniverseOne L₁' G₂) (hJ₁ : JointShape p [o₁] G₁) (hJ₂ : JointShape p [o₂] G₂)
    (hsp₁ : SplitsWellShaped L₁ G₁) (hsp₂ : SplitsWellShaped L₁' G₂)
    (hF : IsJointRefinement p o₁ o₂ o' G₁ G₂ F) :
    JointShape p [o'] F ∧ UniverseOne L₂ F ∧ SplitsWellShaped L₂ F := by
  obtain ⟨hJS, hU⟩ := jointRefinement_universe_two_perStar O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂
    ho₂ hτ₂ hU₁ hU₂ hF
  obtain ⟨-, -, key, hinj, -, hstar⟩ := hF
  have per := jointRefinement_star_two O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂ ho₂ hτ₂ hU₁.1 hU₂.1
    hstar
  have hsh : ∀ c s, F c = some s → StarShape p [o'] s := fun c s hs => by
    have := (per ⟨c, by rw [hs]; rfl⟩).1
    rwa [starAt_eq_of_eq_some hs] at this
  refine ⟨hJS, hU, splitsWellShaped_of_inputs O hσ₂ hsh hU.1
    fun c c' s s' w w' hs hs' hw hw' h0 => ?_⟩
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

/-! ### The one-location forms -/

section JointRefinement

variable {p o o' : StableSite} {σ τ : CaseSort S.Base} {L₁ L₂ : Location S}
  {G₁ G₂ F : RawConstellation signature}

/-- **Every star of a joint refinement, from its pair** (support; ledger S0.sequent,
S0.universe; the review of #493, §2: "every joint refinement of these should have the typed finite
shape, nonempty support, disjoint guards and its joint relation at `A×A → B×B`"): for an arbitrary
joint refinement, whatever its principal unifiers and variants, each star has the shape of an arrow
from `p` to `o'`, is typed at `L₂` when its operands are typed at `L₁`, and its tuples are
`(x, pair(e₁, e₂))` with `(x, e₁)` a tuple of its first operand's star and `(x, e₂)` of its
second's. `jointRefinement_star_two` with both operands at one location. -/
theorem jointRefinement_star (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o = some τ) (hp₂ : L₂.sites p)
    (hσ₂ : L₂.sortAt p = some σ) (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ τ))
    (hT₁ : Typed S L₁ G₁) (hT₂ : Typed S L₁ G₂)
    {key : F.Occurrence → G₁.Occurrence × G₂.Occurrence}
    (hstar : ∀ c, ∃ π₁ t₁ π₂ t₂, IsArrowStar p o (G₁.starAt (key c).1) π₁ t₁ ∧
      IsArrowStar p o (G₂.starAt (key c).2) π₂ t₂ ∧
      ∃ u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂),
        (F.starAt c).Variant (jointStar p o' u t₁ t₂)) (c : F.Occurrence) :
    StarShape p [o'] (F.starAt c) ∧ StarTyped S L₂ (F.starAt c) ∧
      ∀ v, StarJointRel S L₂ p [o'] (F.starAt c) v ↔
        ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
          StarJointRel S L₁ p [o] (G₁.starAt (key c).1) (pairValues (v 0) e₁) ∧
          StarJointRel S L₁ p [o] (G₂.starAt (key c).2) (pairValues (v 0) e₂) :=
  jointRefinement_star_two O K hinh hσ₁ hτ₁ hσ₁ hτ₁ hp₂ hσ₂ ho₂ hτ₂ hT₁ hT₂ hstar c

/-- **The joint relation of a joint refinement** (support; ledger S0.sequent; TFb's R7; the review
of #493, §2): `(x, pair(e₁, e₂))` exactly when `(x, e₁)` is in the first operand's relation and
`(x, e₂)` in the second's; all ordered pairs of operand stars realising one input are matched, since
their guards then unify. `jointRefinement_jointRel_iff_two` with both operands at one location. -/
theorem jointRefinement_jointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o = some τ)
    (hp₂ : L₂.sites p) (hσ₂ : L₂.sortAt p = some σ) (ho₂ : L₂.sites o')
    (hτ₂ : L₂.sortAt o' = some (.prod τ τ)) (hT₁ : Typed S L₁ G₁) (hT₂ : Typed S L₁ G₂)
    (hF : IsJointRefinement p o o o' G₁ G₂ F) (v : Nat → Term signature) :
    JointRel S L₂ p [o'] F v ↔ ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
      JointRel S L₁ p [o] G₁ (pairValues (v 0) e₁) ∧
      JointRel S L₁ p [o] G₂ (pairValues (v 0) e₂) :=
  jointRefinement_jointRel_iff_two O K hinh hσ₁ hτ₁ hσ₁ hτ₁ hp₂ hσ₂ ho₂ hτ₂ hT₁ hT₂ hF v

/-- **A joint refinement of typed, finite operands with well-shaped splits is typed, finite, has the
joint shape and well-shaped splits** (support; ledger S0.universe, S0.H3c; the review of #493, §2):
two of its stars realising one input have operand stars realising it, which the operands' splits
make one, so their keys, and the stars, are one. `jointRefinement_universe_two` with both operands
at one location. -/
theorem jointRefinement_universe (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o = some τ)
    (hct₁ : L₁.IsCaseTyped p) (hp₂ : L₂.sites p) (hσ₂ : L₂.sortAt p = some σ)
    (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ τ)) (hU₁ : UniverseOne L₁ G₁)
    (hU₂ : UniverseOne L₁ G₂) (hJ₁ : JointShape p [o] G₁) (hJ₂ : JointShape p [o] G₂)
    (hsp₁ : SplitsWellShaped L₁ G₁) (hsp₂ : SplitsWellShaped L₁ G₂)
    (hF : IsJointRefinement p o o o' G₁ G₂ F) :
    JointShape p [o'] F ∧ UniverseOne L₂ F ∧ SplitsWellShaped L₂ F :=
  jointRefinement_universe_two O K hinh hσ₁ hτ₁ hct₁ hσ₁ hτ₁ hct₁ hp₂ hσ₂ ho₂ hτ₂ hU₁ hU₂ hJ₁ hJ₂
    hsp₁ hsp₂ hF

end JointRefinement

/-! ## A joint refinement exists -/

/-- **Two unifiable guards give a solvable guard equation** (support; ledger S1.syntax): both
scopes' substitutions, put in the scope `0`. -/
theorem guardEquation_solvable {π₁ π₂ : Term signature} (h : LocalisedStellar.Unifiable π₁ π₂) :
    ∃ θ, ScopedEquation.Satisfied θ (guardEquation π₁ π₂) := by
  obtain ⟨α, β, hαβ⟩ := h
  have e₁ := scopedSubst_fromTerm_tagged (fun _ : Fin 2 => (0 : Fin 2))
    (fun v : Fin 2 => if v = 0 then α else β) 0 π₁
  have e₂ := scopedSubst_fromTerm_tagged (fun _ : Fin 2 => (0 : Fin 2))
    (fun v : Fin 2 => if v = 0 then α else β) 1 π₂
  refine ⟨_, e₁.trans (Eq.trans ?_ e₂.symm)⟩
  show ScopedTerm.fromTerm 0 (Term.subst α π₁) = ScopedTerm.fromTerm 0 (Term.subst β π₂)
  rw [hαβ]

/-- **A joint refinement exists** (support; ledger S1.syntax, L.hMGU; TFb's R7): under `HMGU`, for
finite operands of arrow stars, one star for each pair of stars whose guards unify, coded
`(M + 1) * k₁ + k₂`, with a principal unifier of their guards. The guards and outputs of the
operand stars, the decision whether two guards unify and the unifiers are taken by choice. -/
theorem exists_jointRefinement (hMGU : HMGU) {i o₁ o₂ o : StableSite}
    {G₁ G₂ : RawConstellation signature} {M₂ : Nat} (hM₂ : G₂.SupportBelow M₂)
    (h₁ : ∀ k : G₁.Occurrence, ∃ π t, IsArrowStar i o₁ (G₁.starAt k) π t)
    (h₂ : ∀ k : G₂.Occurrence, ∃ π t, IsArrowStar i o₂ (G₂.starAt k) π t) :
    ∃ F, IsJointRefinement i o₁ o₂ o G₁ G₂ F := by
  classical
  let gd₁ : G₁.Occurrence → Term signature := fun k => Classical.choose (h₁ k)
  let ot₁ : G₁.Occurrence → Term signature := fun k =>
    Classical.choose (Classical.choose_spec (h₁ k))
  have ha₁ : ∀ k, IsArrowStar i o₁ (G₁.starAt k) (gd₁ k) (ot₁ k) := fun k =>
    Classical.choose_spec (Classical.choose_spec (h₁ k))
  let gd₂ : G₂.Occurrence → Term signature := fun k => Classical.choose (h₂ k)
  let ot₂ : G₂.Occurrence → Term signature := fun k =>
    Classical.choose (Classical.choose_spec (h₂ k))
  have ha₂ : ∀ k, IsArrowStar i o₂ (G₂.starAt k) (gd₂ k) (ot₂ k) := fun k =>
    Classical.choose_spec (Classical.choose_spec (h₂ k))
  let uF : ∀ (k₁ : G₁.Occurrence) (k₂ : G₂.Occurrence),
      LocalisedStellar.Unifiable (gd₁ k₁) (gd₂ k₂) →
        ScopedEquation.PrincipalUnifier (guardEquation (gd₁ k₁) (gd₂ k₂)) :=
    fun k₁ k₂ h => Classical.choice (hMGU 2 _ (guardEquation_solvable h))
  let N := M₂ + 1
  let F : RawConstellation signature := fun n =>
    if h : (G₁ (n / N)).isSome = true ∧ (G₂ (n % N)).isSome = true then
      if hu : LocalisedStellar.Unifiable (gd₁ ⟨n / N, h.1⟩) (gd₂ ⟨n % N, h.2⟩) then
        some (jointStar i o (uF ⟨n / N, h.1⟩ ⟨n % N, h.2⟩ hu) (ot₁ ⟨n / N, h.1⟩)
          (ot₂ ⟨n % N, h.2⟩))
      else none
    else none
  have hcond : ∀ n, (F n).isSome = true →
      (G₁ (n / N)).isSome = true ∧ (G₂ (n % N)).isSome = true := fun n hn => by
    refine Decidable.byContradiction fun h => ?_
    have : F n = none := dite_eq_right h
    rw [this] at hn
    cases hn
  have hunif : ∀ n (hn : (F n).isSome = true), LocalisedStellar.Unifiable
      (gd₁ ⟨n / N, (hcond n hn).1⟩) (gd₂ ⟨n % N, (hcond n hn).2⟩) := fun n hn => by
    refine Decidable.byContradiction fun hu => ?_
    have : F n = none := by
      show (if h : (G₁ (n / N)).isSome = true ∧ (G₂ (n % N)).isSome = true then _ else none) = _
      rw [dite_eq_left (hcond n hn), dite_eq_right hu]
    rw [this] at hn
    cases hn
  have hF_eq : ∀ n (hn : (F n).isSome = true), F n = some (jointStar i o
      (uF ⟨n / N, (hcond n hn).1⟩ ⟨n % N, (hcond n hn).2⟩ (hunif n hn))
      (ot₁ ⟨n / N, (hcond n hn).1⟩) (ot₂ ⟨n % N, (hcond n hn).2⟩)) := fun n hn => by
    show (if h : (G₁ (n / N)).isSome = true ∧ (G₂ (n % N)).isSome = true then _ else none) = _
    rw [dite_eq_left (hcond n hn), dite_eq_left (hunif n hn)]
  refine ⟨F, h₁, h₂, fun c => (⟨c.val / N, (hcond c.val c.property).1⟩,
    ⟨c.val % N, (hcond c.val c.property).2⟩), fun c c' h => ?_,
    fun k₁ k₂ π₁ t₁ π₂ t₂ hk₁ hk₂ hu => ?_, fun c => ?_⟩
  · have e₁ := congrArg (fun x => x.1.val) h
    have e₂ := congrArg (fun x => x.2.val) h
    simp only at e₁ e₂
    exact Subtype.ext (by rw [← Nat.div_add_mod c.val N, ← Nat.div_add_mod c'.val N, e₁, e₂])
  · have hk₂lt : k₂.val < N := by have := hM₂ _ k₂.property; omega
    have hdiv : (N * k₁.val + k₂.val) / N = k₁.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk₂lt, Nat.add_zero]
    have hmod : (N * k₁.val + k₂.val) % N = k₂.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk₂lt]
    have hocc : (G₁ ((N * k₁.val + k₂.val) / N)).isSome = true ∧
        (G₂ ((N * k₁.val + k₂.val) % N)).isSome = true := by
      rw [hdiv, hmod]
      exact ⟨k₁.property, k₂.property⟩
    have hk₁' : (⟨(N * k₁.val + k₂.val) / N, hocc.1⟩ : G₁.Occurrence) = k₁ := Subtype.ext hdiv
    have hk₂' : (⟨(N * k₁.val + k₂.val) % N, hocc.2⟩ : G₂.Occurrence) = k₂ := Subtype.ext hmod
    have hu' : LocalisedStellar.Unifiable (gd₁ ⟨(N * k₁.val + k₂.val) / N, hocc.1⟩)
        (gd₂ ⟨(N * k₁.val + k₂.val) % N, hocc.2⟩) := by
      rw [hk₁', hk₂', (IsArrowStar.unique (ha₁ k₁) hk₁).1, (IsArrowStar.unique (ha₂ k₂) hk₂).1]
      exact hu
    have hsome : (F (N * k₁.val + k₂.val)).isSome = true := by
      show (if h : (G₁ ((N * k₁.val + k₂.val) / N)).isSome = true ∧
          (G₂ ((N * k₁.val + k₂.val) % N)).isSome = true then _ else none).isSome = true
      rw [dite_eq_left hocc, dite_eq_left hu']
      rfl
    exact ⟨⟨_, hsome⟩, Prod.ext hk₁' hk₂'⟩
  · refine ⟨gd₁ _, ot₁ _, gd₂ _, ot₂ _, ha₁ _, ha₂ _, uF _ _ (hunif c.val c.property), ?_⟩
    have hs : F.starAt c = jointStar i o (uF _ _ (hunif c.val c.property)) (ot₁ _) (ot₂ _) :=
      Option.get_of_eq_some c.property (hF_eq c.val c.property)
    rw [hs]
    exact RawStar.Variant.refl _

/-! ## `f × f`, and `f × g` unfolded -/

/-- **The location of `f × f`**, `{(5, []) : A × A, (3, []) : B × B}` (support; ledger
S0.interface). -/
abbrev prodLoc (A B : CaseSort S.Base) : Location S :=
  (Location.single (rootSite 5) (.prod A A)).union (Location.single (rootSite 3) (.prod B B))

section ProdTwice

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **A star of a per-star arrow realises a pair of its relation** (support; ledger S0.pres): the
sorted grounding of the identity, under the star's context cut down to its variables, every sort
being inhabited. The star's shape and its typing are all it reads. -/
theorem exists_arrowRel_of_occurs_perStar (O : SortOracle S) (hf : PerStarArrow κ a b f)
    {k : Nat} (hk : Occurs f k) :
    ∃ c e, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f c e := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨Γ, hΓs⟩ := hf.typed k s hs
  obtain ⟨p, π, hp⟩ := hf.shape.input k hk
  obtain ⟨q, t, hq⟩ := hf.shape.output k hk
  obtain ⟨i₀, hi₀, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  exact ⟨_, _, k, s, restrictCtx Γ s, hs, RayTyped.restrictCtx hΓs, i₀, i₁, π, t, hi₀, hi₁,
    O.sortedGrounding (restrictCtx Γ s) Term.var,
    O.closedSorted_sortedGrounding (fun x s' hx => sortInhabited_of_restrictCtx hΓs hx) _,
    rfl, rfl⟩

/-- **A star of an R_c-shaped arrow realises a pair of its relation** (support; ledger S0.pres):
the sorted grounding of the identity, under the star's context cut down to its variables, every
sort being inhabited. `exists_arrowRel_of_occurs_perStar` at an R_c-shaped arrow. -/
theorem exists_arrowRel_of_occurs (O : SortOracle S) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} (hk : Occurs f k) :
    ∃ c e, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f c e :=
  exists_arrowRel_of_occurs_perStar O (perStarArrow_of_rcShaped hA hf) hk

end ProdTwice

/-! ### `f × g`, unfolded: the two projections' executions and a joint refinement of the two

`f × f` (`ProdTwice`) and `f × g` (`CaseTyped.ProductPairing`'s `ProdOf`) are an execution of
`f ∘ π₁`, one of `g ∘ π₂`, and a joint refinement of the two into an output site. Their existence
and their relation are read here once, for two arrows and any output site; `f × f`, at `(3, [])`,
and `f × g`, at `(1, [])`, are the instances (the review of #519, item 7). -/

section JointProjections

variable {κ₁ κ₂ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **Executions of `f ∘ π₁` and of `g ∘ π₂`, and a joint refinement of the two, exist, for
per-star arrows** (support; ledger S1.syntax, L.hMGU; DT report l. 273; the review of #527, item 6:
"Reuse jointProjections, hub cuts and key machinery, not a new semantics"): under `HMGU`, for
per-star arrows `f : A → B` and `g : A → C` with a star each and any output site `o'`, an
execution of each projection's cut, whose stars are arrow stars, and a joint refinement of the two
into `o'` (`exists_jointRefinement`). No split condition: two guards of `f`, or of `g`, may unify,
or be equal. `HMGU` enters in existence only. -/
theorem exists_jointProjections_perStar (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k)
    (o' : StableSite) :
    ∃ G₁ G₂ F, WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub false) f G₁ ∧
      WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub true) g G₂ ∧
      IsJointRefinement (rootSite 5) (rootSite 1) (rootSite 1) o' G₁ G₂ F := by
  obtain ⟨G₁, hG₁⟩ := projCut_exists_execution_perStar hMGU false hf hfne
  obtain ⟨G₂, hG₂⟩ := projCut_exists_execution_perStar hMGU true hg hgne
  obtain ⟨-, hU₂, -⟩ := projCut_execution_perStar O K hinh true hA₂ hC hg hgne hG₂
  obtain ⟨M₂, hM₂⟩ := hU₂.2
  obtain ⟨F, hF⟩ := exists_jointRefinement hMGU (o := o') hM₂
    (projCut_isArrowStar_perStar O K hinh false hA₁ hB hf hfne hG₁)
    (projCut_isArrowStar_perStar O K hinh true hA₂ hC hg hgne hG₂)
  exact ⟨G₁, G₂, F, hG₁, hG₂, hF⟩

/-- **Executions of `f ∘ π₁` and of `g ∘ π₂`, and a joint refinement of the two, exist** (support;
ledger S1.syntax, L.hMGU; DT report l. 273): under `HMGU`, for R_c-shaped `f : A → B` and
`g : A → C` with a star each and any output site `o'`, an execution of each projection's cut,
whose stars are arrow stars, and a joint refinement of the two into `o'`
(`exists_jointRefinement`). `exists_prodTwice` is its case `g = f` at `(3, [])`.
`exists_jointProjections_perStar` at R_c-shaped arrows. -/
theorem exists_jointProjections (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    (o' : StableSite) :
    ∃ G₁ G₂ F, WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub false) f G₁ ∧
      WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub true) g G₂ ∧
      IsJointRefinement (rootSite 5) (rootSite 1) (rootSite 1) o' G₁ G₂ F :=
  exists_jointProjections_perStar hMGU O K hinh hA₁ hB (perStarArrow_of_rcShaped hA₁ hf) hfne hA₂
    hC (perStarArrow_of_rcShaped hA₂ hg) hgne o'

/-- **Every joint refinement of an execution of `f ∘ π₁` and one of `g ∘ π₂`, for per-star arrows,
is a non-empty, typed, finite single-leaf arrow from `A × A` to `B × C`, whose relation is
`R_f × R_g`** (support; ledger S0.sequent, S0.universe; the review of #527, item 6: "separate
typed shape/support/relational adequacy from SplitsWellShaped closure; an ill-split factor may
give an ill-split result"): for per-star arrows `f : A → B` and `g : A → C` with a star each,
every execution of `f ∘ π₁` and of `g ∘ π₂` and every joint refinement `F` of the two into an
output site `o'`, whatever its principal unifiers and variants, at any location `L₂` with
`(5, []) : A × A` and `o' : B × C`, `F` has the shape of an arrow from `(5, [])` to `o'`, is typed
with finite support, has a star, and `(x, w)` is in its relation exactly when `x = pair(c, d)` and
`w = pair(e₁, e₂)` with `(c, e₁) ∈ R_f` and `(d, e₂) ∈ R_g`, the two factors independent. An
equality of relations. No split condition is asked of `f` or `g`, and none is concluded of `F`:
`jointProjections_execution` adds the well-shaped splits of R_c-shaped factors. -/
theorem jointProjections_execution_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : PerStarArrow κ₁ a b f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : PerStarArrow κ₂ a b g) (hgne : ∃ k, Occurs g k)
    {L₂ : Location S} {o' : StableSite} (hp₂ : L₂.sites (rootSite 5))
    (hσ₂ : L₂.sortAt (rootSite 5) = some (.prod A A)) (ho₂ : L₂.sites o')
    (hτ₂ : L₂.sortAt o' = some (.prod B C)) {G₁ G₂ F : RawConstellation signature}
    (hG₁ : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub false) f G₁)
    (hG₂ : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub true) g G₂)
    (hJR : IsJointRefinement (rootSite 5) (rootSite 1) (rootSite 1) o' G₁ G₂ F) :
    JointShape (rootSite 5) [o'] F ∧ UniverseOne L₂ F ∧ (∃ c, Occurs F c) ∧
      ∀ v, JointRel S L₂ (rootSite 5) [o'] F v ↔
        ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g d e₂ := by
  obtain ⟨hAS₁, hU₁, -, hrel₁⟩ := projCut_execution_perStar O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨hAS₂, hU₂, -, hrel₂⟩ := projCut_execution_perStar O K hinh true hA₂ hC hg hgne hG₂
  have hσ₁ : (projLoc A B).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁ : (projLoc A B).sortAt (rootSite 1) = some B := union_single_sortAt_right (by decide)
  have hσ₁' : (projLoc A C).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁' : (projLoc A C).sortAt (rootSite 1) = some C := union_single_sortAt_right (by decide)
  obtain ⟨hJS, hU⟩ := jointRefinement_universe_two_perStar O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂
    ho₂ hτ₂ hU₁ hU₂ hJR
  have hrel : ∀ v, JointRel S L₂ (rootSite 5) [o'] F v ↔
      ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
        ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
        ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g d e₂ := by
    intro v
    rw [jointRefinement_jointRel_iff_two O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂ ho₂ hτ₂ hU₁.1 hU₂.1
      hJR v]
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
  refine ⟨hJS, hU, ?_, hrel⟩
  obtain ⟨k₀, hk₀⟩ := hfne
  obtain ⟨l₀, hl₀⟩ := hgne
  obtain ⟨c₀, e₀, h₀⟩ := exists_arrowRel_of_occurs_perStar O hf hk₀
  obtain ⟨d₀, e₀', h₀'⟩ := exists_arrowRel_of_occurs_perStar O hg hl₀
  obtain ⟨c, s, hs, -⟩ := (hrel (pairValues (pairTerm c₀ d₀) (pairTerm e₀ e₀'))).mpr
    ⟨c₀, d₀, e₀, e₀', rfl, rfl, h₀, h₀'⟩
  exact ⟨c, by show (F c).isSome = true; rw [hs]; rfl⟩

/-- **Every joint refinement of an execution of `f ∘ π₁` and one of `g ∘ π₂` is a non-empty, typed,
finite single-leaf arrow from `A × A` to `B × C` with disjoint guards, whose relation is
`R_f × R_g`** (support; ledger S0.sequent, S0.universe, S0.H3c; the review of #493, §2: "Every
joint refinement of these should have the corresponding typed finite shape, nonempty support, guard
disjointness and joint relation"; "matching pairs are all ordered pairs of source keys, not just
the diagonal at this stage"): for every execution of `f ∘ π₁` and of `g ∘ π₂` and every joint
refinement `F` of the two into an output site `o'`, whatever its principal unifiers and variants,
at any location `L₂` with `(5, []) : A × A` and `o' : B × C`, `F` has the shape of an arrow from
`(5, [])` to `o'`, is typed with finite support, has well-shaped splits and a star, and `(x, w)` is
in its relation exactly when `x = pair(c, d)` and `w = pair(e₁, e₂)` with `(c, e₁) ∈ R_f` and
`(d, e₂) ∈ R_g`, the two factors independent. `prodTwice_execution` is its case `g = f` at
`(3, [])`, and `CaseTyped.ProductPairing`'s `prodOf_execution` its case at `(1, [])`. The shape,
the typing, the star and the relation are `jointProjections_execution_perStar`'s, at R_c-shaped
arrows; the well-shaped splits are added here (`jointRefinement_universe_two`). -/
theorem jointProjections_execution (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    {L₂ : Location S} {o' : StableSite} (hp₂ : L₂.sites (rootSite 5))
    (hσ₂ : L₂.sortAt (rootSite 5) = some (.prod A A)) (ho₂ : L₂.sites o')
    (hτ₂ : L₂.sortAt o' = some (.prod B C)) {G₁ G₂ F : RawConstellation signature}
    (hG₁ : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub false) f G₁)
    (hG₂ : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub true) g G₂)
    (hJR : IsJointRefinement (rootSite 5) (rootSite 1) (rootSite 1) o' G₁ G₂ F) :
    JointShape (rootSite 5) [o'] F ∧ UniverseOne L₂ F ∧ SplitsWellShaped L₂ F ∧
      (∃ c, Occurs F c) ∧
      ∀ v, JointRel S L₂ (rootSite 5) [o'] F v ↔
        ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g d e₂ := by
  obtain ⟨hJS, hU, hFne, hrel⟩ := jointProjections_execution_perStar O K hinh hA₁ hB
    (perStarArrow_of_rcShaped hA₁ hf) hfne hA₂ hC (perStarArrow_of_rcShaped hA₂ hg) hgne hp₂ hσ₂
    ho₂ hτ₂ hG₁ hG₂ hJR
  obtain ⟨hAS₁, hU₁, hsp₁, -, -⟩ := projCut_execution O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨hAS₂, hU₂, hsp₂, -, -⟩ := projCut_execution O K hinh true hA₂ hC hg hgne hG₂
  have hσ₁ : (projLoc A B).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁ : (projLoc A B).sortAt (rootSite 1) = some B := union_single_sortAt_right (by decide)
  have hσ₁' : (projLoc A C).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁' : (projLoc A C).sortAt (rootSite 1) = some C := union_single_sortAt_right (by decide)
  exact ⟨hJS, hU, (jointRefinement_universe_two O K hinh hσ₁ hτ₁ ⟨.prod A A, .inl rfl, hσ₁⟩ hσ₁'
    hτ₁' ⟨.prod A A, .inl rfl, hσ₁'⟩ hp₂ hσ₂ ho₂ hτ₂ hU₁ hU₂ hAS₁.jointShape hAS₂.jointShape hsp₁
    hsp₂ hJR).2.2, hFne, hrel⟩

end JointProjections

/-! ### `f × f`, the case of one arrow -/

section ProdTwice

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **`f × f` exists** (support; ledger S1.syntax, L.hMGU; DT report l. 273): under `HMGU`, an
execution of `f ∘ π₁` and one of `f ∘ π₂`, whose stars are arrow stars, and a joint refinement of
the two. `exists_jointProjections` with `g = f`, at the output `(3, [])`. -/
theorem exists_prodTwice (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    ∃ F, ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F := by
  obtain ⟨G₁, G₂, F, hG₁, hG₂, hF⟩ :=
    exists_jointProjections hMGU O K hinh hA hB hf hne hA hB hf hne (rootSite 3)
  exact ⟨F, G₁, G₂, hG₁, hG₂, hF⟩

/-- **Every `f × f` is a non-empty, typed, finite single-leaf arrow from `A × A` to `B × B` with
disjoint guards, whose relation is `R_f × R_f`** (support; ledger S0.sequent, S0.universe, S0.H3c;
the review of #493, §2: "Every joint refinement of these should have the corresponding typed finite
shape, nonempty support, guard disjointness and joint relation at A×A→B×B"; "matching pairs are all
ordered pairs of source keys, not just the diagonal at this stage"): for every execution of `f ∘ π₁`
and of `f ∘ π₂` and every joint refinement of the two, whatever its principal unifiers and variants,
`f × f` has the shape of an arrow from `(5, [])` to `(3, [])`, is typed with finite support, has
well-shaped splits and a star, and `(x, w)` is in its relation exactly when `x = pair(c, d)` and
`w = pair(e₁, e₂)` with `(c, e₁), (d, e₂) ∈ R_f`, the two factors independent.
`jointProjections_execution` with `g = f`, at `prodLoc A B` and the output `(3, [])`. -/
theorem prodTwice_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {F : RawConstellation signature}
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F) :
    JointShape (rootSite 5) [rootSite 3] F ∧ UniverseOne (prodLoc A B) F ∧
      SplitsWellShaped (prodLoc A B) F ∧ (∃ c, Occurs F c) ∧
      ∀ v, JointRel S (prodLoc A B) (rootSite 5) [rootSite 3] F v ↔
        ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f d e₂ := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hJR⟩ := hF
  exact jointProjections_execution O K hinh hA hB hf hne hA hB hf hne (L₂ := prodLoc A B)
    (Or.inl rfl) union_single_sortAt_left (Or.inr rfl) (union_single_sortAt_right (by decide))
    hG₁ hG₂ hJR

end ProdTwice

/-! ## The composite `Diag_B ∘ f` -/

/-- **The location of the `×` form's composites**, `{(0, []) : A, (3, []) : B × B}` (support;
ledger S0.interface): `copyLawProduct`'s. -/
abbrev diagLoc (A B : CaseSort S.Base) : Location S :=
  (Location.single (rootSite 0) A).union (Location.single (rootSite 3) (.prod B B))

/-- **The context of a diagonal** (support; ledger S0.universe): its variable `x` of sort `τ`. -/
def diagCtx (τ : CaseSort S.Base) : SortCtx S := fun y => if y = 0 then some τ else none

section DiagOut

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **An R_c-shaped arrow is the arrow side of `Diag_B`'s cut** (support; ledger S0.exec): its
output at `(1, [])`, its input at `(0, [])`, apart from the cut and from `(3, [])`. -/
theorem downArrow_of_rcShaped (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f) :
    DownArrow (1, []) (2, []) (rootSite 3) f where
  rays j p x hx := by
    rcases arrow_rays hA hf hx with ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp
    · exact .inr (.inl ⟨rootSite 0, π, rfl, hπ, by decide, by decide, by decide⟩)
    · exact .inl ⟨t, rfl, ht⟩
    · exact .inr (.inr hp)
  output j hj := arrow_output_exists hA hf hj
  uniq j p p' t t' h h' := arrow_ray_unique hA hf h h'

/-- **The cut union of `Diag_B ∘ f`** (support; ledger S0.exec). -/
abbrev diagOutCut (b : Nat) (f : RawConstellation signature) : RawConstellation signature :=
  cutUnion (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3))

/-- **`Diag_B ∘ f` is a hub chain** (support; ledger S0.exec): `f`, the wire, `Diag_B`. -/
abbrev diagOutChain (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) : HubChain (diagOutCut b f) :=
  downChain (downArrow_of_rcShaped hA hf) hne (by decide) (by decide) (by decide) plainTerm_pairXX
    (.var 0)

/-- **A star of an arrow, typed for `Diag_B`'s cut** (support; ledger S0.universe). -/
theorem arrow_typed_diagOut (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} {Γ : SortCtx S}
    (hΓ : ∀ p x, f.rayRef k p = some x → RayTyped S (arrowLocation κ a b) Γ x) :
    (∀ p t, f.rayRef k p = some (LocalisedStellar.siteRay false (.address (1, [])) t) →
      InT S Γ B t) ∧
    ∀ p x, f.rayRef k p = some x →
      (∀ t, x ≠ LocalisedStellar.siteRay false (.address (1, [])) t) →
        RayTyped S (diagLoc A B) Γ x := by
  refine ⟨fun p t hp => inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hΓ p _ hp),
    fun p x hx hnot => ?_⟩
  rcases arrow_rays hA hf hx with ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | hp
  · exact .inl ⟨true, rootSite 0, π, rfl, .inl rfl, .inl ⟨A, union_single_sortAt_left,
      inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hΓ p _ hx)⟩⟩
  · exact absurd rfl (hnot t)
  · rcases hΓ p x hx with ⟨bb, ℓ, t, rfl, -⟩ | hpad
    · exact absurd hp LocalisedStellar.siteRay_not_plain
    · exact .inr hpad

theorem diagCtx_inT (hinh : ∀ τ, SortInhabited S τ) (τ : CaseSort S.Base) :
    InT S (diagCtx τ) τ X :=
  .var ⟨rfl, hinh τ⟩

/-- **`Diag_B ∘ f` is sorted** (support; ledger S0.universe): both boundaries of sort `B`. -/
abbrev diagOutSorted (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    (diagOutChain hA hf hne).C.Sorted (diagLoc A B) (cutSites (.negAtom b) (1, []) (2, [])) :=
  downSorted (downArrow_of_rcShaped hA hf) hne (by decide) (by decide) (by decide) plainTerm_pairXX
    (.var 0) B (hinh B)
    (fun k hk => by
      obtain ⟨Γ, hΓ⟩ := arrow_typed hf hk
      exact ⟨Γ, arrow_typed_diagOut hA hB hf hΓ⟩)
    ⟨diagCtx B, diagCtx_inT hinh B, .inl ⟨false, rootSite 3, _, rfl, .inr rfl,
      .inl ⟨.prod B B, union_single_sortAt_right (by decide),
        .pair (diagCtx_inT hinh B) (diagCtx_inT hinh B)⟩⟩⟩

/-- **The output star of a class of `Diag_B ∘ f` has the shape of an arrow from `(0, [])` to
`(3, [])`** (support; ledger S0.sequent): its free rays are its star of `f`'s input and pads and
`Diag_B`'s `−(3)(pair(x, x))`. -/
theorem diagOut_starShape (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {δ : LinkDiagram (diagOutCut b f) DualD} (hsat : δ.Saturated)
    (l : (diagOutChain hA hf hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 0) [rootSite 3]
      (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))) := by
  obtain ⟨k, hk, hfk⟩ := downCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  refine l.starShape (diagOutSorted hinh hA hB hf hne) O K hinh hsat u
    (fun p c ℓ t h => ?_) (fun p c ℓ t h => ?_) (.inl ?_) (fun o ho => ?_)
    (fun p p' c ℓ t t' h h' => ?_) (fun p p' c ℓ t t' h h' => ?_)
    (fun p p' c ℓ t t' h h' => ?_)
  · rw [hk] at h
    obtain ⟨hx, hnot⟩ := downChain_free₀.mp h
    rcases arrow_rays hA hf hx with ⟨π, he, -⟩ | ⟨t', he, -⟩ | hp
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · exact absurd he (hnot t')
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  · obtain ⟨-, he⟩ := downChain_freeHub.mp h
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr ⟨rfl, List.mem_singleton.mpr rfl⟩
  · obtain ⟨q, π, hq⟩ := arrow_input_exists hA hf hfk
    refine ⟨q, π, ?_⟩
    rw [hk]
    exact downChain_free₀.mpr ⟨hq, fun t he => absurd (LocalisedStellar.siteRay_inj he).1
      (by decide)⟩
  · rw [List.mem_singleton.mp ho]
    exact .inr ⟨1, _, downChain_freeHub.mpr ⟨rfl, rfl⟩⟩
  · rw [hk] at h h'
    exact arrow_ray_unique hA hf (downChain_free₀.mp h).1 (downChain_free₀.mp h').1
  · rw [(downChain_freeHub.mp h).1, (downChain_freeHub.mp h').1]
  · rw [hk] at h
    obtain ⟨-, he'⟩ := downChain_freeHub.mp h'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    obtain ⟨hx, hnot⟩ := downChain_free₀.mp h
    rcases arrow_rays hA hf hx with ⟨π, he, -⟩ | ⟨t'', he, -⟩ | hp
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · exact absurd (LocalisedStellar.siteRay_inj he).2.1 (by decide)
    · exact absurd hp LocalisedStellar.siteRay_not_plain

/-- **The joint tuples of a class of `Diag_B ∘ f`, from its star of `f`** (support; ledger
S0.sequent; DT report l. 58: "Diag_B∘f … with outputs pair(t_k, t_k)"): `(x, w)` exactly when
`w = pair(y, y)` for a tuple `(x, y)` of the star, under every principal solution. -/
theorem diagOut_starJointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {δ : LinkDiagram (diagOutCut b f) DualD} (hsat : δ.Saturated)
    (l : (diagOutChain hA hf hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {k : Nat} (hk : δ.map.vertex l.v₀ = 4 * k) {s : RawStar signature} (hs : f k = some s)
    (v : Nat → Term signature) :
    StarJointRel S (diagLoc A B) (rootSite 0) [rootSite 3]
        (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))) v ↔
      ∃ y, v 1 = pairTerm y y ∧
        StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s (pairValues (v 0) y) := by
  have hfk : (f k).isSome = true := by rw [hs]; rfl
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hfk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hfk
  have hio : ∀ o ∈ [rootSite 3], (diagLoc A B).sortAt o = some (.prod B B) := fun o ho => by
    rw [List.mem_singleton.mp ho]
    exact union_single_sortAt_right (by decide)
  constructor
  · intro h
    obtain ⟨Γf, hΓf⟩ := arrow_typed hf hfk
    have hctx := arrow_typed_diagOut hA hB hf hΓf
    have hΓ₀ : (diagOutChain hA hf hne).C.SortedCtx (diagOutSorted hinh hA hB hf hne)
        (δ.map.vertex l.v₀) Γf := by
      rw [hk]
      exact downSorted_sortedCtx_arrow hctx.1 hctx.2
    have hΓ₂ : (diagOutChain hA hf hne).C.SortedCtx (diagOutSorted hinh hA hB hf hne)
        (diagOutChain hA hf hne).hub (diagCtx B) :=
      downSorted_sortedCtx_hub (diagCtx_inT hinh B) (.inl ⟨false, rootSite 3, _, rfl, .inr rfl,
        .inl ⟨.prod B B, union_single_sortAt_right (by decide),
          .pair (diagCtx_inT hinh B) (diagCtx_inT hinh B)⟩⟩)
    obtain ⟨α, β, hα, -, hport, hin₀, -, -, houtH⟩ :=
      l.solutions_of_starJointRel (diagOutSorted hinh hA hB hf hne) O K hinh hsat u
        union_single_sortAt_left hio hΓ₀ hΓ₂ h
    have e₀ : Term.subst α t₀ = β 0 :=
      hport q₀ t₀ 0 X (by rw [hk]; exact downChain_rPort_arrow.mpr hq₀)
        (downChain_lPort_hub.mpr ⟨rfl, rfl⟩)
    have e₁ : pairTerm (β 0) (β 0) = v 1 := by
      have := houtH 0 (by decide) 1 _ (downChain_freeHub.mpr ⟨rfl, rfl⟩)
      rwa [subst_pairTerm] at this
    have e₂ : Term.subst α π₀ = v 0 :=
      hin₀ p₀ π₀ (by
        rw [hk]
        exact downChain_free₀.mpr ⟨hp₀, fun t he => absurd (LocalisedStellar.siteRay_inj he).1
          (by decide)⟩)
    refine ⟨β 0, e₁.symm, Γf, fun i => hΓf i.val _ (by rw [rayRef_eq_rayAt hs, starRayAt_val]), α,
      hα, fun i π hi => ?_, fun n hn i t hi => ?_⟩
    · have h' : f.rayRef k i.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hi]
      obtain rfl := arrow_ray_unique hA hf h' hp₀
      rw [(LocalisedStellar.siteRay_inj (Option.some.inj (h'.symm.trans hp₀))).2.2, e₂]
      rfl
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      have h' : f.rayRef k i.val = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hi]
        rfl
      obtain rfl := arrow_ray_unique hA hf h' hq₀
      rw [(LocalisedStellar.siteRay_inj (Option.some.inj (h'.symm.trans hq₀))).2.2, e₀]
      rfl
  · rintro ⟨y, hv1, Γ, hΓ, σ, hσ, hin, hout⟩
    obtain ⟨i₀, hi₀, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p₀).symm.trans hp₀)
    obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q₀).symm.trans hq₀)
    have hv0 : Term.subst σ π₀ = v 0 := hin i₀ π₀ hi₀
    have hy : Term.subst σ t₀ = y := hout 0 (by decide) i₁ t₀ hi₁
    have hv0A : IsValue S A (v 0) := hv0 ▸ isValue_subst_of_closedSorted hσ
      (inT_of_rayTyped (arrowLocation_sortAt_input.trans hA) (hi₀ ▸ hΓ i₀))
    have hyB : IsValue S B y := hy ▸ isValue_subst_of_closedSorted hσ
      (inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hi₁ ▸ hΓ i₁))
    refine l.starJointRel_of_solutions (diagOutSorted hinh hA hB hf hne) O K hinh hsat u
      (τi := A) (τo := .prod B B) union_single_sortAt_left hio hv0A ?_
      (α := σ) (β := fun _ => y)
      (fun p t q t' hR hL => ?_) (fun p π h => ?_) (fun p π h => ?_) (fun n hn p t h => ?_)
      (fun n hn p t h => ?_)
    · intro n hn
      have : n = 0 := by simp at hn; exact hn
      subst this
      rw [hv1]
      exact .pair hyB hyB
    · rw [hk] at hR
      have hR' := downChain_rPort_arrow.mp hR
      obtain ⟨-, rfl⟩ := downChain_lPort_hub.mp hL
      have ht : t = t₀ := by
        obtain rfl := arrow_ray_unique hA hf hR' hq₀
        exact (LocalisedStellar.siteRay_inj (Option.some.inj (hR'.symm.trans hq₀))).2.2
      rw [ht, hy]
      rfl
    · rw [hk] at h
      obtain ⟨hx, -⟩ := downChain_free₀.mp h
      obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
      exact hin i π hi
    · obtain ⟨-, he⟩ := downChain_freeHub.mp h
      exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    · have : n = 0 := by simp at hn; exact hn
      subst this
      rw [hk] at h
      obtain ⟨hx, -⟩ := downChain_free₀.mp h
      rcases arrow_rays hA hf hx with ⟨π', he, -⟩ | ⟨t', he, -⟩ | hp
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · exact absurd (LocalisedStellar.siteRay_inj he).2.1 (by simp [rootSite])
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    · have : n = 0 := by simp at hn; exact hn
      subst this
      obtain ⟨-, he⟩ := downChain_freeHub.mp h
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      rw [subst_pairTerm, hv1]
      rfl

/-- **Every star of `f` keys a solvable class of `Diag_B ∘ f`** (support; ledger S0.exec): the
diagonal's input is a variable, which takes `f`'s output. -/
theorem diagOut_chainSolves (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {k : Nat} (hk : (f k).isSome = true) :
    ∃ θ, (diagOutChain hA hf hne).C.ChainSolves θ ((diagOutChain hA hf hne).key (4 * k)) := by
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hk
  refine (diagOutChain hA hf hne).exists_chainSolves_key (downCut_isSome_arrow hk)
    (downSlot_arrow (by omega)) (α := Term.var) (β := fun _ => t₀) fun p t q u hR hL => ?_
  have hR' := downChain_rPort_arrow.mp hR
  obtain ⟨-, rfl⟩ := downChain_lPort_hub.mp hL
  obtain rfl := arrow_ray_unique hA hf hR' hq₀
  rw [(LocalisedStellar.siteRay_inj (Option.some.inj (hR'.symm.trans hq₀))).2.2, Term.subst_var]
  rfl

/-- **`Diag_B ∘ f` has an execution** (support; ledger S0.exec), under `HMGU`. -/
theorem diagOut_exists_execution (hMGU : HMGU) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    ∃ E, WiredCutExecution (.negAtom b) (1, []) (2, []) f
      (diagStar (rootSite 2) (rootSite 3)) E := by
  obtain ⟨N, hN⟩ := hf.support
  exact (diagOutChain hA hf hne).exists_execution hMGU _ (downCut_supportBelow hN)

/-- **Every execution of `Diag_B ∘ f`, star by star: the per-source-key normal form** (support;
ledger S0.exec, S0.sequent): for every representative and principal solution that `IsExecution`
admits, its stars correspond one to one, by an injective key onto the stars of `f`, to the stars of
`f`; each has the shape of an arrow from `(0, [])` to `(3, [])`, and its tuples are its star of
`f`'s, the output copied into the pair. The key is taken by `Classical.choose`. -/
theorem diagOut_execution_keys (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E) :
    ∃ key : E.Occurrence → Nat, (∀ o o', key o = key o' → o = o') ∧
      (∀ k, Occurs f k → ∃ o, key o = k) ∧
      ∀ o, ∃ s, f (key o) = some s ∧ StarShape (rootSite 0) [rootSite 3] (E.starAt o) ∧
        ∀ v, StarJointRel S (diagLoc A B) (rootSite 0) [rootSite 3] (E.starAt o) v ↔
          ∃ y, v 1 = pairTerm y y ∧
            StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
              (pairValues (v 0) y) := by
  let P : Nat → RawStar signature → Prop := fun k s => ∃ k' s₀, k = 4 * k' ∧ f k' = some s₀ ∧
    StarShape (rootSite 0) [rootSite 3] s ∧
    ∀ v, StarJointRel S (diagLoc A B) (rootSite 0) [rootSite 3] s v ↔
      ∃ y, v 1 = pairTerm y y ∧
        StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s₀ (pairValues (v 0) y)
  obtain ⟨key, hinj, hP, hon⟩ := (diagOutChain hA hf hne).execution_keys hE P
    (fun δ l u hδ => by
      obtain ⟨k', hk, hfk⟩ := downCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp hfk
      exact ⟨k', s₀, hk, hs₀, diagOut_starShape O K hinh hA hB hf hne hδ.2 l u,
        diagOut_starJointRel_iff O K hinh hA hB hf hne hδ.2 l u hk hs₀⟩)
    (fun k s s' hv ⟨k', s₀, hk, hs₀, hsh, hrel⟩ =>
      ⟨k', s₀, hk, hs₀, hsh.variant hv.symm, fun v =>
        ⟨fun h => (hrel v).mp (StarJointRel.variant S hv h),
          fun h => StarJointRel.variant S hv.symm ((hrel v).mpr h)⟩⟩)
  have hfour : ∀ o, ∃ k' s₀, key o = 4 * k' ∧ f k' = some s₀ ∧
      StarShape (rootSite 0) [rootSite 3] (E.starAt o) ∧
      ∀ v, StarJointRel S (diagLoc A B) (rootSite 0) [rootSite 3] (E.starAt o) v ↔
        ∃ y, v 1 = pairTerm y y ∧
          StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s₀
            (pairValues (v 0) y) :=
    fun o => (hP o).2.2
  refine ⟨fun o => key o / 4, fun o o' h => hinj o o' ?_, fun k hk => ?_, fun o => ?_⟩
  · obtain ⟨k₁, -, h₁, -⟩ := hfour o
    obtain ⟨k₂, -, h₂, -⟩ := hfour o'
    simp only at h
    omega
  · obtain ⟨o, ho⟩ := hon (4 * k) (downCut_isSome_arrow hk) (downSlot_arrow (by omega))
      (diagOut_chainSolves hA hf hne hk)
    exact ⟨o, by simp only [ho]; omega⟩
  · obtain ⟨k', s₀, hk, hs₀, hsh, hrel⟩ := hfour o
    refine ⟨s₀, ?_, hsh, hrel⟩
    simp only [hk, show 4 * k' / 4 = k' by omega]
    exact hs₀

/-- **Every execution of `Diag_B ∘ f` is a non-empty, typed, finite arrow from `A` to `B × B` with
disjoint guards, whose relation is `Δ(R_f)`** (support; ledger S0.exec, S0.sequent, S0.universe,
S0.H3c; DT report l. 58 and l. 282, in `×` form): for every execution, the joint shape with the
input `(0, [])` and the output `(3, [])`, typed at `{(0, []) : A, (3, []) : B × B}` with finite
support, well-shaped splits, a star, and `(x, w)` in its relation exactly when `w = pair(y, y)`
with `(x, y) ∈ R_f`. -/
theorem diagOut_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E) :
    JointShape (rootSite 0) [rootSite 3] E ∧ MemberUniverse (diagLoc A B) E ∧
      SplitsWellShaped (diagLoc A B) E ∧ (∃ k, Occurs E k) ∧
      ∀ v, JointRel S (diagLoc A B) (rootSite 0) [rootSite 3] E v ↔
        ∃ y, v 1 = pairTerm y y ∧
          ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f (v 0) y := by
  obtain ⟨key, hinj, hon, hper⟩ := diagOut_execution_keys O K hinh hA hB hf hne hE
  obtain ⟨N, hN⟩ := hf.support
  have hsh : ∀ k s, E k = some s → StarShape (rootSite 0) [rootSite 3] s := fun k s hs => by
    obtain ⟨-, -, hsh, -⟩ := hper ⟨k, by rw [hs]; rfl⟩
    rwa [starAt_eq_of_eq_some hs] at hsh
  have hU : MemberUniverse (diagLoc A B) E :=
    (diagOutChain hA hf hne).C.memberUniverse_of_execution (diagOutSorted hinh hA hB hf hne) O K
      hinh (downCut_supportBelow hN) HubChain.keyedBy hE
  have hfA := arrowShape_of_rcShaped hA hB hf
  have hrel : ∀ v, JointRel S (diagLoc A B) (rootSite 0) [rootSite 3] E v ↔
      ∃ y, v 1 = pairTerm y y ∧
        ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f (v 0) y := by
    intro v
    constructor
    · rintro ⟨k, s, hs, hsv⟩
      obtain ⟨s₀, hs₀, -, hrel⟩ := hper ⟨k, by rw [hs]; rfl⟩
      rw [starAt_eq_of_eq_some hs] at hrel
      obtain ⟨y, hv1, hy⟩ := (hrel v).mp hsv
      exact ⟨y, hv1, (jointRel_singleton_iff hfA (pairValues (v 0) y)).mp ⟨_, s₀, hs₀, hy⟩⟩
    · rintro ⟨y, hv1, hy⟩
      obtain ⟨k, s₀, hs₀, hk⟩ := (jointRel_singleton_iff hfA (pairValues (v 0) y)).mpr hy
      obtain ⟨o, ho⟩ := hon k (by show (f k).isSome = true; rw [hs₀]; rfl)
      obtain ⟨s₁, hs₁, -, hrel⟩ := hper o
      rw [ho, hs₀] at hs₁
      cases hs₁
      exact ⟨o.val, E.starAt o, (Option.some_get o.property).symm, (hrel v).mpr ⟨y, hv1, hk⟩⟩
  refine ⟨JointShape.of_starShape hsh, hU, splitsWellShaped_of_inputs O union_single_sortAt_left
    hsh hU.1 (fun k k' s s' w w' hs hs' hw hw' h0 => ?_), ?_, hrel⟩
  · obtain ⟨s₀, hs₀, -, hrel⟩ := hper ⟨k, by rw [hs]; rfl⟩
    obtain ⟨s₀', hs₀', -, hrel'⟩ := hper ⟨k', by rw [hs']; rfl⟩
    rw [starAt_eq_of_eq_some hs] at hrel
    rw [starAt_eq_of_eq_some hs'] at hrel'
    obtain ⟨y, -, hy⟩ := (hrel w).mp hw
    obtain ⟨y', -, hy'⟩ := (hrel' w').mp hw'
    have hkk := eq_of_starJointRel_input hA hf hs₀ hs₀' hy hy' h0
    exact congrArg Subtype.val (hinj ⟨k, _⟩ ⟨k', _⟩ hkk)
  · obtain ⟨k₀, hk₀⟩ := hne
    obtain ⟨o, -⟩ := hon k₀ hk₀
    exact ⟨o.val, o.property⟩

end DiagOut

/-! ## The diagonal-in cut `F ∘ Diag_A`, for a joint shape `F : A × A → τ` at any output site

`(f × f) ∘ Diag_A`, at `f × f`'s output `(3, [])` of sort `B × B`, and the pairing's cut
(`CaseTyped.ProductPairing`), at `f × g`'s output `(1, [])` of sort `B × C` and the arrows'
location, are one hub chain: `Diag_A`, the wire, and a typed `F` of the shape of an arrow from
`(5, [])` to an output site `o`. It is read here once, for any `o` apart from the cut and from
`Diag_A`'s input, any location `LF` of `F` and any location `L` of the composite
(`DiagInTyping`). The two cases are its instances, their statements unchanged (the review of #519,
item 7: "Consolidate the generalized two-output-sort joint-refinement and diagonal-in cut APIs in
ProductExecutions, derive old one-location/self specializations without statement changes"). -/

/-- **The cut union of `(f × f) ∘ Diag_A`** (support; ledger S0.exec): `Diag_A`, the wire
`[+(4)(z), −(5)(z)]`, and `f × f`. -/
abbrev diagInCut (a : Nat) (F : RawConstellation signature) : RawConstellation signature :=
  cutUnion (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F

/-- **The typing of a diagonal-in cut** (support; ledger S0.interface): `F` is typed at `LF`, its
input `(5, [])` of sort `A × A` and its output `o` of sort `τ`; the cut of `Diag_A` against it is
typed at `L`, its input `(0, [])` of sort `A` and its output `o` of sort `τ`; and `o` is apart
from the cut's sites `(4, [])` and `(5, [])` and from `Diag_A`'s input `(0, [])`.
`(f × f) ∘ Diag_A` has it at `prodLoc A B` and `diagLoc A B`, with `o = (3, [])`
(`diagInTyping_prod`); the pairing's cut at `f × g`'s location and the arrows' location, with
`o = (1, [])` (`CaseTyped.ProductPairing`'s `diagInTyping_arrow`). -/
structure DiagInTyping (LF L : Location S) (o : StableSite) (A τ : CaseSort S.Base) : Prop where
  /-- The output is apart from the cut and from `Diag_A`'s input. -/
  apart : o ≠ .address (4, []) ∧ o ≠ .address (5, []) ∧ o ≠ rootSite 0
  /-- `F`'s input is a site of its location. -/
  srcSites : LF.sites (rootSite 5)
  /-- `F`'s input has the sort `A × A`. -/
  srcIn : LF.sortAt (rootSite 5) = some (.prod A A)
  /-- `F`'s output has the sort `τ`. -/
  srcOut : LF.sortAt o = some τ
  /-- The composite's input is a site of its location. -/
  inSites : L.sites (rootSite 0)
  /-- The composite's input has the sort `A`. -/
  inSort : L.sortAt (rootSite 0) = some A
  /-- The composite's output is a site of its location. -/
  outSites : L.sites o
  /-- The composite's output has the sort `τ`. -/
  outSort : L.sortAt o = some τ

section DiagInAt

variable {a : Nat} {A τ : CaseSort S.Base} {LF L : Location S} {o : StableSite}
  {F : RawConstellation signature}

/-- **`F ∘ Diag_A` is a hub chain** (support; ledger S0.exec), for any typed `F` of the shape of
an arrow from `(5, [])` to an output site `o` apart from the cut and from `(0, [])`: `F`, the wire,
`Diag_A`. `diagInChain` is its case `o = (3, [])`. -/
abbrev diagInAtChain (ho : o ≠ .address (4, []) ∧ o ≠ .address (5, []) ∧ o ≠ rootSite 0)
    (hJ : JointShape (rootSite 5) [o] F) (hT : Typed S LF F) (hne : ∃ c, Occurs F c) :
    HubChain (diagInCut a F) :=
  upChain (upArrow_of_jointShape hJ hT ho) hne (by decide) (by decide) (by decide) (.var 0)
    plainTerm_pairXX

/-- **A star of `F`, typed for the diagonal-in cut** (support; ledger S0.universe; the review of
#493, §1: "the proof must type the actual wire payload at A×A"): its input in `T_{A×A}`, its other
rays typed at the composite's location `L`, where its output keeps its sort. -/
theorem jointShape_typed_diagInAt (hFi : LF.sortAt (rootSite 5) = some (.prod A A))
    (hFo : LF.sortAt o = some τ) (hLs : L.sites o) (hLo : L.sortAt o = some τ)
    (hJ : JointShape (rootSite 5) [o] F) {c : Nat} {Γ : SortCtx S}
    (hΓ : ∀ p x, F.rayRef c p = some x → RayTyped S LF Γ x) :
    (∀ p π, F.rayRef c p = some (LocalisedStellar.siteRay true (.address (5, [])) π) →
      InT S Γ (.prod A A) π) ∧
    ∀ p x, F.rayRef c p = some x →
      (∀ π, x ≠ LocalisedStellar.siteRay true (.address (5, [])) π) →
        RayTyped S L Γ x := by
  refine ⟨fun p π hp => inT_of_rayTyped hFi (hΓ p _ hp), fun p x hx hnot => ?_⟩
  rcases hΓ p x hx with ⟨bb, ℓ, t, rfl, -, hpay⟩ | hpad
  · rcases hJ.sign hx with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · exact absurd rfl (hnot t)
    · rw [List.mem_singleton.mp hℓ] at hpay ⊢
      rcases hpay with ⟨τ', hτ', ht⟩ | ⟨hτ', -⟩
      · rw [hFo] at hτ'
        cases hτ'
        exact .inl ⟨false, o, t, rfl, hLs, .inl ⟨_, hLo, ht⟩⟩
      · rw [hFo] at hτ'
        cases hτ'
  · exact .inr hpad

/-- **`F ∘ Diag_A` is sorted** (support; ledger S0.universe): both boundaries of sort `A × A`, the
wire's payload typed at `A × A` from the copy, not at the atom `a`'s sort. `diagInSorted` is its
case at `prodLoc A B` and `diagLoc A B`. -/
abbrev diagInAtSorted (hinh : ∀ τ, SortInhabited S τ) (W : DiagInTyping LF L o A τ)
    (hJ : JointShape (rootSite 5) [o] F) (hT : Typed S LF F) (hne : ∃ c, Occurs F c) :
    (diagInAtChain (a := a) W.apart hJ hT hne).C.Sorted L
      (cutSites (.negAtom a) (4, []) (5, [])) :=
  upSorted (upArrow_of_jointShape hJ hT W.apart) hne (by decide) (by decide) (by decide) (.var 0)
    plainTerm_pairXX (.prod A A) (hinh _)
    (fun c hc => by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨Γ, hΓ⟩ := hT c s hs
      exact ⟨Γ, jointShape_typed_diagInAt W.srcIn W.srcOut W.outSites W.outSort hJ fun p x hx => by
        obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
        exact hi ▸ hΓ i⟩)
    ⟨diagCtx A, .pair (diagCtx_inT hinh A) (diagCtx_inT hinh A),
      .inl ⟨true, rootSite 0, X, rfl, W.inSites, .inl ⟨A, W.inSort, diagCtx_inT hinh A⟩⟩⟩

/-- **The output star of a class of `F ∘ Diag_A` has the shape of an arrow from `(0, [])` to `o`**
(support; ledger S0.sequent): its free rays are `Diag_A`'s `+(0)(x)` and its star of `F`'s output.
-/
theorem diagInAt_starShape (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (W : DiagInTyping LF L o A τ) (hJ : JointShape (rootSite 5) [o] F) (hT : Typed S LF F)
    (hne : ∃ c, Occurs F c) {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (diagInAtChain W.apart hJ hT hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 0) [o] (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) := by
  obtain ⟨c, hc, hFc⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  refine l.starShape (diagInAtSorted hinh W hJ hT hne) O K hinh hsat u
    (fun p c' ℓ t h => ?_) (fun p c' ℓ t h => ?_) (.inr ⟨0, _, upChain_freeHub.mpr ⟨rfl, rfl⟩⟩)
    (fun o' ho' => ?_) (fun p p' c' ℓ t t' h h' => ?_) (fun p p' c' ℓ t t' h h' => ?_)
    (fun p p' c' ℓ t t' h h' => ?_)
  · rw [hc] at h
    obtain ⟨hx, hnot⟩ := upChain_free₀.mp h
    rcases hJ.sign hx with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · exact absurd rfl (hnot t)
    · exact .inr ⟨rfl, hℓ⟩
  · obtain ⟨-, he⟩ := upChain_freeHub.mp h
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨q, t, hq⟩ := hJ.output c hFc o' ho'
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

/-- **The joint tuples of a class of `F ∘ Diag_A`, from its star of `F`** (support; ledger
S0.sequent; DT report l. 58, "(f×f)∘Diag_A … with outputs pair(t_k, t̃_k)"; the review of #493,
§2: "Only the subsequent diagonal cut restricts to equal keys"): `(x, w)` exactly when `x` is a
value of `A` and `(pair(x, x), w)` a tuple of the star, under every principal solution. -/
theorem diagInAt_starJointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (W : DiagInTyping LF L o A τ)
    (hJ : JointShape (rootSite 5) [o] F) (hT : Typed S LF F) (hne : ∃ c, Occurs F c)
    {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (diagInAtChain W.apart hJ hT hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {c : Nat}
    (hc : δ.map.vertex l.v₀ = 2 * c + 1) {s : RawStar signature} (hs : F c = some s)
    (v : Nat → Term signature) :
    StarJointRel S L (rootSite 0) [o]
        (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) v ↔
      IsValue S A (v 0) ∧ StarJointRel S LF (rootSite 5) [o] s
        (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  have hio : ∀ o' ∈ [o], L.sortAt o' = some τ := fun o' ho' => by
    rw [List.mem_singleton.mp ho']
    exact W.outSort
  obtain ⟨ΓF, hΓF⟩ := hT c s hs
  have hΓF' : ∀ p x, F.rayRef c p = some x → RayTyped S LF ΓF x := fun p x hx => by
    obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
    exact hi ▸ hΓF i
  have hctx := jointShape_typed_diagInAt (L := L) W.srcIn W.srcOut W.outSites W.outSort hJ hΓF'
  constructor
  · intro h
    have hΓ₀ : (diagInAtChain (a := a) W.apart hJ hT hne).C.SortedCtx
        (diagInAtSorted hinh W hJ hT hne) (δ.map.vertex l.v₀) ΓF := by
      rw [hc]
      exact upSorted_sortedCtx_arrow hctx.1 hctx.2
    have hΓ₂ : (diagInAtChain (a := a) W.apart hJ hT hne).C.SortedCtx
        (diagInAtSorted hinh W hJ hT hne) (diagInAtChain (a := a) W.apart hJ hT hne).hub
        (diagCtx A) :=
      upSorted_sortedCtx_hub (.pair (diagCtx_inT hinh A) (diagCtx_inT hinh A))
        (.inl ⟨true, rootSite 0, X, rfl, W.inSites, .inl ⟨A, W.inSort, diagCtx_inT hinh A⟩⟩)
    obtain ⟨α, β, hα, hβ, hport, -, hinH, hout₀, -⟩ :=
      l.solutions_of_starJointRel (diagInAtSorted hinh W hJ hT hne) O K hinh hsat u W.inSort hio
        hΓ₀ hΓ₂ h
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
      have h' : F.rayRef c i.val = some (LocalisedStellar.siteRay false o t) := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hi]
        rfl
      exact hout₀ 0 Nat.zero_lt_one i.val t (by
        rw [hc]
        exact upChain_free₀.mpr ⟨h', fun π he => absurd (LocalisedStellar.siteRay_inj he).1
          (by decide)⟩)
  · rintro ⟨hv0A, Γ, hΓ, σ, hσ, hin, hout⟩
    obtain ⟨q₀, t₀, hq₀⟩ := hJ.output c (by show (F c).isSome = true; rw [hs]; rfl) o
      (List.mem_singleton.mpr rfl)
    obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q₀).symm.trans hq₀)
    have hv1 : Term.subst σ t₀ = v 1 := hout 0 Nat.zero_lt_one i₁ t₀ hi₁
    have hv1B : IsValue S τ (v 1) := hv1 ▸ isValue_subst_of_closedSorted hσ
      (inT_of_rayTyped W.srcOut (hi₁ ▸ hΓ i₁))
    refine l.starJointRel_of_solutions (diagInAtSorted hinh W hJ hT hne) O K hinh hsat u
      (τi := A) (τo := τ) W.inSort hio hv0A ?_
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
      exact hout 0 Nat.zero_lt_one i t hi
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **`F ∘ Diag_A` has an execution** (support; ledger S0.exec, L.hMGU), under `HMGU`, for a
finite `F`: the classes of the stars of `F` whose guard meets the diagonal, by
`HubChain.exists_execution`. -/
theorem diagInAt_exists_execution (hMGU : HMGU)
    (ho : o ≠ .address (4, []) ∧ o ≠ .address (5, []) ∧ o ≠ rootSite 0)
    (hJ : JointShape (rootSite 5) [o] F) (hU : UniverseOne LF F) (hne : ∃ c, Occurs F c) :
    ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, [])
      (diagStar (rootSite 0) (rootSite 4)) F E := by
  obtain ⟨N, hN⟩ := hU.2
  exact (diagInAtChain (a := a) ho hJ hU.1 hne).exists_execution hMGU _ (upCut_supportBelow hN)

/-- **Every execution of `F ∘ Diag_A`, star by star: the per-key normal form** (support; ledger
S0.exec, S0.sequent): for every representative and principal solution that `IsExecution` admits,
its stars correspond one to one, by an injective key, to the stars of `F` whose input meets the
diagonal; each has the shape of an arrow from `(0, [])` to `o`, and its tuples are `(x, w)` with
`(pair(x, x), w)` a tuple of its star of `F`. The key is taken by `Classical.choose`. -/
theorem diagInAt_execution_keys (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (W : DiagInTyping LF L o A τ)
    (hJ : JointShape (rootSite 5) [o] F) (hT : Typed S LF F) (hne : ∃ c, Occurs F c)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    ∃ key : E.Occurrence → Nat, (∀ r r', key r = key r' → r = r') ∧
      (∀ c s x w, F c = some s → StarJointRel S LF (rootSite 5) [o] s
        (pairValues (pairTerm x x) w) → ∃ r, key r = c) ∧
      ∀ r, ∃ s, F (key r) = some s ∧ StarShape (rootSite 0) [o] (E.starAt r) ∧
        ∀ v, StarJointRel S L (rootSite 0) [o] (E.starAt r) v ↔
          IsValue S A (v 0) ∧ StarJointRel S LF (rootSite 5) [o] s
            (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  let H := diagInAtChain (a := a) W.apart hJ hT hne
  let P : Nat → RawStar signature → Prop := fun k s => ∃ c s₀, k = 2 * c + 1 ∧ F c = some s₀ ∧
    StarShape (rootSite 0) [o] s ∧
    ∀ v, StarJointRel S L (rootSite 0) [o] s v ↔
      IsValue S A (v 0) ∧ StarJointRel S LF (rootSite 5) [o] s₀
        (pairValues (pairTerm (v 0) (v 0)) (v 1))
  obtain ⟨key, hinj, hP, hon⟩ := H.execution_keys hE P
    (fun δ l u hδ => by
      obtain ⟨c, hc, hFc⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp hFc
      exact ⟨c, s₀, hc, hs₀, diagInAt_starShape O K hinh W hJ hT hne hδ.2 l u,
        diagInAt_starJointRel_iff O K hinh W hJ hT hne hδ.2 l u hc hs₀⟩)
    (fun k s s' hv ⟨c, s₀, hc, hs₀, hsh, hrel⟩ =>
      ⟨c, s₀, hc, hs₀, hsh.variant hv.symm, fun v =>
        ⟨fun h => (hrel v).mp (StarJointRel.variant S hv h),
          fun h => StarJointRel.variant S hv.symm ((hrel v).mpr h)⟩⟩)
  have hodd : ∀ r, ∃ c s₀, key r = 2 * c + 1 ∧ F c = some s₀ ∧
      StarShape (rootSite 0) [o] (E.starAt r) ∧
      ∀ v, StarJointRel S L (rootSite 0) [o] (E.starAt r) v ↔
        IsValue S A (v 0) ∧ StarJointRel S LF (rootSite 5) [o] s₀
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
    fun r => (hP r).2.2
  refine ⟨fun r => key r / 2, fun r r' h => hinj r r' ?_, fun c s x w hs hsx => ?_, fun r => ?_⟩
  · obtain ⟨c₁, -, h₁, -⟩ := hodd r
    obtain ⟨c₂, -, h₂, -⟩ := hodd r'
    simp only at h
    omega
  · have hFc : (F c).isSome = true := by rw [hs]; rfl
    obtain ⟨-, -, σ, -, hin, -⟩ := hsx
    obtain ⟨p₀, π₀, hp₀⟩ := hJ.input c hFc
    obtain ⟨i₀, hi₀, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p₀).symm.trans hp₀)
    have hπ : Term.subst σ π₀ = pairTerm x x := hin i₀ π₀ hi₀
    obtain ⟨r, hr⟩ := hon (2 * c + 1) (upCut_isSome_arrow hFc) (upSlot_arrow (by omega))
      (H.exists_chainSolves_key (upCut_isSome_arrow hFc) (upSlot_arrow (by omega)) (α := σ)
        (β := fun _ => x) fun p t q t' hR hL => by
          have hR' := upChain_rPort_arrow.mp hR
          obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
          obtain rfl := hJ.uniq hR' hp₀
          rw [(LocalisedStellar.siteRay_inj (Option.some.inj (hR'.symm.trans hp₀))).2.2, hπ,
            subst_pairTerm]
          rfl)
    exact ⟨r, by simp only [hr]; omega⟩
  · obtain ⟨c, s₀, hc, hs₀, hsh, hrel⟩ := hodd r
    refine ⟨s₀, ?_, hsh, hrel⟩
    simp only [hc, show (2 * c + 1) / 2 = c by omega]
    exact hs₀

/-- **Every execution of `F ∘ Diag_A` is a typed, finite arrow from `A` to `τ`, whose relation is
`F`'s on the diagonal, with no split condition on `F`** (support; ledger S0.exec, S0.sequent,
S0.universe; DT report l. 58 and l. 282, in `×` form; the review of #527, item 6: "separate typed
shape/support/relational adequacy from SplitsWellShaped closure"): for `F` of the shape of an
arrow from `(5, [])` to `o`, typed and finite, with a star, every execution has the joint shape
with the input `(0, [])` and the output `o`, is typed at `L` with finite support, and `(x, w)` is
in its relation exactly when `x` is a value of `A` and `(pair(x, x), w)` is in `F`'s. It may have
no star. No splits are asked of `F`, and none concluded: two stars of `F` whose guards meet the
diagonal at one value give two stars with unifiable guards (`diagInAt_execution` adds the
well-shaped splits of an `F` that has them). -/
theorem diagInAt_execution_perStar (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (W : DiagInTyping LF L o A τ)
    (hJ : JointShape (rootSite 5) [o] F) (hU : UniverseOne LF F) (hne : ∃ c, Occurs F c)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    JointShape (rootSite 0) [o] E ∧ MemberUniverse L E ∧
      ∀ v, JointRel S L (rootSite 0) [o] E v ↔
        IsValue S A (v 0) ∧ JointRel S LF (rootSite 5) [o] F
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  obtain ⟨key, hinj, hon, hper⟩ := diagInAt_execution_keys O K hinh W hJ hU.1 hne hE
  obtain ⟨N, hN⟩ := hU.2
  have hsh : ∀ k s, E k = some s → StarShape (rootSite 0) [o] s := fun k s hs => by
    obtain ⟨-, -, hsh, -⟩ := hper ⟨k, by rw [hs]; rfl⟩
    rwa [starAt_eq_of_eq_some hs] at hsh
  have hEU : MemberUniverse L E :=
    (diagInAtChain (a := a) W.apart hJ hU.1 hne).C.memberUniverse_of_execution
      (diagInAtSorted hinh W hJ hU.1 hne) O K hinh (upCut_supportBelow hN) HubChain.keyedBy hE
  refine ⟨JointShape.of_starShape hsh, hEU, fun v => ?_⟩
  constructor
  · rintro ⟨k, s, hs, hsv⟩
    obtain ⟨s₀, hs₀, -, hrel⟩ := hper ⟨k, by rw [hs]; rfl⟩
    rw [starAt_eq_of_eq_some hs] at hrel
    obtain ⟨hv0, h⟩ := (hrel v).mp hsv
    exact ⟨hv0, _, s₀, hs₀, h⟩
  · rintro ⟨hv0, c, s₀, hs₀, h⟩
    obtain ⟨r, hr⟩ := hon c s₀ (v 0) (v 1) hs₀ h
    obtain ⟨s₁, hs₁, -, hrel⟩ := hper r
    rw [hr, hs₀] at hs₁
    cases hs₁
    exact ⟨r.val, E.starAt r, (Option.some_get r.property).symm, (hrel v).mpr ⟨hv0, h⟩⟩

/-- **Every execution of `F ∘ Diag_A` is a typed, finite arrow from `A` to `τ` with disjoint
guards, whose relation is `F`'s on the diagonal** (support; ledger S0.exec, S0.sequent,
S0.universe, S0.H3c; DT report l. 58 and l. 282, in `×` form): for `F` of the shape of an arrow
from `(5, [])` to `o`, typed and finite, with well-shaped splits, every execution has the joint
shape with the input `(0, [])` and the output `o`, is typed at `L` with finite support, has
well-shaped splits (two of its stars realising one input meet `F` at one star, by `F`'s splits),
and `(x, w)` is in its relation exactly when `x` is a value of `A` and `(pair(x, x), w)` is in
`F`'s. It may have no star: that needs a pair of `F` on the diagonal, as `diagIn_execution` asks.
The shape, the typing and the relation are `diagInAt_execution_perStar`'s; the splits are added
here. -/
theorem diagInAt_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (W : DiagInTyping LF L o A τ) (hJ : JointShape (rootSite 5) [o] F) (hU : UniverseOne LF F)
    (hsp : SplitsWellShaped LF F) (hne : ∃ c, Occurs F c) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    JointShape (rootSite 0) [o] E ∧ MemberUniverse L E ∧ SplitsWellShaped L E ∧
      ∀ v, JointRel S L (rootSite 0) [o] E v ↔
        IsValue S A (v 0) ∧ JointRel S LF (rootSite 5) [o] F
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  obtain ⟨hJE, hEU, hrel⟩ := diagInAt_execution_perStar O K hinh W hJ hU hne hE
  obtain ⟨key, hinj, -, hper⟩ := diagInAt_execution_keys O K hinh W hJ hU.1 hne hE
  have hsh : ∀ k s, E k = some s → StarShape (rootSite 0) [o] s := fun k s hs => by
    obtain ⟨-, -, hsh, -⟩ := hper ⟨k, by rw [hs]; rfl⟩
    rwa [starAt_eq_of_eq_some hs] at hsh
  have hct : LF.IsCaseTyped (rootSite 5) := ⟨.prod A A, W.srcSites, W.srcIn⟩
  refine ⟨hJE, hEU, splitsWellShaped_of_inputs O W.inSort hsh hEU.1
    (fun k k' s s' w w' hs hs' hw hw' h0 => ?_), hrel⟩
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

/-- **Every execution of `F ∘ Diag_A`, for an `F` whose stars have their output's variables in
their guards, has the same** (support; ledger S0.exec): the line's first star is a star of `F`,
its right port its guard, and `Diag_A`'s left port `pair(x, x)` has the variables of its free
payload `x` (`HubChain.Line.outputVarsInInput`, `hasVar_pairTerm`). -/
theorem diagInAt_outputVarsInInput (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (W : DiagInTyping LF L o A τ)
    (hJ : JointShape (rootSite 5) [o] F) (hT : Typed S LF F) (hne : ∃ c, Occurs F c)
    (hFv : ∀ c : F.Occurrence, OutputVarsInInput (rootSite 5) o (F.starAt c))
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E)
    (r : E.Occurrence) : OutputVarsInInput (rootSite 0) o (E.starAt r) := by
  have hP : ∀ (δ : LinkDiagram (diagInCut a F) DualD)
      (l : (diagInAtChain (a := a) W.apart hJ hT hne).Line δ)
      (u : ScopedEquation.PrincipalFamilySolution δ.equation), δ.CorrectSaturated →
      OutputVarsInInput (rootSite 0) o
        (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) := by
    intro δ l u hδ
    obtain ⟨c, hc, hFc⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hFc
    refine l.outputVarsInInput (diagInAtSorted hinh W hJ hT hne) O K hinh hδ.2 u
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
  obtain ⟨key, -, hkey, -⟩ := (diagInAtChain (a := a) W.apart hJ hT hne).execution_keys hE
    (fun _ s => OutputVarsInInput (rootSite 0) o s) hP
    (fun _ s s' hv h => h.variant hv)
  exact (hkey r).2.2

end DiagInAt

/-! ## The composite `(f × f) ∘ Diag_A`: the diagonal-in cut at the output `(3, [])` -/

section DiagIn

variable {a : Nat} {A B : CaseSort S.Base} {F : RawConstellation signature}

/-- **The typing of `(f × f) ∘ Diag_A`** (support; ledger S0.interface): `f × f` at `prodLoc A B`,
the composite at `diagLoc A B`, and the output `(3, [])` of sort `B × B`. -/
theorem diagInTyping_prod (A B : CaseSort S.Base) :
    DiagInTyping (prodLoc A B) (diagLoc A B) (rootSite 3) A (.prod B B) where
  apart := ⟨by decide, by decide, by decide⟩
  srcSites := .inl rfl
  srcIn := union_single_sortAt_left
  srcOut := union_single_sortAt_right (by decide)
  inSites := .inl rfl
  inSort := union_single_sortAt_left
  outSites := .inr rfl
  outSort := union_single_sortAt_right (by decide)

/-- **`(f × f) ∘ Diag_A` is a hub chain** (support; ledger S0.exec), for any `F` of the shape of an
arrow from `(5, [])` to `(3, [])`, typed: `F`, the wire, `Diag_A`. `diagInAtChain` at the output
`(3, [])`. -/
abbrev diagInChain (hJ : JointShape (rootSite 5) [rootSite 3] F) (hT : Typed S (prodLoc A B) F)
    (hne : ∃ c, Occurs F c) : HubChain (diagInCut a F) :=
  diagInAtChain (diagInTyping_prod A B).apart hJ hT hne

/-- **A star of `f × f`, typed for `Diag_A`'s cut** (support; ledger S0.universe; the review of
#493, §1: "the proof must type the actual wire payload at A×A"): its input in `T_{A×A}`, its output
typed at `{(0, []) : A, (3, []) : B × B}`. `jointShape_typed_diagInAt` at `diagInTyping_prod`. -/
theorem jointShape_typed_diagIn (hJ : JointShape (rootSite 5) [rootSite 3] F) {c : Nat}
    {Γ : SortCtx S} (hΓ : ∀ p x, F.rayRef c p = some x → RayTyped S (prodLoc A B) Γ x) :
    (∀ p π, F.rayRef c p = some (LocalisedStellar.siteRay true (.address (5, [])) π) →
      InT S Γ (.prod A A) π) ∧
    ∀ p x, F.rayRef c p = some x →
      (∀ π, x ≠ LocalisedStellar.siteRay true (.address (5, [])) π) →
        RayTyped S (diagLoc A B) Γ x :=
  jointShape_typed_diagInAt (diagInTyping_prod A B).srcIn (diagInTyping_prod A B).srcOut
    (diagInTyping_prod A B).outSites (diagInTyping_prod A B).outSort hJ hΓ

/-- **`(f × f) ∘ Diag_A` is sorted** (support; ledger S0.universe): both boundaries of sort `A × A`,
the wire's payload typed at `A × A`, not at the atom `a`'s sort. `diagInAtSorted` at
`diagInTyping_prod`. -/
abbrev diagInSorted (hinh : ∀ τ, SortInhabited S τ) (hJ : JointShape (rootSite 5) [rootSite 3] F)
    (hT : Typed S (prodLoc A B) F) (hne : ∃ c, Occurs F c) :
    (diagInChain (a := a) hJ hT hne).C.Sorted (diagLoc A B)
      (cutSites (.negAtom a) (4, []) (5, [])) :=
  diagInAtSorted hinh (diagInTyping_prod A B) hJ hT hne

/-- **The output star of a class of `(f × f) ∘ Diag_A` has the shape of an arrow from `(0, [])` to
`(3, [])`** (support; ledger S0.sequent): its free rays are `Diag_A`'s `+(0)(x)` and its star of
`f × f`'s output. `diagInAt_starShape` at `diagInTyping_prod`. -/
theorem diagIn_starShape (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hJ : JointShape (rootSite 5) [rootSite 3] F) (hT : Typed S (prodLoc A B) F)
    (hne : ∃ c, Occurs F c) {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (diagInChain hJ hT hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 0) [rootSite 3]
      (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) :=
  diagInAt_starShape O K hinh (diagInTyping_prod A B) hJ hT hne hsat l u

/-- **The joint tuples of a class of `(f × f) ∘ Diag_A`, from its star of `f × f`** (support; ledger
S0.sequent; DT report l. 58, "(f×f)∘Diag_A … with outputs pair(t_k, t̃_k)"; the review of #493, §2:
"Only the subsequent diagonal cut restricts to equal keys"): `(x, w)` exactly when `x` is a value of
`A` and `(pair(x, x), w)` a tuple of the star, under every principal solution.
`diagInAt_starJointRel_iff` at `diagInTyping_prod`. -/
theorem diagIn_starJointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hJ : JointShape (rootSite 5) [rootSite 3] F)
    (hT : Typed S (prodLoc A B) F) (hne : ∃ c, Occurs F c)
    {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (diagInChain hJ hT hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {c : Nat} (hc : δ.map.vertex l.v₀ = 2 * c + 1) {s : RawStar signature} (hs : F c = some s)
    (v : Nat → Term signature) :
    StarJointRel S (diagLoc A B) (rootSite 0) [rootSite 3]
        (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) v ↔
      IsValue S A (v 0) ∧ StarJointRel S (prodLoc A B) (rootSite 5) [rootSite 3] s
        (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
  diagInAt_starJointRel_iff O K hinh (diagInTyping_prod A B) hJ hT hne hsat l u hc hs v

/-- **`(f × f) ∘ Diag_A` has an execution** (support; ledger S0.exec), under `HMGU`, for a finite
`F`: the classes of the stars of `F` whose guard meets the diagonal, by `HubChain.exists_execution`.
`diagInAt_exists_execution` at the output `(3, [])`. -/
theorem diagIn_exists_execution (hMGU : HMGU) (hJ : JointShape (rootSite 5) [rootSite 3] F)
    (hU : UniverseOne (prodLoc A B) F) (hne : ∃ c, Occurs F c) :
    ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, [])
      (diagStar (rootSite 0) (rootSite 4)) F E :=
  diagInAt_exists_execution hMGU (diagInTyping_prod A B).apart hJ hU hne

/-- **Every execution of `(f × f) ∘ Diag_A`, star by star: the per-key normal form** (support;
ledger S0.exec, S0.sequent): for every representative and principal solution that `IsExecution`
admits, its stars correspond one to one, by an injective key, to the stars of `F` whose input
meets the diagonal; each has the shape of an arrow from `(0, [])` to `(3, [])`, and its tuples are
`(x, w)` with `(pair(x, x), w)` a tuple of its star of `F`. The key is taken by
`Classical.choose`. `diagInAt_execution_keys` at `diagInTyping_prod`. -/
theorem diagIn_execution_keys (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hJ : JointShape (rootSite 5) [rootSite 3] F)
    (hT : Typed S (prodLoc A B) F) (hne : ∃ c, Occurs F c) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    ∃ key : E.Occurrence → Nat, (∀ o o', key o = key o' → o = o') ∧
      (∀ c s x w, F c = some s → StarJointRel S (prodLoc A B) (rootSite 5) [rootSite 3] s
        (pairValues (pairTerm x x) w) → ∃ o, key o = c) ∧
      ∀ o, ∃ s, F (key o) = some s ∧ StarShape (rootSite 0) [rootSite 3] (E.starAt o) ∧
        ∀ v, StarJointRel S (diagLoc A B) (rootSite 0) [rootSite 3] (E.starAt o) v ↔
          IsValue S A (v 0) ∧ StarJointRel S (prodLoc A B) (rootSite 5) [rootSite 3] s
            (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
  diagInAt_execution_keys O K hinh (diagInTyping_prod A B) hJ hT hne hE

/-- **Every execution of `(f × f) ∘ Diag_A` is a non-empty, typed, finite arrow from `A` to
`B × B` with disjoint guards, whose relation is `F`'s on the diagonal** (support; ledger S0.exec,
S0.sequent, S0.universe, S0.H3c; DT report l. 58 and l. 282, in `×` form): for `F` of the shape of
an arrow from `(5, [])` to `(3, [])`, typed and finite, with well-shaped splits and a pair
`(pair(c₀, c₀), w₀)` in its relation, every execution has the joint shape with the input `(0, [])`
and the output `(3, [])`, is typed at `{(0, []) : A, (3, []) : B × B}` with finite support, has
well-shaped splits (two of its stars realising one input meet `F` at one star, by `F`'s splits) and
a star, and `(x, w)` is in its relation exactly when `x` is a value of `A` and `(pair(x, x), w)` is
in `F`'s. `diagInAt_execution` at `diagInTyping_prod`, with a star from the diagonal pair. -/
theorem diagIn_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hJ : JointShape (rootSite 5) [rootSite 3] F) (hU : UniverseOne (prodLoc A B) F)
    (hsp : SplitsWellShaped (prodLoc A B) F) (hne : ∃ c, Occurs F c)
    (hdiag : ∃ c₀ w₀, IsValue S A c₀ ∧
      JointRel S (prodLoc A B) (rootSite 5) [rootSite 3] F (pairValues (pairTerm c₀ c₀) w₀))
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    JointShape (rootSite 0) [rootSite 3] E ∧ MemberUniverse (diagLoc A B) E ∧
      SplitsWellShaped (diagLoc A B) E ∧ (∃ k, Occurs E k) ∧
      ∀ v, JointRel S (diagLoc A B) (rootSite 0) [rootSite 3] E v ↔
        IsValue S A (v 0) ∧ JointRel S (prodLoc A B) (rootSite 5) [rootSite 3] F
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  obtain ⟨hJE, hUE, hspE, hrel⟩ :=
    diagInAt_execution O K hinh (diagInTyping_prod A B) hJ hU hsp hne hE
  refine ⟨hJE, hUE, hspE, ?_, hrel⟩
  obtain ⟨c₀, w₀, hc₀, h₀⟩ := hdiag
  obtain ⟨k, s, hs, -⟩ := (hrel (pairValues c₀ w₀)).mpr ⟨hc₀, h₀⟩
  exact ⟨k, by show (E k).isSome = true; rw [hs]; rfl⟩

end DiagIn

/-! ## An upstream hub cut whose arrow side has no star

The projections' cut `f ∘ π_j` and the diagonal-in cut `F ∘ Diag_A` are upstream hub cuts,
`hub ⊎ K ⊎ Φ`, read above as hub chains when `Φ` has a star. With no star in `Φ` there is no site
chain (`SiteChain.nonempty` fails), and the union is the hub and the wire alone: it is read here
directly on its diagrams, for `CaseTyped.ProductPairing`'s empty factors (the review of #527,
item 6: "Treat empty factors separately …; do not infer ordinary execution emptiness from selected
composition"). The union has one link, the hub's output to the wire's `+` port
(`upCut_link_of_empty`); so one diagram of the two is correct and saturated
(`upCut_exists_correctSaturated_of_empty`), every diagram leaves a ray free at a cut site
(`upCut_exists_freeCutPort_of_empty`), and the only site rays of an output star are the hub's
input's (`upCut_outputStar_siteRay_of_empty`): the wire's free end is frozen into a pad. -/

section UpCutEmpty

variable {a : Nat} {w w' : SequentVertex} {ℓh : StableSite} {g h : Term signature}
  {Φ : RawConstellation signature}

/-- **The rays of an upstream cut union whose arrow side has no star** (support; ledger S0.exec):
the wire's `+w(X)` and `−w'(X)` at `2`, and the hub's `+ℓh(g)` and `−w(h)` at `0`. -/
theorem upCut_rayRef_of_empty (hΦ : ∀ j, ¬ Occurs Φ j) {k p : Nat} {x : Term signature}
    (hx : (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef k p = some x) :
    (k = 2 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (.address w) X) ∨
      (k = 2 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (.address w') X) ∨
      (k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true ℓh g) ∨
      (k = 0 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (.address w) h) := by
  rcases upCut_rayRef_cases hx with ⟨-, hΦx⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact absurd (RawConstellation.isSome_of_rayRef hΦx) (hΦ _)
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, rfl, rfl⟩))

/-- **The one link of an upstream cut union whose arrow side has no star** (support; ledger
S0.exec): the hub's output `−w(h)`, at its port `1`, with the wire's `+w(X)`, at its port `0`, in
either orientation. The hub's input and the wire's `−w'(X)` have no partner: no ray of the union
has the opposite sign at their site. No choice. -/
theorem upCut_link_of_empty (hΦ : ∀ j, ¬ Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h)
    (d : LinkEdge (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ) DualD) :
    (d.source = 0 ∧ d.left.index.val = 1 ∧ d.target = 2 ∧ d.right.index.val = 0) ∨
      (d.source = 2 ∧ d.left.index.val = 0 ∧ d.target = 0 ∧ d.right.index.val = 1) := by
  have hl := d.left.rayRef_eq
  have hr := d.right.rayRef_eq
  have hd := d.link
  have key : ∀ {c c' : Bool} {ℓ ℓ' : StableSite} {t s : Term signature}, PlainTerm t →
      PlainTerm s → d.left.value = LocalisedStellar.siteRay c ℓ t →
      d.right.value = LocalisedStellar.siteRay c' ℓ' s → c = !c' ∧ ℓ = ℓ' :=
    fun ht hs e e' => by
      rw [e, e'] at hd
      exact ⟨((LocalisedStellar.dual_siteRay_iff ht hs).mp hd).1,
        ((LocalisedStellar.dual_siteRay_iff ht hs).mp hd).2.1⟩
  have hX : PlainTerm (X : Term signature) := .var 0
  rcases upCut_rayRef_of_empty hΦ hl with ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ <;>
    rcases upCut_rayRef_of_empty hΦ hr with ⟨h1', h2', e'⟩ | ⟨h1', h2', e'⟩ | ⟨h1', h2', e'⟩ |
      ⟨h1', h2', e'⟩
  · exact absurd (key hX hX e e').1 (by decide)
  · exact absurd (key hX hX e e').2 hww
  · exact absurd (key hX hg e e').1 (by decide)
  · exact .inr ⟨h1, h2, h1', h2'⟩
  · exact absurd (key hX hX e e').2.symm hww
  · exact absurd (key hX hX e e').1 (by decide)
  · exact absurd (key hX hg e e').2.symm hℓw'
  · exact absurd (key hX hh e e').1 (by decide)
  · exact absurd (key hg hX e e').1 (by decide)
  · exact absurd (key hg hX e e').2 hℓw'
  · exact absurd (key hg hg e e').1 (by decide)
  · exact absurd (key hg hh e e').2 hℓw
  · exact .inl ⟨h1, h2, h1', h2'⟩
  · exact absurd (key hh hX e e').1 (by decide)
  · exact absurd (key hh hg e e').2.symm hℓw
  · exact absurd (key hh hh e e').1 (by decide)

/-- **An upstream cut union whose arrow side has no star has a correct saturated diagram**
(support; ledger S0.exec): the hub linked to the wire (`LinkDiagram.ofLink`). It is correct, the
wire's variable sent to the hub's output payload; and saturated, the union's one link being used
at both ends (`upCut_link_of_empty`). So every ordinary execution of the cut has a star. No
choice. -/
theorem upCut_exists_correctSaturated_of_empty (hΦ : ∀ j, ¬ Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h) :
    ∃ δ : LinkDiagram (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ) DualD,
      δ.CorrectSaturated := by
  obtain ⟨r₁, hr₁, hv₁⟩ := RawConstellation.exists_ray_of_rayRef
    (upCut_rayRef_hub_one (a := a) (w := w) (w' := w') (ℓh := ℓh) (g := g) (h := h) (Φ := Φ))
  obtain ⟨r₂, hr₂, hv₂⟩ := RawConstellation.exists_ray_of_rayRef
    (upCut_rayRef_wire_zero (a := a) (w := w) (w' := w') (ℓh := ℓh) (g := g) (h := h) (Φ := Φ))
  have hd : DualD r₁.value r₂.value := by
    rw [hv₁, hv₂]
    exact (LocalisedStellar.dual_siteRay_iff hh (.var 0)).mpr
      ⟨rfl, rfl, (LocalisedStellar.unifiable_X h).symm⟩
  let δ := LinkDiagram.ofLink r₁ r₂ hd
  have hlt : ∀ v : Fin δ.graph.vertexCount, v.val < 2 := fun v => v.isLt
  refine ⟨δ, ?_, ?_⟩
  · let ξ : Fin δ.graph.vertexCount → Nat → Term signature :=
      fun v => if v.val = 0 then fun x => .var x else fun _ => h
    refine δ.correct_of_solves (ξ := ξ) fun e => ?_
    have hs : ξ (δ.graph.source e) = fun x => .var x := rfl
    have hT : ξ (δ.graph.target e) = fun _ => h := rfl
    have hl : (δ.map.edge e).left.value = r₁.value := rfl
    have hr : (δ.map.edge e).right.value = r₂.value := rfl
    show Term.subst (ξ (δ.graph.source e)) (Term.underlying (δ.map.edge e).left.value) =
      Term.subst (ξ (δ.graph.target e)) (Term.underlying (δ.map.edge e).right.value)
    rw [hs, hT, hl, hr, hv₁, hv₂, LocalisedStellar.subst_underlying_siteRay _ _ _ hh,
      LocalisedStellar.subst_underlying_siteRay _ _ _ (show PlainTerm X from .var 0),
      Term.subst_var]
    rfl
  · rintro ⟨v, p⟩ ⟨out, d, hd1, hd2⟩
    have hd1' : cond out d.source d.target = if v.val = 0 then 0 else 2 := hd1
    have hd2' : cond out d.left.index.val d.right.index.val = p := hd2
    have hv := hlt v
    rcases upCut_link_of_empty hΦ hww hℓw hℓw' hg hh d with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      cases out <;> simp only [Bool.cond_true, Bool.cond_false, h1, h2, h3, h4] at hd1' hd2'
    · have h0 : ¬ v.val = 0 := fun h0 => by rw [ite_eq_left h0] at hd1'; cases hd1'
      exact ⟨⟨0, Nat.one_pos⟩, true, RayPort.ext (Fin.ext (show (1 : Nat) = v.val by omega))
        (hr₂.trans hd2')⟩
    · have h0 : v.val = 0 := Decidable.byContradiction fun h0 => by
        rw [ite_eq_right h0] at hd1'; cases hd1'
      exact ⟨⟨0, Nat.one_pos⟩, false, RayPort.ext (Fin.ext h0.symm) (hr₁.trans hd2')⟩
    · have h0 : v.val = 0 := Decidable.byContradiction fun h0 => by
        rw [ite_eq_right h0] at hd1'; cases hd1'
      exact ⟨⟨0, Nat.one_pos⟩, false, RayPort.ext (Fin.ext h0.symm) (hr₁.trans hd2')⟩
    · have h0 : ¬ v.val = 0 := fun h0 => by rw [ite_eq_left h0] at hd1'; cases hd1'
      exact ⟨⟨0, Nat.one_pos⟩, true, RayPort.ext (Fin.ext (show (1 : Nat) = v.val by omega))
        (hr₂.trans hd2')⟩

/-- **Every diagram of an upstream cut union whose arrow side has no star leaves a ray free at a
cut site** (support; ledger S0.exec): the wire's `−w'(X)`, which has no partner, when the diagram
holds the wire; and the hub's `−w(h)` otherwise, the diagram then having no edge, every edge
ending at the wire (`upCut_link_of_empty`). For every diagram, correct and saturated or not. So no
diagram discharges the cut (`CaseTyped.CutDischarge`'s `LinkDiagram.CutDischarged`, which this
module does not import). No choice. -/
theorem upCut_exists_freeCutPort_of_empty (hΦ : ∀ j, ¬ Occurs Φ j)
    (hww : (StableSite.address w) ≠ .address w') (hℓw : ℓh ≠ .address w)
    (hℓw' : ℓh ≠ .address w') (hg : PlainTerm g) (hh : PlainTerm h)
    (δ : LinkDiagram (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ) DualD) :
    ∃ (v : Fin δ.graph.vertexCount) (p : Nat) (c : Bool) (ℓ : StableSite) (t : Term signature),
      (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ).rayRef (δ.map.vertex v) p =
        some (LocalisedStellar.siteRay c ℓ t) ∧ ¬ δ.PortUsed v p ∧
      cutSites (.negAtom a) w w' ℓ := by
  -- every edge joins a hub vertex's port `1` and a wire vertex's port `0`
  have hedge : ∀ e : Fin δ.graph.edgeCount,
      (δ.map.vertex (δ.graph.source e) = 0 ∧ (δ.map.edge e).left.index.val = 1 ∧
        δ.map.vertex (δ.graph.target e) = 2 ∧ (δ.map.edge e).right.index.val = 0) ∨
      (δ.map.vertex (δ.graph.source e) = 2 ∧ (δ.map.edge e).left.index.val = 0 ∧
        δ.map.vertex (δ.graph.target e) = 0 ∧ (δ.map.edge e).right.index.val = 1) := fun e => by
    rw [← δ.map.preservesSource e, ← δ.map.preservesTarget e]
    exact upCut_link_of_empty hΦ hww hℓw hℓw' hg hh (δ.map.edge e)
  by_cases hwire : ∃ v, δ.map.vertex v = 2
  · obtain ⟨v, hv⟩ := hwire
    refine ⟨v, 1, false, .address w', X, by rw [hv]; exact upCut_rayRef_wire_one, ?_, .inr rfl⟩
    rintro ⟨e, b, he⟩
    cases b
    · have hs : δ.graph.source e = v := congrArg RayPort.vertex he
      have hp : (δ.map.edge e).left.index.val = 1 := congrArg RayPort.position he
      rcases hedge e with ⟨h1, -⟩ | ⟨-, h2, -⟩
      · rw [hs, hv] at h1
        cases h1
      · rw [hp] at h2
        cases h2
    · have hs : δ.graph.target e = v := congrArg RayPort.vertex he
      have hp : (δ.map.edge e).right.index.val = 1 := congrArg RayPort.position he
      rcases hedge e with ⟨-, -, -, h4⟩ | ⟨-, -, h3, -⟩
      · rw [hp] at h4
        cases h4
      · rw [hs, hv] at h3
        cases h3
  · -- no wire vertex: no edge, and a hub vertex's port `1` is free
    have hnoedge : ∀ e : Fin δ.graph.edgeCount, False := fun e => by
      rcases hedge e with ⟨-, -, h3, -⟩ | ⟨h1, -⟩
      · exact hwire ⟨_, h3⟩
      · exact hwire ⟨_, h1⟩
    let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
    have hv₀ : δ.map.vertex v₀ = 0 := by
      rcases upCut_isSome (δ.map.vertexDefined v₀) with ⟨-, hj⟩ | h2 | h0
      · exact absurd hj (hΦ _)
      · exact absurd ⟨v₀, h2⟩ hwire
      · exact h0
    exact ⟨v₀, 1, false, .address w, h, by rw [hv₀]; exact upCut_rayRef_hub_one,
      fun ⟨e, _, _⟩ => hnoedge e, .inl rfl⟩

/-- **The site rays of an output star of an upstream cut union whose arrow side has no star are
the hub's input's** (support; ledger S0.exec): under every principal solution, a ray of an output
star that is a site ray is a `+` ray at the hub's free site `ℓh`. The union's other rays are at
the cut sites `w` and `w'`, so they are frozen into pads (`freezeRay`), which are plain. So an
output star holds no `−` ray at all: the wire's free end "erases to a blank". With choice, through
`outputStar`. -/
theorem upCut_outputStar_siteRay_of_empty (hΦ : ∀ j, ¬ Occurs Φ j)
    (δ : LinkDiagram (cutUnion (.negAtom a) w w' (twoRayStar ℓh g (.address w) h) Φ) DualD)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (j : Fin (δ.outputStar u (cutSites (.negAtom a) w w')).1) {c : Bool} {ℓ : StableSite}
    {t : Term signature}
    (hj : (δ.outputStar u (cutSites (.negAtom a) w w')).2 j = LocalisedStellar.siteRay c ℓ t) :
    c = true ∧ ℓ = ℓh := by
  rw [LinkDiagram.outputStar_apply, LinkDiagram.outputRay_eq] at hj
  have hr := δ.rayRef_starAt (δ.freePortAt u (cutSites (.negAtom a) w w') j).1
    (δ.freePortAt u (cutSites (.negAtom a) w w') j).2
  generalize (δ.starAt (δ.freePortAt u (cutSites (.negAtom a) w w') j).1).2
    (δ.freePortAt u (cutSites (.negAtom a) w w') j).2 = x at hr hj
  generalize δ.solutionAt u (δ.freePortAt u (cutSites (.negAtom a) w w') j).1 = σ at hj
  -- a frozen ray is plain, so no site ray
  have frozen : ∀ {y : Term signature},
      LocalisedStellar.freezeRay (cutSites (.negAtom a) w w') y =
        LocalisedStellar.siteRay c ℓ t →
      LocalisedStellar.freezeRay (cutSites (.negAtom a) w w') y = y := fun {y} hy => by
    by_cases hsel : HasSelectedColour
        (LocalisedStellar.siteColours (cutSites (.negAtom a) w w')) y
    · rw [LocalisedStellar.freezeRay_of_selected hsel] at hy
      exact absurd (hy ▸ PlainTerm.underlying_is_plain y) LocalisedStellar.siteRay_not_plain
    · exact LocalisedStellar.freezeRay_of_not_selected hsel
  have cut : ∀ (bb : Bool) (ℓ' : StableSite) (s : Term signature),
      cutSites (.negAtom a) w w' ℓ' →
      LocalisedStellar.freezeRay (cutSites (.negAtom a) w w')
          (LocalisedStellar.siteRay bb ℓ' s) ≠
        LocalisedStellar.siteRay c ℓ t := fun bb ℓ' s hℓ' hy => by
    have hsel : HasSelectedColour (LocalisedStellar.siteColours (cutSites (.negAtom a) w w'))
        (LocalisedStellar.siteRay bb ℓ' s) := Or.inl ⟨ℓ', hℓ', rfl⟩
    rw [LocalisedStellar.freezeRay_of_selected hsel] at hy
    exact absurd (hy ▸ PlainTerm.underlying_is_plain _) LocalisedStellar.siteRay_not_plain
  rcases upCut_rayRef_of_empty hΦ hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · rw [LocalisedStellar.subst_siteRay] at hj
    exact absurd hj (cut _ _ _ (.inl rfl))
  · rw [LocalisedStellar.subst_siteRay] at hj
    exact absurd hj (cut _ _ _ (.inr rfl))
  · rw [LocalisedStellar.subst_siteRay] at hj
    rw [frozen hj] at hj
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hj
    exact ⟨rfl, rfl⟩
  · rw [LocalisedStellar.subst_siteRay] at hj
    exact absurd hj (cut _ _ _ (.inl rfl))

end UpCutEmpty

/-! ## The target `copyLawProductExecutions` -/

section ProductTarget

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The `×` form's constructions exist and lie in the universe** (support; ledger G1.D4): with
principal unifiers, for a non-empty R_c-shaped `f`, every execution of `Diag_B ∘ f` and of
`(f × f) ∘ Diag_A`, for every `f × f`, is in the members' universe at
`{(0, []) : A, (3, []) : B × B}`, and each exists. Over any sort signature with a sort oracle, a
code of the sorts and every sort inhabited. -/
theorem copyLawProduct_executions (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k) :
    ((∃ E₁, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (diagStar (rootSite 2) (rootSite 3)) E₁) ∧
        ∀ E₁, WiredCutExecution (.negAtom b) (1, []) (2, []) f
          (diagStar (rootSite 2) (rootSite 3)) E₁ → MemberUniverse (diagLoc A B) E₁) ∧
      (∃ F, ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F) ∧
      ∀ F, ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F →
        (∃ E₂, WiredCutExecution (.negAtom a) (4, []) (5, [])
            (diagStar (rootSite 0) (rootSite 4)) F E₂) ∧
          ∀ E₂, WiredCutExecution (.negAtom a) (4, []) (5, [])
            (diagStar (rootSite 0) (rootSite 4)) F E₂ → MemberUniverse (diagLoc A B) E₂ := by
  refine ⟨⟨diagOut_exists_execution hMGU hA hf hne,
    fun E₁ hE₁ => (diagOut_execution O K hinh hA hB hf hne hE₁).2.1⟩,
    exists_prodTwice hMGU O K hinh hA hB hf hne, fun F hF => ?_⟩
  obtain ⟨hJ, hU, hsp, hFne, hrel⟩ := prodTwice_execution O K hinh hA hB hf hne hF
  obtain ⟨k₀, hk₀⟩ := hne
  obtain ⟨c₀, e₀, h₀⟩ := exists_arrowRel_of_occurs O hA hf hk₀
  have hdiag : ∃ c₀ w₀, IsValue S A c₀ ∧
      JointRel S (prodLoc A B) (rootSite 5) [rootSite 3] F (pairValues (pairTerm c₀ c₀) w₀) :=
    ⟨c₀, pairTerm e₀ e₀, (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA)
      (arrowLocation_sortAt_output.trans hB) h₀).1,
      (hrel _).mpr ⟨c₀, c₀, e₀, e₀, rfl, rfl, h₀, h₀⟩⟩
  exact ⟨diagIn_exists_execution hMGU hJ hU hFne,
    fun E₂ hE₂ => (diagIn_execution O K hinh hJ hU hsp hFne hdiag hE₂).2.1⟩

/-- **`copyLawProductExecutions` holds** (generated; ledger G1.D4; the review of #474, as
`copyLawExecutions` is for `copyLaw`; the review of #493, §2: "Prove existence/adequacy before the
iff"): over the generated sorts (`SortOracle.gen`, `SortCode.gen`, `sortInhabited_gen`). -/
theorem copyLawProductExecutions_holds : copyLawProductExecutions := by
  intro hMGU κ a b A B hA hB f hf hne
  exact copyLawProduct_executions hMGU SortOracle.gen SortCode.gen sortInhabited_gen hA hB hf hne

end ProductTarget

end TranscendentalSyntax.MLL.CaseTyped
