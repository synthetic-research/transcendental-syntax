import Experiments.CaseTyped.ProductExecutions
import Experiments.CaseTyped.ProductCopyLaw
import Experiments.CaseTyped.LiteralCopyLaw
import Experiments.CaseTyped.ProductLiteralCopyLaw
import Experiments.CaseTyped.DeterminacyCalibration

/-!
# R_c⁺: the literal copy law's calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves D-5's fixtures `fixturePaddedIdentity` and
`fixtureP`, and the regressions the review of #493 names.

**What it proves.**
- *VDT's padded identity* `[+i(x), −o(x), l]` at `2 → 2` is #492's `calPaddedIdentity`
  (`idArrowPadded_eq`); it has a pad (`not_padFree_idArrowPadded`); at every assignment `κ` of `2`
  to the arrow's atoms it is R_c-admissible, exhaustive and a member (`idArrowPadded_admissible`);
  and, under `HMGU`, its `⅋` copy composites have executions, every two of which are `≃_c`, `~E`
  and not `~ps` (`idArrowPadded_par`); and its `×` copy composites, with some `f × f`, have
  executions, and for every execution of `Diag_2 ∘ f`, every `f × f` and every execution of
  `(f × f) ∘ Diag_2`, the two are `≃_c` and `~E` but not `~ps`, the first keeping the pad and the
  second pad-free (`idArrowPadded_prod`, by R1's `×` pair, `CaseTyped.ProductLiteralCopyLaw`): so
  `Fixtures.fixturePaddedIdentity` holds (`Fixtures.fixturePaddedIdentity_holds`).
- *DT's `P`* `[+i(x), −o(⋆), −o(⋆)]` at `1 → 1`: typed with finite support (`universeOne_starP`);
  not R_c-shaped, its two output rays against R_c's one (`not_rcShaped_starP`); against the sequent
  test `[−i(⋆)] ⊎ ε` (`placedTestsC_pointDiscardTest`), the consumer's ray has two partners in
  `P`'s one star, so H3_c (iii) fails at every location, independently of `HMGU`
  (`not_h3c_starP`), and with it `P_sh` (`not_psh_starP`) and membership
  (`not_arrowSequent_starP`); there is no `P × P`, unconditionally (`not_prodTwice_starP`):
  `P ∘ π₁` is a hub chain (`upArrow_starP`), and the class of any of its executions through `P`'s
  star keeps both of `P`'s outputs free, so its star, a variant, is no arrow star; and, under
  `HMGU`, the copy and discard laws hold on the nose: `δ_1 ∘ P`, `(P ⅋ P) ∘ δ_1` and `ε_1 ∘ P`
  have executions, every execution of the first two has one star, a variant of
  `[+i(x), −o₀(⋆), −o₀(⋆), −o₁(⋆), −o₁(⋆)]` (`copyP_execution`, `parCopyP_execution`), so every
  two are `~ps`, and every execution of the third has one star, a variant of `ε_1 = [+i(w)]`
  (`discardP_execution`): so `Fixtures.fixtureP` holds (`Fixtures.fixtureP_holds`).
- *`P`'s diagrams, classified directly*, as the review of #493 asks (§4): each of the three cut
  unions is a spider, a centre linked at two ports to wires and each wire to an end, the one wire
  and the one hub of `δ_1 ∘ P` and `ε_1 ∘ P` used twice (`spider_oneCutP`, `spider_copyCutP`; the
  links by sign and site, `oneCutP_rayRef`, `copyCutP_signed`). By connectedness, static
  saturation and ray injectivity, every saturated diagram of a spider is one frame of five vertices
  and four edges (`Spider.frame`), any two are isomorphic (`Spider.isoRel`), and one exists
  (`Spider.exists_saturated`). Here every one is correct (`oneCutP_frame`, `copyCutP_frame`), so
  executions exist under `HMGU` (`Spider.exists_execution`), and every execution has one star, a
  frame's output star under a principal solution (`Spider.execution_unique`), read off the frame's
  free ports (`LinkDiagram.free_iff_of_edgeAt`, `LinkDiagram.outputStar_variant_of_free`); the
  centre's input variable stays a variable, by principality.
- *Two regressions*: a singleton-type fresh output, `[+i(x), −o(v)]` at `1 → 1`, has copy pairs
  that are `≃_c` but neither `~E` nor `~ps` (`calFreshArrow_literal`); and a determinate arrow with
  two stars, the identity on `1 + 1` by cases (`calSplitIdentity`, R_c-admissible:
  `calSplitIdentity_rcAdmissible`), satisfies the copy law in `×` form up to `≃_c`, for every
  `f × f`, whose joint refinement pairs its stars in all four ways, and in `⅋` form on the nose
  (`calSplitIdentity_copy`).
- *The product-law regressions* (the reviews of #499, 4(c), and #507, 4(a)), each with existence
  under `HMGU` stated apart from its universal clauses, which need no `HMGU`, since the three laws'
  per-pair forms take the executions as given (`prodPair_equivC_iff`,
  `prodPair_erasedEquivalent_iff`, `prodPair_plainSiteEquivalent_iff`):
  - the singleton-type fresh output in `×` form: every triple of executions is `≃_c`, `R_f` being
    functional, but neither `~E` nor `~ps`, the arrow not being literally determinate
    (`calFreshArrow_prod`);
  - a fresh output of type `1 + 1`, `[+i(x), −o(v)]` at `1 → 1 + 1`, in `×` form: no triple is
    `≃_c`, `~E` or `~ps`, `R_f` relating `⋆` to both values (`calFreshArrow_two_prod`);
  - the identity on `1 + 1` by cases in `×` form: every `f × f` has exactly four occurrences, one
    in the joint normal form of each ordered pair of its two stars, and every execution of
    `Diag_2 ∘ f` and of `(f × f) ∘ Diag_2` exactly two, one through each star, by the occurrence
    correspondences of `CaseTyped.ProductLiteralCopyLaw` (`prodTwice_bijection`,
    `diagOut_bijection`, `diagIn_bijection`); and every triple is `≃_c`, `~E` and `~ps`
    (`calSplitIdentity_prod`).

**Source contract.** DT's final report l. 83 and ll. 335–340; VDT's final report l. 25, ll.
198–205 (the padded identity) and ll. 217–223 (claim 4f, `P`). The review of #493, §4: "The
sequent test's consumer has two partners in P's star, violating H3c(iii); this failure is
independent of HMGU. The negative ProdTwice statement is unconditional ... the supposed execution
supplies its own witness"; "Reuse #492's calibration via equality or a presentation lemma instead
of redoing its membership proof"; "A singleton-fresh-output literal/erasure negative case ... and a
multi-star determinate product case are useful proof-phase regressions"; and "Hand layout: δ∘P has
the P vertex and two disjoint wire/copy branches, each copy hub consuming one of the two negative
ports; the other cut has one central copy, two wires and two P occurrences ... Connectedness,
static saturation and ray injectivity must classify all diagrams (including the repeated
hub/consumer occurrences); do not apply the unique-port SiteChain theorem unchanged to P". VDT's
report l. 218: "δ∘P ~ps (P⅋P)∘δ, and ε∘P ~ps ε_1". The review of #499, 4(c): "Strengthen
calSplitIdentity_copy with a 4-occurrence F and 2-occurrence diagonal-output regression, existence
separately, and a negative nonfunctional product fixture (fresh Bool output) plus the singleton
fresh product fixture once R1× is proved"; and of #507, 4(a): "singleton fresh output gives EquivC
but neither ~E nor ~ps, fresh Bool output fails all three; explicit existence and counts for a
two-star determinate f (four F occurrences, two final residual occurrences) with both ~E and ~ps".
DT's final report ll. 24–25 (Study 8's counterexample, the fresh output of type `2`).

**What is not claimed.** VDT's minimality of `P`, an enumeration. The spider classification is
proved for `P`'s three cut unions only, not as a theorem on constellations with several ports at a
boundary site.

**Choices made here.** The padded identity is reached through #492's datum by an equality
(`idArrowPadded_eq`), and its admissibility re-run at any `κ`, `a`, `b` with #492's one-star
lemmas (`rcShaped_calOneStar`, `calArrowStar_typed`). `P`'s H3_c failure uses the unifiable
disjunct of `D_c`, so it holds at every location; its non-membership follows at
`arrowLocation κ a b`. `P`'s cut unions are classified as spiders, not as site chains, since `P`
has two ports at its boundary site; their links are fixed by sign and site. An execution's one star
is compared with a fixed star with `X` at the input: its free ports are listed once each, in a
fixed order (`LinkDiagram.outputStar_variant_of_free`), and the input variable renamed to `X`
(`variant_listStar_var_head`). The copy pair's two stars are then variants, so `~ps` holds with
each ray matched to an equal one (`plainSiteEquivalent_of_unique`).

**Choice.** The padded identity's admissibility and laws (`idArrowPadded_admissible`,
`idArrowPadded_par`, `idArrowPadded_prod`, `Fixtures.fixturePaddedIdentity_holds`),
`not_prodTwice_starP`, `calFreshArrow_literal`, the product-law regressions
(`calFreshArrow_prod`, `calFreshArrow_two_prod`, `calSplitIdentity_prod`) and the two-star arrow's
laws (`calSplitIdentity_copy`) use `Classical.choice`, through `copyLaw_holds`, IC6, the laws'
per-pair forms, the correspondences and the executions.
So do, of `P`'s laws on the nose, `spiderLink_centre`, `spiderLink_wire`, `spiderLink_end`,
`Spider.end_cases`, `Spider.frame`, `Spider.isoRel` and `Spider.exists_saturated`, through
`omega`'s proofs; `LinkDiagram.outputStar_variant_of_free`, `LinkDiagram.freezeRay_subst_getD`,
`Spider.exists_execution` and `Spider.execution_unique`, through R00's freezing;
`plainSiteEquivalent_of_unique`, through `forgetSite`; and `spider_oneCutP`, `oneCutP_frame`,
`copyP_execution`, `discardP_execution`, `copyCutP_rayRef_first`, `copyCutP_rayRef_second`,
`copyCutP_rayRef`, `copyCutP_signed`, `spider_copyCutP`, `copyCutP_frame`, `parCopyP_execution`
and `Fixtures.fixtureP_holds`, through these and relocation. `P`'s rays, shape, typing, H3_c and
`P_sh` failures, the sequent test and non-membership, the padded identity's equality and pad,
`upArrow_starP`, the two-star arrow's rays, guards and admissibility, and the other spider, frame
and one-cut lemmas use none.

**Ledger** (plan §4). Scope: base. Calibration: the theorems here and `calSplitIdentity` (G1.D4),
each given the supplied ids its statement uses: `S0.*` with S1.syntax where it composes with the
supplied syntax (δ, ε, Diag, f ⅋ f, the projections or the joint refinement), S1.wire where it
executes a wired cut, and L.hMGU where it asks for `HMGU` (the review of #499, 4(d)).
Support: `starP_rayRef`, `starP_rayRef_output`, `calSplitIdentity_rayRef`,
`occurs_calSplitIdentity` (S0.sequent), `not_unifiable_inl_inr` (S0.H3c), `upArrow_starP`
(S0.exec), `point_caseType_one` (S0.pres), and the spiders, their frames, executions and outputs
(S0.exec): `SpiderLink`, `Spider`, `LinkDiagram.EdgeAt`, `rayPort_eq_mk`, `Spider.ends`,
`spiderLink_centre`, `spiderLink_wire`, `spiderLink_end`, `Spider.frame`,
`sameUndirectedLink_of_edgeAt`, `Spider.isoRel`, `spiderGraph`, `spiderGraph_connected`,
`Spider.end_cases`, `Spider.exists_saturated`, `LinkDiagram.EdgeAt.edgeHolds_iff`,
`LinkDiagram.EdgeAt.portUsed_left`, `LinkDiagram.EdgeAt.portUsed_right`,
`LinkDiagram.EdgeAt.eq_or_eq`, `LinkDiagram.portUsed_iff_of_edgeAt`,
`LinkDiagram.free_iff_of_edgeAt`, `LinkDiagram.outputStar_variant_of_free`,
`LinkDiagram.freezeRay_subst_getD`, `exists_linkEdge_siteRay`, `Spider.exists_execution` (with
`HMGU`), `Spider.execution_unique`, `plainSiteEquivalent_of_unique`, `variant_listStar_var_head`,
`plainTerm_unitTerm`, `rename_siteRay_unitTerm`, `exists_rayRef_iff_of_list` and
`oneCut_rayRef_hub`. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ProductExecutions`, for the projections' hub chain and the two-site
locations (`upChain`, `projCut`, `union_single_sortAt_left`); `CaseTyped.ProductCopyLaw`, for the
copy law in `×` form, quantified and per pair (`copy_law_product`, `prodPair_equivC_iff`);
`CaseTyped.LiteralCopyLaw`, for R1's
`⅋` pair per pair (`parPair_plainSiteEquivalent_iff`, `parPair_erasedEquivalent_iff`,
`parPair_executions`); `CaseTyped.ProductLiteralCopyLaw`, for R1's `×` pair per pair, the class
ray forms and the occurrence correspondences (`prodPair_plainSiteEquivalent_iff`,
`prodPair_erasedEquivalent_iff`, `diagIn_padFree`, `padFree_of_diagOut`, `prodTwice_bijection`,
`diagOut_bijection`, `diagIn_bijection`); `CaseTyped.DeterminacyCalibration`, #492's calibration
(`calPaddedIdentity`, `calFreshArrow`, `calFreshArrow_unit`, `freshOutputsOneValue_calFreshArrow`,
`not_freshOutputsOneValue_calFreshArrow`, `not_determinate_calFreshArrow`), and through it the
fresh-variable criterion (`functional_of_freshOutputsOneValue`,
`freshOutputsOneValue_of_functional`, `CaseTyped.FreshVariables`;
`freshOutputsOneValue_of_determinate`, `CaseTyped.DeterminacyCriterion`); and, through these,
`CaseTyped.CopyLawExecutions`' cut
unions (`oneCutUnion`, `copyCutUnion`, `oneCut_rayRef_cases`, `copyCut_rayRef_cases`) and
`CaseTyped.ChainExecutions`' principal solutions (`solves_solutionAt`,
`exists_eq_subst_solutionAt`). No calibration module of another wave is imported but #492's, as
the review asks.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## VDT's padded identity -/

section PaddedIdentity

/-- **VDT's padded identity is #492's** (calibration; ledger G1.D4): `idArrowPadded`, the
`Fixtures` statement's datum, is `calPaddedIdentity`, `CaseTyped.DeterminacyCalibration`'s. -/
theorem idArrowPadded_eq : Fixtures.idArrowPadded = calPaddedIdentity := by
  funext k
  match k with
  | 0 =>
    exact congrArg some (Sigma.ext rfl (heq_of_eq (funext fun j => match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl)))
  | k + 1 => rfl

/-- **The padded identity has a pad** (calibration; ledger G1.D4): its third ray, `l`. -/
theorem not_padFree_idArrowPadded : ¬ PadFree Fixtures.idArrowPadded :=
  fun h => h 0 2 Fixtures.lTerm rfl (plainTerm_branchTerm _)

/-- **The padded identity is R_c-admissible, exhaustive and a member, at every assignment of `2` to
the arrow's atoms** (calibration; ledger G1.D4; VDT report l. 199: "It is a typed, determinate,
exhaustive member"): `calPaddedIdentity_caseArrow`'s argument, at any `κ`, `a`, `b`. -/
theorem idArrowPadded_admissible {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    RcAdmissible κ (arrowPlacement a b) Fixtures.idArrowPadded ∧
      ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) Fixtures.two
        Fixtures.idArrowPadded ∧
      arrowSequent κ a b Fixtures.idArrowPadded := by
  rw [idArrowPadded_eq]
  have hpads : ∀ r ∈ [branchTerm Branch.left],
      R00Payload genSignature (calCtx Fixtures.two Fixtures.two) r := fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨plainTerm_branchTerm _, fun y hy => absurd hy
      (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _) y), noGenCtor_branchTerm _⟩
  have hsh : RcShaped κ (arrowPlacement a b) calPaddedIdentity :=
    rcShaped_calOneStar (Γ := calCtx Fixtures.two Fixtures.two) ha hb
      (.var ⟨rfl, sortInhabited_gen _⟩) (.var ⟨rfl, sortInhabited_gen _⟩) hpads
  have hadm : RcAdmissible κ (arrowPlacement a b) calPaddedIdentity := by
    refine ⟨hsh, fun k s hs Γ _ x τ j _ hx => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_of_calOneStar hs
    refine ⟨⟨0, by decide⟩, rootSite 0, .var 0, inputSite_arrow_iff.mpr rfl, rfl, ?_⟩
    match j, hx with
    | ⟨0, _⟩, hx => exact hasVar_of_hasVar_siteRay hx
    | ⟨1, _⟩, hx => exact hasVar_of_hasVar_siteRay hx
    | ⟨2, _⟩, hx =>
      exact (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm .left) x hx).elim
    | ⟨n + 3, hn⟩, _ => exact absurd hn (by simp [calArrowStar])
  have hex : ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) Fixtures.two
      calPaddedIdentity := fun v hv =>
    ⟨0, _, calCtx Fixtures.two Fixtures.two, ⟨0, by decide⟩, .var 0, rfl,
      calArrowStar_typed ha hb (.var ⟨rfl, sortInhabited_gen _⟩)
        (.var ⟨rfl, sortInhabited_gen _⟩) hpads, rfl, fun _ => v, (fun x s hx => by
          unfold calCtx at hx
          split at hx
          · cases hx
            exact hv
          · split at hx
            · cases hx
              exact hv
            · cases hx), rfl⟩
  exact ⟨hadm, hex, (arrowSequent_iff_exhaustiveAt ha hb hsh).mpr hex⟩

/-- **VDT's padded identity, in `⅋` form: its copy composites are `≃_c` and `~E`, but not `~ps`**
(calibration; ledger G1.D4; VDT report ll. 198–205: "(f⅋f)∘δ carries pad(l) twice, δ∘f once";
"The two sides are not ~ps. They are equal up to ~E and ≃_c"): the `⅋` clause of
`Fixtures.fixturePaddedIdentity`. Both composites have executions (`parPair_executions`); every two
are `≃_c`, `R_f` being functional (`copy_law`), `~E`, `f` being literally determinate
(`parPair_erasedEquivalent_iff`), and not `~ps`, `f` having a pad
(`parPair_plainSiteEquivalent_iff`): each pair, not only the composites. -/
theorem idArrowPadded_par (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.idArrowPadded
        (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
      (∃ E₂, WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
        (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
        (parTwice ρ₀ ρ₁ Fixtures.idArrowPadded) E₂) ∧
      ∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.idArrowPadded
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ Fixtures.idArrowPadded) E₂ →
        EquivC ((Location.single (rootSite 0) Fixtures.two).union
            ((Location.single (leafSite 3 .left) Fixtures.two).union
              (Location.single (leafSite 3 .right) Fixtures.two))) E₁ E₂ ∧
          LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂ := by
  have ha : calKappa Fixtures.two Fixtures.two 0 = some Fixtures.two := rfl
  have hb : calKappa Fixtures.two Fixtures.two 1 = some Fixtures.two := rfl
  obtain ⟨hadm, -, -⟩ := idArrowPadded_admissible ha hb
  have hne : ∃ k, (Fixtures.idArrowPadded k).isSome = true := ⟨0, rfl⟩
  obtain ⟨hE₁, hE₂⟩ := parPair_executions hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb
    hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i hρ₁o
  refine ⟨hE₁, hE₂, fun E₁ E₂ h₁ h₂ => ⟨?_, ?_, fun h => ?_⟩⟩
  · exact (copy_law hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb hadm.toRcShaped hne
      hρ₀i hρ₀o hρ₁i hρ₁o).mpr (functional_of_rcAdmissible ha hb hadm) E₁ E₂ h₁ h₂
  · exact (parPair_erasedEquivalent_iff ha hb hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mpr
      hadm.determinate
  · exact not_padFree_idArrowPadded
      ((parPair_plainSiteEquivalent_iff ha hb hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mp h).1

/-- **VDT's padded identity, in `×` form: its copy composites are `≃_c` and `~E`, but not `~ps`; the
first keeps the pad, and the second is pad-free** (calibration; ledger G1.D4; VDT report l. 201:
"Diag∘f keeps the pad, while DT's f×f drops it (or doubles it, if pads are kept)"; ll. 202–205):
the `×` clause of `Fixtures.fixturePaddedIdentity`, at `copyLawProduct`'s cuts and sites, with
principal unifiers. The composites and an `f × f` exist (`copyLawProduct_executions`); for every
execution `E₁` of `Diag_2 ∘ f`, every `f × f` and every execution `E₂` of `(f × f) ∘ Diag_2`:
`≃_c`, `R_f` being functional (`copy_law_product`); `~E`, `f` being literally determinate
(`prodPair_erasedEquivalent_iff`); not `~ps`, `f` having a pad (`prodPair_plainSiteEquivalent_iff`);
`E₁` keeps the pad (`padFree_of_diagOut`), and `E₂` has none (`diagIn_padFree`), which pins the
joint refinement's reading of pads. -/
theorem idArrowPadded_prod (hMGU : HMGU) :
    (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.idArrowPadded
        (diagStar (rootSite 2) (rootSite 3)) E₁) ∧
      (∃ F E₂, ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          Fixtures.idArrowPadded F ∧
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂) ∧
      ∀ E₁ F E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.idArrowPadded
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          Fixtures.idArrowPadded F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        EquivC ((Location.single (rootSite 0) Fixtures.two).union
            (Location.single (rootSite 3) (.prod Fixtures.two Fixtures.two))) E₁ E₂ ∧
          LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂ ∧ ¬ PadFree E₁ ∧ PadFree E₂ := by
  have ha : calKappa Fixtures.two Fixtures.two 0 = some Fixtures.two := rfl
  have hb : calKappa Fixtures.two Fixtures.two 1 = some Fixtures.two := rfl
  obtain ⟨hadm, -, -⟩ := idArrowPadded_admissible ha hb
  have hne : ∃ k, Occurs Fixtures.idArrowPadded k := ⟨0, rfl⟩
  obtain ⟨⟨hE₁, -⟩, ⟨F, hF⟩, hE₂ex⟩ := copyLawProduct_executions hMGU SortOracle.gen SortCode.gen
    sortInhabited_gen ha hb hadm.toRcShaped hne
  obtain ⟨⟨E₂, hE₂⟩, -⟩ := hE₂ex F hF
  refine ⟨hE₁, ⟨F, E₂, hF, hE₂⟩, fun E₁ F E₂ h₁ hF h₂ => ⟨?_, ?_, fun h => ?_, fun h => ?_, ?_⟩⟩
  · exact (copy_law_product hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb
      hadm.toRcShaped hne).mpr (functional_of_rcAdmissible ha hb hadm) E₁ F E₂ h₁ hF h₂
  · exact (prodPair_erasedEquivalent_iff SortOracle.gen SortCode.gen sortInhabited_gen ha hb
      hadm.toRcShaped hne h₁ hF h₂).mpr hadm.determinate
  · exact not_padFree_idArrowPadded ((prodPair_plainSiteEquivalent_iff SortOracle.gen SortCode.gen
      sortInhabited_gen ha hb hadm.toRcShaped hne h₁ hF h₂).mp h).1
  · exact not_padFree_idArrowPadded (padFree_of_diagOut SortOracle.gen SortCode.gen
      sortInhabited_gen ha hb hadm.toRcShaped hne h₁ h)
  · exact diagIn_padFree SortOracle.gen SortCode.gen sortInhabited_gen ha hb hadm.toRcShaped hne hF
      h₂

/-- **VDT's padded identity is an admissible, exhaustive member whose copy composites are `≃_c` and
`~E` but not `~ps`, in both forms** (calibration; ledger G1.D4; VDT report l. 25, claim 4c, and
ll. 198–205): `Fixtures.fixturePaddedIdentity`, from its four clauses: the pad
(`not_padFree_idArrowPadded`), admissibility, exhaustiveness and membership
(`idArrowPadded_admissible`), the `⅋` clause (`idArrowPadded_par`) and the `×` clause
(`idArrowPadded_prod`). -/
theorem Fixtures.fixturePaddedIdentity_holds : Fixtures.fixturePaddedIdentity :=
  ⟨not_padFree_idArrowPadded, fun _ _ _ ha hb => idArrowPadded_admissible ha hb,
    fun hMGU _ _ hρ₀i hρ₀o hρ₁i hρ₁o => idArrowPadded_par hMGU hρ₀i hρ₀o hρ₁i hρ₁o,
    idArrowPadded_prod⟩

end PaddedIdentity

/-! ## DT's `P`: no R_c shape, and no `P × P` -/

section StarP

/-- **The rays of `P`** (calibration; ledger G1.D4): `+i(x)`, then `−o(⋆)` twice. -/
theorem starP_rayRef {j p : Nat} {x : Term signature} (h : Fixtures.starP.rayRef j p = some x) :
    j = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∨
      (p = 2 ∧ x = LocalisedStellar.siteRay false (rootSite 1) unitTerm)) := by
  have e : Fixtures.starP.rayRef j p = if j = 0 then
      [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) unitTerm,
        LocalisedStellar.siteRay false (rootSite 1) unitTerm][p]? else none :=
    rayRef_ofList_listStar _ j p
  rw [e] at h
  split at h
  · refine ⟨‹_›, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
    | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
    | n + 3, h => simp at h
  · cases h

/-- **`P` has two rays at its output** (calibration; ledger G1.D4). -/
theorem starP_rayRef_output (p : Fin 2) :
    Fixtures.starP.rayRef 0 (p.val + 1) =
      some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) := by
  rw [show Fixtures.starP.rayRef 0 (p.val + 1) = _ from rayRef_ofList_listStar _ 0 (p.val + 1)]
  match p with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- **`P` is not R_c-shaped** (calibration; ledger G1.D4; DT report l. 335, "Beyond R_c shape"): an
R_c-shaped arrow has one ray at its output in each star (`arrow_ray_unique`), and `P` has two. -/
theorem not_rcShaped_starP {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some .one) : ¬ RcShaped κ (arrowPlacement a b) Fixtures.starP := fun hf =>
  absurd (arrow_ray_unique ha hf (starP_rayRef_output 0) (starP_rayRef_output 1)) (by decide)

/-- **`P` is the arrow side of the projections' cut** (calibration; ledger G1.D4): its input at
`(0, [])`, once, and its outputs at `(1, [])`, apart from the cut and from the projections' input;
the hub chains' upstream arrows need no more (`UpArrow`). -/
theorem upArrow_starP : UpArrow (6, []) (0, []) (rootSite 5) Fixtures.starP where
  rays j p x hx := by
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := starP_rayRef hx
    · exact .inl ⟨X, rfl, .var 0⟩
    · exact .inr (.inl ⟨rootSite 1, unitTerm, rfl, InTWith.plainTerm (S := genSignature)
        (V := fun _ _ => False) .unit, by decide, by decide, by decide⟩)
    · exact .inr (.inl ⟨rootSite 1, unitTerm, rfl, InTWith.plainTerm (S := genSignature)
        (V := fun _ _ => False) .unit, by decide, by decide, by decide⟩)
  input j hj := by
    match j, hj with
    | 0, _ => exact ⟨0, X, rayRef_ofList_listStar _ 0 0⟩
    | j + 1, hj => exact absurd hj (by simp [Occurs, Fixtures.starP, Fixtures.stars,
        RawConstellation.ofList])
  uniq j p p' π π' h h' := by
    obtain ⟨-, ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ := starP_rayRef h
    · obtain ⟨-, ⟨rfl, -⟩ | ⟨-, e'⟩ | ⟨-, e'⟩⟩ := starP_rayRef h'
      · rfl
      · cases (LocalisedStellar.siteRay_inj e').1
      · cases (LocalisedStellar.siteRay_inj e').1
    · cases (LocalisedStellar.siteRay_inj e).1
    · cases (LocalisedStellar.siteRay_inj e).1

/-- **There is no `P × P`** (calibration; ledger G1.D4; VDT report l. 220: "The × form is undefined
for P: the joint refinement needs one output per star"), unconditionally: a joint refinement reads
every star of its execution of `P ∘ π₁` as an arrow star, with one ray at the output and pads
besides; but `P ∘ π₁` is a hub chain (`upArrow_starP`), and the class of each of its executions
through `P`'s star, which exists, has both of `P`'s output rays free, unfrozen, so the star of that
class, a variant, has two rays at the output and no arrow shape. -/
theorem not_prodTwice_starP (F : RawConstellation signature) :
    ¬ ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
      Fixtures.starP F := by
  rintro ⟨G₁, -, hG₁, -, hJR, -⟩
  let H := upChain (a := 0) upArrow_starP ⟨0, rfl⟩ (by decide) (by decide) (by decide)
    plainTerm_pairXY (.var 0)
  obtain ⟨rep, hcs, -, hcov, hvar⟩ := hG₁
  have hθ : ∃ θ, H.C.ChainSolves θ (H.key (2 * 0 + 1)) :=
    H.exists_chainSolves_key (upCut_isSome_arrow (j := 0) rfl)
      (show H.C.slot (2 * 0 + 1) = 0 from rfl)
      (α := Term.var) (β := fun _ => X) fun p t q u hR hL => by
        have hR' := upChain_rPort_arrow.mp hR
        obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
        obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ := starP_rayRef hR'
        · rw [(LocalisedStellar.siteRay_inj e).2.2]
          rfl
        · cases (LocalisedStellar.siteRay_inj e).1
        · cases (LocalisedStellar.siteRay_inj e).1
  obtain ⟨o, l, hl⟩ := H.exists_occurrence_of_key hcs hcov (upCut_isSome_arrow (j := 0) rfl)
    (show H.C.slot (2 * 0 + 1) = 0 from rfl) hθ
  obtain ⟨u, hu⟩ := hvar o
  have hsat := (hcs o).2
  have hcut : ¬ cutSites (.negAtom 0) (6, []) (0, []) (rootSite 1) := fun hc =>
    hc.elim (show rootSite 1 ≠ rootSite 6 by decide) (show rootSite 1 ≠ rootSite 0 by decide)
  -- the output star has a ray `−o(⋆)` for each of `P`'s outputs, at distinct positions
  have hout : ∀ p : Fin 2, ∃ j,
      ((rep o).freePortAt u (cutSites (.negAtom 0) (6, []) (0, [])) j).2.val = p.val + 1 ∧
      ((rep o).outputStar u (cutSites (.negAtom 0) (6, []) (0, []))).2 j =
        LocalisedStellar.siteRay false (rootSite 1) unitTerm := by
    intro p
    have hr : (projCut 0 false Fixtures.starP).rayRef ((rep o).map.vertex l.v₀) (p.val + 1) =
        some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) := by
      rw [hl]
      exact (upCut_rayRef_arrow 0 (p.val + 1)).trans (starP_rayRef_output p)
    obtain ⟨i, hi, hix⟩ := (rep o).exists_port_of_rayRef l.v₀ hr
    have hq : (⟨l.v₀, i⟩ : (rep o).Port) ∈ (rep o).freePorts := by
      refine (l.mem_freePorts_iff hsat).mpr (.inl ⟨rfl, fun t ht => ?_⟩)
      rw [hl] at ht
      have ht' := upChain_rPort_arrow.mp ht
      rw [hi, starP_rayRef_output p] at ht'
      cases (LocalisedStellar.siteRay_inj (Option.some.inj ht')).1
    obtain ⟨j, hj⟩ := (rep o).exists_freePortAt u (cutSites (.negAtom 0) (6, []) (0, [])) hq
    refine ⟨j, by rw [hj]; exact hi, ?_⟩
    rw [LinkDiagram.outputStar_apply, hj, LinkDiagram.outputRay_eq]
    dsimp only
    rw [hix, LocalisedStellar.subst_siteRay, subst_unitTerm]
    exact freezeRay_siteRay hcut (InTWith.plainTerm (S := genSignature) (V := fun _ _ => False)
      .unit)
  obtain ⟨j₁, hj₁, hr₁⟩ := hout 0
  obtain ⟨j₂, hj₂, hr₂⟩ := hout 1
  have hne : j₁ ≠ j₂ := fun e => by
    rw [e, hj₂] at hj₁
    cases hj₁
  obtain ⟨π, t, p₀, q₀, hp₀, -, hplain⟩ := hJR o
  obtain ⟨e, ν, hν⟩ := hu.symm
  have hray : ∀ {j}, ((rep o).outputStar u (cutSites (.negAtom 0) (6, []) (0, []))).2 j =
      LocalisedStellar.siteRay false (rootSite 1) unitTerm →
      (G₁.starAt o).2 (e.forward j) =
        LocalisedStellar.siteRay false (rootSite 1) (Term.rename ν.forward unitTerm) := fun h => by
    rw [← hν, h, LocalisedStellar.rename_siteRay]
  have hnp : ∀ {j}, ((rep o).outputStar u (cutSites (.negAtom 0) (6, []) (0, []))).2 j =
      LocalisedStellar.siteRay false (rootSite 1) unitTerm → e.forward j ≠ p₀ := fun h e' => by
    have h' := hray h
    rw [e', hp₀] at h'
    cases (LocalisedStellar.siteRay_inj h').1
  have hinj : e.forward j₁ ≠ e.forward j₂ := fun h' => hne (by
    have := congrArg e.backward h'
    rwa [e.leftInv, e.leftInv] at this)
  rcases Decidable.em (e.forward j₁ = q₀) with h₁ | h₁
  · have hpl := hplain (e.forward j₂) (hnp hr₂) (fun h₂ => hinj (h₁.trans h₂.symm))
    rw [hray hr₂] at hpl
    exact LocalisedStellar.siteRay_not_plain hpl
  · have hpl := hplain (e.forward j₁) (hnp hr₁) h₁
    rw [hray hr₁] at hpl
    exact LocalisedStellar.siteRay_not_plain hpl

/-- **`P` is typed with finite support at `{i : 1, o : 1}`** (calibration; ledger G1.D4): `x : 1`
at the input and `⋆` at the outputs. -/
theorem universeOne_starP :
    UniverseOne (Fixtures.locIO (S := genSignature) .one .one) Fixtures.starP := by
  refine ⟨fun k s hs => ?_, 1, fun i hi => ?_⟩
  · match k, hs with
    | 0, hs =>
      have e : Fixtures.starP 0 = some (listStar [LocalisedStellar.siteRay true (rootSite 0) X,
          LocalisedStellar.siteRay false (rootSite 1) unitTerm,
          LocalisedStellar.siteRay false (rootSite 1) unitTerm]) := rfl
      obtain rfl := Option.some.inj (e.symm.trans hs)
      refine ⟨fun n => if n = 0 then some .one else none, fun i => ?_⟩
      match i with
      | ⟨0, _⟩ => exact .inl ⟨true, rootSite 0, X, rfl, .inl rfl,
          .inl ⟨.one, union_single_sortAt_left, .var ⟨rfl, sortInhabited_gen _⟩⟩⟩
      | ⟨1, _⟩ => exact .inl ⟨false, rootSite 1, unitTerm, rfl, .inr rfl,
          .inl ⟨.one, union_single_sortAt_right (by decide), .unit⟩⟩
      | ⟨2, _⟩ => exact .inl ⟨false, rootSite 1, unitTerm, rfl, .inr rfl,
          .inl ⟨.one, union_single_sortAt_right (by decide), .unit⟩⟩
    | k + 1, hs => simp [Fixtures.starP, Fixtures.stars, RawConstellation.ofList] at hs
  · match i, hi with
    | 0, _ => exact Nat.zero_lt_one
    | i + 1, hi => simp [Fixtures.starP, Fixtures.stars, RawConstellation.ofList] at hi

/-- **`P` fails H3_c against `[−i(⋆)] ⊎ ε`, at every location** (calibration; ledger G1.D4; VDT
report l. 219: "Against [−i(⋆)]⊎ε, the consumer's ray has two partners, so H3_c fails"),
independently of `HMGU`: the consumer's ray `+o(w)` faces both of `P`'s rays `−o(⋆)` in its one
star, whose payloads unify, against H3_c's (iii). -/
theorem not_h3c_starP (L : Location genSignature) :
    ¬ H3c L Fixtures.starP Fixtures.pointDiscardTest := by
  intro h
  have hX : (pairUnion Fixtures.starP Fixtures.pointDiscardTest).rayRef 3 0 =
      some (LocalisedStellar.siteRay true (rootSite 1) X) := rfl
  have h₁ : (pairUnion Fixtures.starP Fixtures.pointDiscardTest).rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) := rfl
  have h₂ : (pairUnion Fixtures.starP Fixtures.pointDiscardTest).rayRef 0 2 =
      some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) := rfl
  have hd : DualC L (LocalisedStellar.siteRay true (rootSite 1) X)
      (LocalisedStellar.siteRay false (rootSite 1) unitTerm) :=
    ⟨true, rootSite 1, X, unitTerm, rfl, rfl, .var 0,
      InTWith.plainTerm (S := genSignature) (V := fun _ _ => False) .unit,
      .inr ⟨fun _ => unitTerm, Term.var, (subst_unitTerm Term.var).symm⟩⟩
  exact absurd (h.oneRayPerStar 3 0 0 1 2 ⟨_, _, hX, h₁, hd⟩ ⟨_, _, hX, h₂, hd⟩) (by decide)

/-- **`P` fails `P_sh` against `[−i(⋆)] ⊎ ε`** (calibration; ledger G1.D4): the pole needs H3_c. -/
theorem not_psh_starP :
    ¬ PSh (Fixtures.locIO (S := genSignature) .one .one) Fixtures.starP Fixtures.pointDiscardTest :=
  fun h => not_h3c_starP _ h.1.core.h3c

/-- **The point `[−i(⋆)]` is a member of `⟦1⟧`** (calibration; ledger G1.D4): a basis point is in
the biorthogonal of the basis, by the polar Galois connection (`polarGalois_holds`). -/
theorem point_caseType_one :
    caseType (S := genSignature) .one (rootSite 0) (point (rootSite 0) unitTerm) := by
  have hG := polarGalois_holds genSignature (Location.single (rootSite 0) .one)
  have hA : ∀ M, basisPoints genSignature .one (rootSite 0) M →
      MemberUniverse (Location.single (S := genSignature) (rootSite 0) .one) M := by
    rintro _ ⟨v, hv, rfl⟩
    exact universeOne_point (isValue_iff_inT_none.mp hv)
  exact (hG.2.2.1 _ _ hA fun T hT => hG.1 _ T hT).mpr (fun T hT => hT) _
    ⟨unitTerm, .unit, rfl⟩

/-- **`[−i(⋆)] ⊎ ε` is a sequent test of `⊢ 1^⊥, 1`** (calibration; ledger G1.D4; VDT report
l. 219): a point of `⟦1⟧` and the co-point `ε` (`discardStar_coPoints`), in B18's shape
(`arrowSequentTests_holds`). -/
theorem placedTestsC_pointDiscardTest {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some .one) (hb : κ b = some .one) :
    placedTestsC κ (arrowPlacement a b) Fixtures.pointDiscardTest :=
  (arrowSequentTests_holds genSignature κ a b .one .one (fun _ => sortInhabited_gen _) ha hb
    _).mpr ⟨_, _, point_caseType_one, discardStar_coPoints (sortInhabited_gen _), rfl⟩

/-- **`P` is no member of `⊢ 1^⊥, 1`** (calibration; ledger G1.D4; DT report l. 83, "It ... is not
a member"): it fails the sequent test `[−i(⋆)] ⊎ ε` by H3_c (`not_h3c_starP`). -/
theorem not_arrowSequent_starP {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some .one) (hb : κ b = some .one) : ¬ arrowSequent κ a b Fixtures.starP :=
  fun h => not_h3c_starP _ (h.2 _ (placedTestsC_pointDiscardTest ha hb)).1.core.h3c

end StarP

/-! ## `P`'s cut unions, classified: a centre and two legs

`P`'s two `−o(⋆)` rays sit at one boundary site, so `δ_1 ∘ P` and `ε_1 ∘ P` are no site chains (the
review of #493, §4: "do not apply the unique-port SiteChain theorem unchanged to P"). Their
diagrams, and those of `(P ⅋ P) ∘ δ_1`, are classified here directly, by connectedness, static
saturation and ray injectivity, the repeated wire and hub occurrences included: each union links a
centre at two ports to a wire, and each wire to an end (`Spider`); every saturated diagram is the
five vertices and four links of one frame (`Spider.frame`), and any two are isomorphic
(`Spider.isoRel`). -/

section Spider

/-- **The links of a centre with two legs** (support; ledger S0.exec): the centre `c` at its port
`p₁` to the wire `w₁` at `0`, at `p₂` to the wire `w₂` at `0`, and each wire at `1` to its end, `h₁`
or `h₂`, at `0`. -/
def SpiderLink (c w₁ w₂ h₁ h₂ p₁ p₂ k p k' p' : Nat) : Prop :=
  (k = c ∧ p = p₁ ∧ k' = w₁ ∧ p' = 0) ∨ (k = c ∧ p = p₂ ∧ k' = w₂ ∧ p' = 0) ∨
    (k = w₁ ∧ p = 1 ∧ k' = h₁ ∧ p' = 0) ∨ (k = w₂ ∧ p = 1 ∧ k' = h₂ ∧ p' = 0)

/-- **A centre with two legs** (support; ledger S0.exec): the links of `U` under `D` are exactly
`SpiderLink`'s, each present, the stars of `U` are the centre, the wires and the ends, the roles'
stars are apart, two legs with one wire have one end, and the centre's two ports differ. `δ_1 ∘ P`
and `ε_1 ∘ P` are such, with one wire and one hub star used by both legs; `(P ⅋ P) ∘ δ_1` too, with
two. -/
structure Spider (U : RawConstellation signature) (c w₁ w₂ h₁ h₂ p₁ p₂ : Nat) : Prop where
  /-- Every link is one of the spider's, in one orientation. -/
  links : ∀ d : LinkEdge U DualD,
    SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ d.source d.left.index.val d.target d.right.index.val ∨
      SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ d.target d.right.index.val d.source d.left.index.val
  /-- The first leg's link at the centre. -/
  link₁ : ∃ d : LinkEdge U DualD, d.source = c ∧ d.left.index.val = p₁ ∧ d.target = w₁ ∧
    d.right.index.val = 0
  /-- The second leg's link at the centre. -/
  link₂ : ∃ d : LinkEdge U DualD, d.source = c ∧ d.left.index.val = p₂ ∧ d.target = w₂ ∧
    d.right.index.val = 0
  /-- The first leg's link at its end. -/
  link₃ : ∃ d : LinkEdge U DualD, d.source = w₁ ∧ d.left.index.val = 1 ∧ d.target = h₁ ∧
    d.right.index.val = 0
  /-- The second leg's link at its end. -/
  link₄ : ∃ d : LinkEdge U DualD, d.source = w₂ ∧ d.left.index.val = 1 ∧ d.target = h₂ ∧
    d.right.index.val = 0
  /-- The stars of `U`. -/
  occurs : ∀ k, Occurs U k → k = c ∨ k = w₁ ∨ k = w₂ ∨ k = h₁ ∨ k = h₂
  /-- The centre's two ports differ. -/
  ports : p₁ ≠ p₂
  /-- The roles' stars are apart. -/
  apart : c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ h₁ ∧ c ≠ h₂ ∧ w₁ ≠ h₁ ∧ w₁ ≠ h₂ ∧ w₂ ≠ h₁ ∧ w₂ ≠ h₂
  /-- Two legs with one wire have one end. -/
  legs : w₁ = w₂ → h₁ = h₂

/-- **Edge `e` links port `p` of `v` to port `p'` of `v'`** (support; ledger S0.exec), in one
orientation. -/
def LinkDiagram.EdgeAt {X : RawConstellation signature} {R : LinkRelation} (δ : LinkDiagram X R)
    (e : Fin δ.graph.edgeCount) (v : Fin δ.graph.vertexCount) (p : Nat)
    (v' : Fin δ.graph.vertexCount) (p' : Nat) : Prop :=
  ∃ b, δ.map.endPort e b = ⟨v, p⟩ ∧ δ.map.endPort e (!b) = ⟨v', p'⟩

theorem rayPort_eq_mk {g : FiniteMultigraph} {r : RayPort g} {v : Fin g.vertexCount} {p : Nat}
    (h₁ : r.vertex = v) (h₂ : r.position = p) : r = ⟨v, p⟩ := by
  cases r
  cases h₁
  cases h₂
  rfl

variable {U : RawConstellation signature} {c w₁ w₂ h₁ h₂ p₁ p₂ : Nat}

/-- **The two ends of an edge of a spider's diagram** (support; ledger S0.exec): stars and positions
as `SpiderLink` says, in one orientation or the other. -/
theorem Spider.ends (hS : Spider U c w₁ w₂ h₁ h₂ p₁ p₂) (δ : LinkDiagram U DualD)
    (e : Fin δ.graph.edgeCount) (b : Bool) :
    SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ (δ.map.vertex (δ.map.endPort e b).vertex)
        (δ.map.endPort e b).position (δ.map.vertex (δ.map.endPort e (!b)).vertex)
        (δ.map.endPort e (!b)).position ∨
      SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ (δ.map.vertex (δ.map.endPort e (!b)).vertex)
        (δ.map.endPort e (!b)).position (δ.map.vertex (δ.map.endPort e b).vertex)
        (δ.map.endPort e b).position := by
  have hs := δ.map.preservesSource e
  have ht := δ.map.preservesTarget e
  have h := hS.links (δ.map.edge e)
  cases b
  · show SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ (δ.map.vertex (δ.graph.source e))
        (δ.map.edge e).left.index.val (δ.map.vertex (δ.graph.target e))
        (δ.map.edge e).right.index.val ∨
      SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ (δ.map.vertex (δ.graph.target e))
        (δ.map.edge e).right.index.val (δ.map.vertex (δ.graph.source e))
        (δ.map.edge e).left.index.val
    rw [← hs, ← ht]
    exact h
  · show SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ (δ.map.vertex (δ.graph.target e))
        (δ.map.edge e).right.index.val (δ.map.vertex (δ.graph.source e))
        (δ.map.edge e).left.index.val ∨
      SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ (δ.map.vertex (δ.graph.source e))
        (δ.map.edge e).left.index.val (δ.map.vertex (δ.graph.target e))
        (δ.map.edge e).right.index.val
    rw [← hs, ← ht]
    exact h.symm

/-- **The other end of a centre's link** (support; ledger S0.exec): a leg's wire, at `0`. -/
theorem spiderLink_centre {c w₁ w₂ h₁ h₂ p₁ p₂ k p k' p' : Nat}
    (hap : c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ h₁ ∧ c ≠ h₂ ∧ w₁ ≠ h₁ ∧ w₁ ≠ h₂ ∧ w₂ ≠ h₁ ∧ w₂ ≠ h₂)
    (hpp : p₁ ≠ p₂)
    (h : SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ k p k' p' ∨ SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ k' p' k p)
    (hk : k = c) : (p = p₁ ∧ k' = w₁ ∧ p' = 0) ∨ (p = p₂ ∧ k' = w₂ ∧ p' = 0) := by
  unfold SpiderLink at h
  omega

/-- **The other end of a wire's link** (support; ledger S0.exec): at `0` the centre, at `1` its
leg's end, at `0`. -/
theorem spiderLink_wire {c w₁ w₂ h₁ h₂ p₁ p₂ k p k' p' : Nat}
    (hap : c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ h₁ ∧ c ≠ h₂ ∧ w₁ ≠ h₁ ∧ w₁ ≠ h₂ ∧ w₂ ≠ h₁ ∧ w₂ ≠ h₂)
    (hlegs : w₁ = w₂ → h₁ = h₂)
    (h : SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ k p k' p' ∨ SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ k' p' k p)
    (hk : k = w₁ ∨ k = w₂) : (p = 0 ∧ k' = c) ∨
      (p = 1 ∧ (k = w₁ → k' = h₁) ∧ (k = w₂ → k' = h₂) ∧ p' = 0) := by
  unfold SpiderLink at h
  omega

/-- **The other end of an end's link** (support; ledger S0.exec): a wire, at `1`. -/
theorem spiderLink_end {c w₁ w₂ h₁ h₂ p₁ p₂ k p k' p' : Nat}
    (hap : c ≠ w₁ ∧ c ≠ w₂ ∧ c ≠ h₁ ∧ c ≠ h₂ ∧ w₁ ≠ h₁ ∧ w₁ ≠ h₂ ∧ w₂ ≠ h₁ ∧ w₂ ≠ h₂)
    (h : SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ k p k' p' ∨ SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ k' p' k p)
    (hk : k = h₁ ∨ k = h₂) : p = 0 ∧ (k' = w₁ ∨ k' = w₂) := by
  unfold SpiderLink at h
  omega

/-- **Every saturated diagram of a spider is one frame** (support; ledger S0.exec): a centre `vc`,
the wires `u₁`, `u₂` at its ports `p₁`, `p₂`, and the ends `x₁`, `x₂` at the wires' ports `1`, by
four edges; nothing else, and all five apart. By saturation each role's linkable port ends an edge,
whose other end `SpiderLink` fixes; ray injectivity makes the edge at a port unique; the five
vertices are closed under the edges, so by connectedness they are all. -/
theorem Spider.frame (hS : Spider U c w₁ w₂ h₁ h₂ p₁ p₂) {δ : LinkDiagram U DualD}
    (hsat : δ.Saturated) :
    ∃ (vc u₁ u₂ x₁ x₂ : Fin δ.graph.vertexCount) (ε₁ ε₂ ε₃ ε₄ : Fin δ.graph.edgeCount),
      δ.map.vertex vc = c ∧ δ.map.vertex u₁ = w₁ ∧ δ.map.vertex u₂ = w₂ ∧
      δ.map.vertex x₁ = h₁ ∧ δ.map.vertex x₂ = h₂ ∧
      δ.EdgeAt ε₁ vc p₁ u₁ 0 ∧ δ.EdgeAt ε₂ vc p₂ u₂ 0 ∧ δ.EdgeAt ε₃ u₁ 1 x₁ 0 ∧
      δ.EdgeAt ε₄ u₂ 1 x₂ 0 ∧
      (∀ v, v = vc ∨ v = u₁ ∨ v = u₂ ∨ v = x₁ ∨ v = x₂) ∧
      (∀ e, e = ε₁ ∨ e = ε₂ ∨ e = ε₃ ∨ e = ε₄) ∧
      (vc ≠ u₁ ∧ vc ≠ u₂ ∧ vc ≠ x₁ ∧ vc ≠ x₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ x₁ ∧ u₁ ≠ x₂ ∧ u₂ ≠ x₁ ∧
        u₂ ≠ x₂ ∧ x₁ ≠ x₂) ∧
      (ε₁ ≠ ε₂ ∧ ε₁ ≠ ε₃ ∧ ε₁ ≠ ε₄ ∧ ε₂ ≠ ε₃ ∧ ε₂ ≠ ε₄ ∧ ε₃ ≠ ε₄) := by
  have hap := hS.apart
  obtain ⟨hcw₁, hcw₂, hch₁, hch₂, hwh₁₁, hwh₁₂, hwh₂₁, hwh₂₂⟩ := hS.apart
  have hlegs := hS.legs
  have hpp := hS.ports
  obtain ⟨d₁, hd₁s, hd₁l, hd₁t, hd₁r⟩ := hS.link₁
  obtain ⟨d₂, hd₂s, hd₂l, hd₂t, hd₂r⟩ := hS.link₂
  obtain ⟨d₃, hd₃s, hd₃l, hd₃t, hd₃r⟩ := hS.link₃
  obtain ⟨d₄, hd₄s, hd₄l, hd₄t, hd₄r⟩ := hS.link₄
  -- saturation at each role's linkable ports
  have sat : ∀ (v : Fin δ.graph.vertexCount) (p : Nat) (d : LinkEdge U DualD) (out : Bool),
      cond out d.source d.target = δ.map.vertex v →
      cond out d.left.index.val d.right.index.val = p →
      ∃ e b, δ.map.endPort e b = ⟨v, p⟩ := fun v p d out h₁ h₂ => by
    obtain ⟨e, b, he⟩ := hsat ⟨v, p⟩ ⟨out, d, h₁, h₂⟩
    exact ⟨e, b, he⟩
  -- the other end of an edge, by `SpiderLink`
  have other : ∀ e b v p, δ.map.endPort e b = ⟨v, p⟩ →
      SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ (δ.map.vertex v) p
          (δ.map.vertex (δ.map.endPort e (!b)).vertex) (δ.map.endPort e (!b)).position ∨
        SpiderLink c w₁ w₂ h₁ h₂ p₁ p₂ (δ.map.vertex (δ.map.endPort e (!b)).vertex)
          (δ.map.endPort e (!b)).position (δ.map.vertex v) p := fun e b v p hb => by
    have h := hS.ends δ e b
    rw [hb] at h
    exact h
  -- a centre
  have centre : ∃ vc, δ.map.vertex vc = c := by
    obtain ⟨v₀⟩ : Nonempty (Fin δ.graph.vertexCount) := ⟨⟨0, δ.connected.1⟩⟩
    have toC : ∀ v, (δ.map.vertex v = w₁ ∨ δ.map.vertex v = w₂) →
        ∃ vc, δ.map.vertex vc = c := fun v hv => by
      obtain ⟨e, b, hb⟩ : ∃ e b, δ.map.endPort e b = ⟨v, 0⟩ := by
        rcases hv with hv | hv
        · exact sat v 0 d₁ false (hd₁t.trans hv.symm) hd₁r
        · exact sat v 0 d₂ false (hd₂t.trans hv.symm) hd₂r
      rcases spiderLink_wire hap hlegs (other e b v 0 hb) hv with ⟨-, h⟩ | ⟨h, -⟩
      · exact ⟨_, h⟩
      · exact absurd h (by decide)
    rcases hS.occurs _ (δ.map.vertexDefined v₀) with h | h | h | h | h
    · exact ⟨v₀, h⟩
    · exact toC v₀ (.inl h)
    · exact toC v₀ (.inr h)
    all_goals
      obtain ⟨e, b, hb⟩ : ∃ e b, δ.map.endPort e b = ⟨v₀, 0⟩ := by
        first
          | exact sat v₀ 0 d₃ false (hd₃t.trans h.symm) hd₃r
          | exact sat v₀ 0 d₄ false (hd₄t.trans h.symm) hd₄r
      exact toC _ (spiderLink_end hap (other e b v₀ 0 hb) (by omega)).2
  obtain ⟨vc, hvc⟩ := centre
  -- the four edges and the four other vertices
  obtain ⟨ε₁, b₁, hb₁⟩ := sat vc p₁ d₁ true (hd₁s.trans hvc.symm) hd₁l
  have hu₁ : δ.map.vertex (δ.map.endPort ε₁ (!b₁)).vertex = w₁ ∧
      (δ.map.endPort ε₁ (!b₁)).position = 0 := by
    rcases spiderLink_centre hap hpp (other ε₁ b₁ vc p₁ hb₁) hvc with ⟨-, h, h'⟩ | ⟨h, -⟩
    · exact ⟨h, h'⟩
    · exact absurd h hpp
  obtain ⟨ε₂, b₂, hb₂⟩ := sat vc p₂ d₂ true (hd₂s.trans hvc.symm) hd₂l
  have hu₂ : δ.map.vertex (δ.map.endPort ε₂ (!b₂)).vertex = w₂ ∧
      (δ.map.endPort ε₂ (!b₂)).position = 0 := by
    rcases spiderLink_centre hap hpp (other ε₂ b₂ vc p₂ hb₂) hvc with ⟨h, -⟩ | ⟨-, h, h'⟩
    · exact absurd h.symm hpp
    · exact ⟨h, h'⟩
  let u₁ := (δ.map.endPort ε₁ (!b₁)).vertex
  let u₂ := (δ.map.endPort ε₂ (!b₂)).vertex
  have hb₁' : δ.map.endPort ε₁ (!b₁) = ⟨u₁, 0⟩ := rayPort_eq_mk rfl hu₁.2
  have hb₂' : δ.map.endPort ε₂ (!b₂) = ⟨u₂, 0⟩ := rayPort_eq_mk rfl hu₂.2
  obtain ⟨ε₃, b₃, hb₃⟩ := sat u₁ 1 d₃ true (hd₃s.trans hu₁.1.symm) hd₃l
  have hx₁ : δ.map.vertex (δ.map.endPort ε₃ (!b₃)).vertex = h₁ ∧
      (δ.map.endPort ε₃ (!b₃)).position = 0 := by
    rcases spiderLink_wire hap hlegs (other ε₃ b₃ u₁ 1 hb₃) (.inl hu₁.1) with ⟨h, -⟩ |
        ⟨-, h, -, h'⟩
    · exact absurd h (by decide)
    · exact ⟨h hu₁.1, h'⟩
  obtain ⟨ε₄, b₄, hb₄⟩ := sat u₂ 1 d₄ true (hd₄s.trans hu₂.1.symm) hd₄l
  have hx₂ : δ.map.vertex (δ.map.endPort ε₄ (!b₄)).vertex = h₂ ∧
      (δ.map.endPort ε₄ (!b₄)).position = 0 := by
    rcases spiderLink_wire hap hlegs (other ε₄ b₄ u₂ 1 hb₄) (.inr hu₂.1) with ⟨h, -⟩ |
        ⟨-, -, h, h'⟩
    · exact absurd h (by decide)
    · exact ⟨h hu₂.1, h'⟩
  let x₁ := (δ.map.endPort ε₃ (!b₃)).vertex
  let x₂ := (δ.map.endPort ε₄ (!b₄)).vertex
  have hb₃' : δ.map.endPort ε₃ (!b₃) = ⟨x₁, 0⟩ := rayPort_eq_mk rfl hx₁.2
  have hb₄' : δ.map.endPort ε₄ (!b₄) = ⟨x₂, 0⟩ := rayPort_eq_mk rfl hx₂.2
  -- an edge at a port of a role is that role's edge
  have uniq : ∀ e b f c (r : RayPort δ.graph), δ.map.endPort e b = r → δ.map.endPort f c = r →
      e = f ∧ b = c := fun e b f c r h h' => δ.rayInjective e f b c (h.trans h'.symm)
  have hbb : ∀ b : Bool, (!(!b)) = b := fun b => by cases b <;> rfl
  -- distinct vertices
  have hvu₁ : vc ≠ u₁ := fun h => hcw₁ (hvc.symm.trans ((congrArg _ h).trans hu₁.1))
  have hvu₂ : vc ≠ u₂ := fun h => hcw₂ (hvc.symm.trans ((congrArg _ h).trans hu₂.1))
  have hvx₁ : vc ≠ x₁ := fun h => hch₁ (hvc.symm.trans ((congrArg _ h).trans hx₁.1))
  have hvx₂ : vc ≠ x₂ := fun h => hch₂ (hvc.symm.trans ((congrArg _ h).trans hx₂.1))
  have hu₁x₁ : u₁ ≠ x₁ := fun h => hwh₁₁ (hu₁.1.symm.trans ((congrArg _ h).trans hx₁.1))
  have hu₁x₂ : u₁ ≠ x₂ := fun h => hwh₁₂ (hu₁.1.symm.trans ((congrArg _ h).trans hx₂.1))
  have hu₂x₁ : u₂ ≠ x₁ := fun h => hwh₂₁ (hu₂.1.symm.trans ((congrArg _ h).trans hx₁.1))
  have hu₂x₂ : u₂ ≠ x₂ := fun h => hwh₂₂ (hu₂.1.symm.trans ((congrArg _ h).trans hx₂.1))
  have hu₁u₂ : u₁ ≠ u₂ := fun h => by
    obtain ⟨rfl, hbb'⟩ := uniq ε₁ (!b₁) ε₂ (!b₂) _ hb₁' (by rw [hb₂', ← h])
    have hb : b₁ = b₂ := by rw [← hbb b₁, hbb', hbb]
    rw [hb, hb₂] at hb₁
    exact hpp (congrArg RayPort.position hb₁).symm
  have hx₁x₂ : x₁ ≠ x₂ := fun h => by
    obtain ⟨rfl, hbb'⟩ := uniq ε₃ (!b₃) ε₄ (!b₄) _ hb₃' (by rw [hb₄', ← h])
    have hb : b₃ = b₄ := by rw [← hbb b₃, hbb', hbb]
    rw [hb, hb₄] at hb₃
    exact hu₁u₂ (congrArg RayPort.vertex hb₃).symm
  -- the five vertices are closed under the edges, which are the four
  let Sv : Fin δ.graph.vertexCount → Prop := fun v => v = vc ∨ v = u₁ ∨ v = u₂ ∨ v = x₁ ∨ v = x₂
  have closed : ∀ e b, Sv (δ.map.endPort e b).vertex →
      (e = ε₁ ∨ e = ε₂ ∨ e = ε₃ ∨ e = ε₄) ∧ Sv (δ.map.endPort e (!b)).vertex := by
    intro e b hv
    have hr : δ.map.endPort e b =
        ⟨(δ.map.endPort e b).vertex, (δ.map.endPort e b).position⟩ := rfl
    have o := other e b _ _ hr
    rcases hv with hv | hv | hv | hv | hv
    · have hk : δ.map.vertex (δ.map.endPort e b).vertex = c := by rw [hv]; exact hvc
      rcases (show (δ.map.endPort e b).position = p₁ ∨ (δ.map.endPort e b).position = p₂ by
          rcases spiderLink_centre hap hpp o hk with ⟨h, -⟩ | ⟨h, -⟩
          · exact .inl h
          · exact .inr h) with hp | hp
      · obtain ⟨rfl, rfl⟩ := uniq e b ε₁ b₁ _ (rayPort_eq_mk hv hp) hb₁
        exact ⟨.inl rfl, by rw [hb₁']; exact .inr (.inl rfl)⟩
      · obtain ⟨rfl, rfl⟩ := uniq e b ε₂ b₂ _ (rayPort_eq_mk hv hp) hb₂
        exact ⟨.inr (.inl rfl), by rw [hb₂']; exact .inr (.inr (.inl rfl))⟩
    · have hk : δ.map.vertex (δ.map.endPort e b).vertex = w₁ := by rw [hv]; exact hu₁.1
      rcases (show (δ.map.endPort e b).position = 0 ∨ (δ.map.endPort e b).position = 1 by
          rcases spiderLink_wire hap hlegs o (by omega) with ⟨h, -⟩ | ⟨h, -⟩
          · exact .inl h
          · exact .inr h) with hp | hp
      · obtain ⟨rfl, rfl⟩ := uniq e b ε₁ (!b₁) _ (rayPort_eq_mk hv hp) hb₁'
        refine ⟨.inl rfl, ?_⟩
        rw [hbb, hb₁]
        exact .inl rfl
      · obtain ⟨rfl, rfl⟩ := uniq e b ε₃ b₃ _ (rayPort_eq_mk hv hp) hb₃
        exact ⟨.inr (.inr (.inl rfl)), by rw [hb₃']; exact .inr (.inr (.inr (.inl rfl)))⟩
    · have hk : δ.map.vertex (δ.map.endPort e b).vertex = w₂ := by rw [hv]; exact hu₂.1
      rcases (show (δ.map.endPort e b).position = 0 ∨ (δ.map.endPort e b).position = 1 by
          rcases spiderLink_wire hap hlegs o (by omega) with ⟨h, -⟩ | ⟨h, -⟩
          · exact .inl h
          · exact .inr h) with hp | hp
      · obtain ⟨rfl, rfl⟩ := uniq e b ε₂ (!b₂) _ (rayPort_eq_mk hv hp) hb₂'
        refine ⟨.inr (.inl rfl), ?_⟩
        rw [hbb, hb₂]
        exact .inl rfl
      · obtain ⟨rfl, rfl⟩ := uniq e b ε₄ b₄ _ (rayPort_eq_mk hv hp) hb₄
        exact ⟨.inr (.inr (.inr rfl)), by rw [hb₄']; exact .inr (.inr (.inr (.inr rfl)))⟩
    · have hk : δ.map.vertex (δ.map.endPort e b).vertex = h₁ := by rw [hv]; exact hx₁.1
      have hp : (δ.map.endPort e b).position = 0 := (spiderLink_end hap o (by omega)).1
      obtain ⟨rfl, rfl⟩ := uniq e b ε₃ (!b₃) _ (rayPort_eq_mk hv hp) hb₃'
      refine ⟨.inr (.inr (.inl rfl)), ?_⟩
      rw [hbb, hb₃]
      exact .inr (.inl rfl)
    · have hk : δ.map.vertex (δ.map.endPort e b).vertex = h₂ := by rw [hv]; exact hx₂.1
      have hp : (δ.map.endPort e b).position = 0 := (spiderLink_end hap o (by omega)).1
      obtain ⟨rfl, rfl⟩ := uniq e b ε₄ (!b₄) _ (rayPort_eq_mk hv hp) hb₄'
      refine ⟨.inr (.inr (.inr rfl)), ?_⟩
      rw [hbb, hb₄]
      exact .inr (.inr (.inl rfl))
  have walk : ∀ {a a' : Fin δ.graph.vertexCount}, FiniteMultigraph.Walk δ.graph a a' → Sv a →
      Sv a' := by
    intro a a' hw
    induction hw with
    | refl _ => exact id
    | step e hadj _ ih =>
        intro ha
        refine ih ?_
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (closed e false ha).2
        · exact (closed e true ha).2
  have hall : ∀ v, Sv v := fun v => walk (δ.connected.2 vc v) (.inl rfl)
  have hedges : ∀ e, e = ε₁ ∨ e = ε₂ ∨ e = ε₃ ∨ e = ε₄ := fun e =>
    (closed e false (hall _)).1
  -- distinct edges, by their ends
  have hε : ∀ {e f : Fin δ.graph.edgeCount} {b : Bool} {r : RayPort δ.graph}, e = f →
      δ.map.endPort e b = r → δ.map.endPort f b = r := fun h hr => h ▸ hr
  have endsOf : ∀ {e : Fin δ.graph.edgeCount} {v v' : Fin δ.graph.vertexCount} {p p' : Nat},
      δ.EdgeAt e v p v' p' → ∀ b, (δ.map.endPort e b).vertex = v ∨
        (δ.map.endPort e b).vertex = v' := fun ⟨b', h, h'⟩ b => by
    by_cases hb : b = b'
    · rw [hb, h]
      exact .inl rfl
    · have : b = !b' := by
        revert hb
        cases b <;> cases b' <;> decide
      rw [this, h']
      exact .inr rfl
  have E₁ : δ.EdgeAt ε₁ vc p₁ u₁ 0 := ⟨b₁, hb₁, hb₁'⟩
  have E₂ : δ.EdgeAt ε₂ vc p₂ u₂ 0 := ⟨b₂, hb₂, hb₂'⟩
  have E₃ : δ.EdgeAt ε₃ u₁ 1 x₁ 0 := ⟨b₃, hb₃, hb₃'⟩
  have E₄ : δ.EdgeAt ε₄ u₂ 1 x₂ 0 := ⟨b₄, hb₄, hb₄'⟩
  refine ⟨vc, u₁, u₂, x₁, x₂, ε₁, ε₂, ε₃, ε₄, hvc, hu₁.1, hu₂.1, hx₁.1, hx₂.1, E₁, E₂, E₃, E₄,
    hall, hedges, ⟨hvu₁, hvu₂, hvx₁, hvx₂, hu₁u₂, hu₁x₁, hu₁x₂, hu₂x₁, hu₂x₂, hx₁x₂⟩,
    ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rcases endsOf (h ▸ E₂) (!b₁) with h' | h' <;> rw [hb₁'] at h'
    · exact hvu₁ h'.symm
    · exact hu₁u₂ h'
  · rcases endsOf (h ▸ E₃) b₁ with h' | h' <;> rw [hb₁] at h'
    · exact hvu₁ h'
    · exact hvx₁ h'
  · rcases endsOf (h ▸ E₄) b₁ with h' | h' <;> rw [hb₁] at h'
    · exact hvu₂ h'
    · exact hvx₂ h'
  · rcases endsOf (h ▸ E₃) b₂ with h' | h' <;> rw [hb₂] at h'
    · exact hvu₁ h'
    · exact hvx₁ h'
  · rcases endsOf (h ▸ E₄) b₂ with h' | h' <;> rw [hb₂] at h'
    · exact hvu₂ h'
    · exact hvx₂ h'
  · rcases endsOf (h ▸ E₄) b₃ with h' | h' <;> rw [hb₃] at h'
    · exact hu₁u₂ h'
    · exact hu₁x₂ h'


/-- **Two links whose ends correspond are one undirected link** (support; ledger S0.exec): under a
vertex bijection carrying the ends of `e` to those of `e'`, positions kept, in either
orientation. -/
theorem sameUndirectedLink_of_edgeAt {X : RawConstellation signature} {R : LinkRelation}
    {δ δ' : LinkDiagram X R}
    (V : IndexBijection (Fin δ.graph.vertexCount) (Fin δ'.graph.vertexCount))
    {e : Fin δ.graph.edgeCount} {e' : Fin δ'.graph.edgeCount} {v v' : Fin δ.graph.vertexCount}
    {w w' : Fin δ'.graph.vertexCount} {p p' : Nat} (h : δ.EdgeAt e v p v' p')
    (h' : δ'.EdgeAt e' w p w' p') (hv : V.forward v = w) (hv' : V.forward v' = w') :
    SameUndirectedLink (mapRayPort V (δ.map.endPort e false)) (mapRayPort V (δ.map.endPort e true))
      (δ'.map.endPort e' false) (δ'.map.endPort e' true) := by
  obtain ⟨b, hb, hb'⟩ := h
  obtain ⟨c, hc, hc'⟩ := h'
  have hm : mapRayPort V ⟨v, p⟩ = ⟨w, p⟩ := by
    show (⟨V.forward v, p⟩ : RayPort δ'.graph) = _
    rw [hv]
  have hm' : mapRayPort V ⟨v', p'⟩ = ⟨w', p'⟩ := by
    show (⟨V.forward v', p'⟩ : RayPort δ'.graph) = _
    rw [hv']
  cases b <;> cases c <;> simp only [Bool.not_false, Bool.not_true] at hb' hc'
  · rw [hb, hb', hc, hc', hm, hm']
    exact .inl ⟨rfl, rfl⟩
  · rw [hb, hb', hc, hc', hm, hm']
    exact .inr ⟨rfl, rfl⟩
  · rw [hb, hb', hc, hc', hm, hm']
    exact .inr ⟨rfl, rfl⟩
  · rw [hb, hb', hc, hc', hm, hm']
    exact .inl ⟨rfl, rfl⟩

variable {U : RawConstellation signature} {c w₁ w₂ h₁ h₂ p₁ p₂ : Nat} in
/-- **Any two saturated diagrams of a spider are isomorphic** (support; ledger S0.exec): their
frames (`Spider.frame`) give the vertex and edge bijections, role by role, which keep the stars and
carry each link's ends to the corresponding link's. So a spider has one diagram class. -/
theorem Spider.isoRel (hS : Spider U c w₁ w₂ h₁ h₂ p₁ p₂) {δ δ' : LinkDiagram U DualD}
    (hsat : δ.Saturated) (hsat' : δ'.Saturated) : δ.IsoRel δ' := by
  obtain ⟨vc, u₁, u₂, x₁, x₂, ε₁, ε₂, ε₃, ε₄, hvc, hu₁, hu₂, hx₁, hx₂, E₁, E₂, E₃, E₄, hall,
    hedges, ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀⟩, ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩⟩ := hS.frame hsat
  obtain ⟨vc', u₁', u₂', x₁', x₂', ε₁', ε₂', ε₃', ε₄', hvc', hu₁', hu₂', hx₁', hx₂', E₁', E₂', E₃',
    E₄', hall', hedges', ⟨d₁', d₂', d₃', d₄', d₅', d₆', d₇', d₈', d₉', d₁₀'⟩,
    ⟨f₁', f₂', f₃', f₄', f₅', f₆'⟩⟩ := hS.frame hsat'
  let fV : Fin δ.graph.vertexCount → Fin δ'.graph.vertexCount := fun v =>
    if v = vc then vc' else if v = u₁ then u₁' else if v = u₂ then u₂' else if v = x₁ then x₁'
      else x₂'
  let bV : Fin δ'.graph.vertexCount → Fin δ.graph.vertexCount := fun v =>
    if v = vc' then vc else if v = u₁' then u₁ else if v = u₂' then u₂ else if v = x₁' then x₁
      else x₂
  have V₀ : fV vc = vc' := by simp [fV]
  have V₁ : fV u₁ = u₁' := by simp [fV, d₁.symm]
  have V₂ : fV u₂ = u₂' := by simp [fV, d₂.symm, d₅.symm]
  have V₃ : fV x₁ = x₁' := by simp [fV, d₃.symm, d₆.symm, d₈.symm]
  have V₄ : fV x₂ = x₂' := by simp [fV, d₄.symm, d₇.symm, d₉.symm, d₁₀.symm]
  have B₀ : bV vc' = vc := by simp [bV]
  have B₁ : bV u₁' = u₁ := by simp [bV, d₁'.symm]
  have B₂ : bV u₂' = u₂ := by simp [bV, d₂'.symm, d₅'.symm]
  have B₃ : bV x₁' = x₁ := by simp [bV, d₃'.symm, d₆'.symm, d₈'.symm]
  have B₄ : bV x₂' = x₂ := by simp [bV, d₄'.symm, d₇'.symm, d₉'.symm, d₁₀'.symm]
  let V : IndexBijection (Fin δ.graph.vertexCount) (Fin δ'.graph.vertexCount) :=
    { forward := fV
      backward := bV
      leftInv := fun v => by
        rcases hall v with rfl | rfl | rfl | rfl | rfl
        · rw [V₀, B₀]
        · rw [V₁, B₁]
        · rw [V₂, B₂]
        · rw [V₃, B₃]
        · rw [V₄, B₄]
      rightInv := fun v => by
        rcases hall' v with rfl | rfl | rfl | rfl | rfl
        · rw [B₀, V₀]
        · rw [B₁, V₁]
        · rw [B₂, V₂]
        · rw [B₃, V₃]
        · rw [B₄, V₄] }
  let fE : Fin δ.graph.edgeCount → Fin δ'.graph.edgeCount := fun e =>
    if e = ε₁ then ε₁' else if e = ε₂ then ε₂' else if e = ε₃ then ε₃' else ε₄'
  let bE : Fin δ'.graph.edgeCount → Fin δ.graph.edgeCount := fun e =>
    if e = ε₁' then ε₁ else if e = ε₂' then ε₂ else if e = ε₃' then ε₃ else ε₄
  have W₁ : fE ε₁ = ε₁' := by simp [fE]
  have W₂ : fE ε₂ = ε₂' := by simp [fE, f₁.symm]
  have W₃ : fE ε₃ = ε₃' := by simp [fE, f₂.symm, f₄.symm]
  have W₄ : fE ε₄ = ε₄' := by simp [fE, f₃.symm, f₅.symm, f₆.symm]
  have C₁ : bE ε₁' = ε₁ := by simp [bE]
  have C₂ : bE ε₂' = ε₂ := by simp [bE, f₁'.symm]
  have C₃ : bE ε₃' = ε₃ := by simp [bE, f₂'.symm, f₄'.symm]
  have C₄ : bE ε₄' = ε₄ := by simp [bE, f₃'.symm, f₅'.symm, f₆'.symm]
  let E : IndexBijection (Fin δ.graph.edgeCount) (Fin δ'.graph.edgeCount) :=
    { forward := fE
      backward := bE
      leftInv := fun e => by
        rcases hedges e with rfl | rfl | rfl | rfl
        · rw [W₁, C₁]
        · rw [W₂, C₂]
        · rw [W₃, C₃]
        · rw [W₄, C₄]
      rightInv := fun e => by
        rcases hedges' e with rfl | rfl | rfl | rfl
        · rw [C₁, W₁]
        · rw [C₂, W₂]
        · rw [C₃, W₃]
        · rw [C₄, W₄] }
  have V₀' : V.forward vc = vc' := V₀
  have V₁' : V.forward u₁ = u₁' := V₁
  have V₂' : V.forward u₂ = u₂' := V₂
  have V₃' : V.forward x₁ = x₁' := V₃
  have V₄' : V.forward x₂ = x₂' := V₄
  have W₁' : E.forward ε₁ = ε₁' := W₁
  have W₂' : E.forward ε₂ = ε₂' := W₂
  have W₃' : E.forward ε₃ = ε₃' := W₃
  have W₄' : E.forward ε₄ = ε₄' := W₄
  refine ⟨{ vertex := V, edge := E, starLabel := fun v => ?_, rayLink := fun e => ?_ }⟩
  · rcases hall v with rfl | rfl | rfl | rfl | rfl
    · rw [V₀', hvc, hvc']
    · rw [V₁', hu₁, hu₁']
    · rw [V₂', hu₂, hu₂']
    · rw [V₃', hx₁, hx₁']
    · rw [V₄', hx₂, hx₂']
  · rcases hedges e with rfl | rfl | rfl | rfl
    · rw [W₁']
      exact sameUndirectedLink_of_edgeAt V E₁ E₁' V₀' V₁'
    · rw [W₂']
      exact sameUndirectedLink_of_edgeAt V E₂ E₂' V₀' V₂'
    · rw [W₃']
      exact sameUndirectedLink_of_edgeAt V E₃ E₃' V₁' V₃'
    · rw [W₄']
      exact sameUndirectedLink_of_edgeAt V E₄ E₄' V₂' V₄'

end Spider

/-! ### A spider's executions: one class, its equations and its free rays -/

section SpiderExecutions

variable {U : RawConstellation signature} {c w₁ w₂ h₁ h₂ p₁ p₂ : Nat}

/-- **The graph of a frame** (support; ledger S0.exec): the centre `0`, the wires `1` and `2` and
the ends `3` and `4`; edge `e` ends at `e + 1`, from the centre for the first two edges and from the
wire `e − 1` for the others. -/
def spiderGraph : FiniteMultigraph where
  vertexCount := 5
  edgeCount := 4
  source e := ⟨if e.val ≤ 1 then 0 else e.val - 1, by split <;> omega⟩
  target e := ⟨e.val + 1, by omega⟩

/-- **The frame's graph is connected** (support; ledger S0.exec). -/
theorem spiderGraph_connected : spiderGraph.Connected := by
  have to0 : ∀ w : Fin 5, FiniteMultigraph.Walk spiderGraph w ⟨0, by decide⟩ := fun w => by
    match w with
    | ⟨0, _⟩ => exact .refl _
    | ⟨1, _⟩ => exact .step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
    | ⟨2, _⟩ => exact .step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
    | ⟨3, _⟩ =>
      exact .step ⟨2, by decide⟩ (.inr ⟨rfl, rfl⟩) (.step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩)
        (.refl _))
    | ⟨4, _⟩ =>
      exact .step ⟨3, by decide⟩ (.inr ⟨rfl, rfl⟩) (.step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩)
        (.refl _))
  exact ⟨by decide, fun u v => (to0 u).trans (to0 v).symm⟩

/-- **A link's end is a role's port** (support; ledger S0.exec): the centre's at `p₁` or `p₂`, a
wire's at `0` or `1`, an end's at `0`. -/
theorem Spider.end_cases (hS : Spider U c w₁ w₂ h₁ h₂ p₁ p₂) (d : LinkEdge U DualD) (out : Bool) :
    (cond out d.source d.target = c ∧ (cond out d.left.index.val d.right.index.val = p₁ ∨
        cond out d.left.index.val d.right.index.val = p₂)) ∨
      ((cond out d.source d.target = w₁ ∨ cond out d.source d.target = w₂) ∧
        (cond out d.left.index.val d.right.index.val = 0 ∨
          cond out d.left.index.val d.right.index.val = 1)) ∨
      ((cond out d.source d.target = h₁ ∨ cond out d.source d.target = h₂) ∧
        cond out d.left.index.val d.right.index.val = 0) := by
  have h := hS.links d
  unfold SpiderLink at h
  cases out <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- **A spider has a saturated diagram** (support; ledger S0.exec): its four links on the frame's
graph. It is ray injective, the eight ends of the links being apart, and saturated, a linkable port
of a role being one of `SpiderLink`'s, which an edge ends. -/
theorem Spider.exists_saturated (hS : Spider U c w₁ w₂ h₁ h₂ p₁ p₂) :
    ∃ δ : LinkDiagram U DualD, δ.Saturated := by
  obtain ⟨hcw₁, hcw₂, hch₁, hch₂, hwh₁₁, hwh₁₂, hwh₂₁, hwh₂₂⟩ := hS.apart
  have hpp := hS.ports
  obtain ⟨d₁, hd₁s, hd₁l, hd₁t, hd₁r⟩ := hS.link₁
  obtain ⟨d₂, hd₂s, hd₂l, hd₂t, hd₂r⟩ := hS.link₂
  obtain ⟨d₃, hd₃s, hd₃l, hd₃t, hd₃r⟩ := hS.link₃
  obtain ⟨d₄, hd₄s, hd₄l, hd₄t, hd₄r⟩ := hS.link₄
  have occ : ∀ {k : Nat} (r : IndexedRay U k), Occurs U k := fun r => by
    unfold Occurs
    rw [r.found]
    rfl
  obtain ⟨vtx, hv₀, hv₁, hv₂, hv₃, hv₄⟩ : ∃ vtx : Fin spiderGraph.vertexCount → Nat,
      vtx ⟨0, by decide⟩ = c ∧
      vtx ⟨1, by decide⟩ = w₁ ∧ vtx ⟨2, by decide⟩ = w₂ ∧ vtx ⟨3, by decide⟩ = h₁ ∧
      vtx ⟨4, by decide⟩ = h₂ :=
    ⟨fun v => if v.val = 0 then c else if v.val = 1 then w₁ else if v.val = 2 then w₂
      else if v.val = 3 then h₁ else h₂, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨edg, he₀, he₁, he₂, he₃⟩ : ∃ edg : Fin spiderGraph.edgeCount → LinkEdge U DualD,
      edg ⟨0, by decide⟩ = d₁ ∧
      edg ⟨1, by decide⟩ = d₂ ∧ edg ⟨2, by decide⟩ = d₃ ∧ edg ⟨3, by decide⟩ = d₄ :=
    ⟨fun e => if e.val = 0 then d₁ else if e.val = 1 then d₂ else if e.val = 2 then d₃ else d₄,
      rfl, rfl, rfl, rfl⟩
  have hocc : ∀ v, Occurs U (vtx v) := by
    rintro ⟨v, hv⟩
    have hv5 : v < 5 := hv
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · rw [hv₀, ← hd₁s]
      exact occ d₁.left
    · rw [hv₁, ← hd₁t]
      exact occ d₁.right
    · rw [hv₂, ← hd₂t]
      exact occ d₂.right
    · rw [hv₃, ← hd₃t]
      exact occ d₃.right
    · rw [hv₄, ← hd₄t]
      exact occ d₄.right
  have hsE : ∀ e, (edg e).source = vtx (spiderGraph.source e) := by
    rintro ⟨e, he⟩
    have he4 : e < 4 := he
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [he₀, hd₁s]
      exact hv₀.symm
    · rw [he₁, hd₂s]
      exact hv₀.symm
    · rw [he₂, hd₃s]
      exact hv₁.symm
    · rw [he₃, hd₄s]
      exact hv₂.symm
  have htE : ∀ e, (edg e).target = vtx (spiderGraph.target e) := by
    rintro ⟨e, he⟩
    have he4 : e < 4 := he
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [he₀, hd₁t]
      exact hv₁.symm
    · rw [he₁, hd₂t]
      exact hv₂.symm
    · rw [he₂, hd₃t]
      exact hv₃.symm
    · rw [he₃, hd₄t]
      exact hv₄.symm
  obtain ⟨hom, hhv, hhe⟩ : ∃ hom : LinkHom U DualD spiderGraph, hom.vertex = vtx ∧ hom.edge = edg :=
    ⟨⟨vtx, hocc, edg, hsE, htE⟩, rfl, rfl⟩
  have hT : ∀ e, hom.endPort e true = ⟨spiderGraph.target e, (edg e).right.index.val⟩ := fun e => by
    rw [← hhe]
    rfl
  have hF : ∀ e, hom.endPort e false = ⟨spiderGraph.source e, (edg e).left.index.val⟩ :=
    fun e => by
      rw [← hhe]
      rfl
  have hR : ∀ e : Fin spiderGraph.edgeCount, (edg e).right.index.val = 0 := by
    rintro ⟨e, he⟩
    have he4 : e < 4 := he
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [he₀]
      exact hd₁r
    · rw [he₁]
      exact hd₂r
    · rw [he₂]
      exact hd₃r
    · rw [he₃]
      exact hd₄r
  have hL : ∀ e : Fin spiderGraph.edgeCount, ((edg e).left.index.val = p₁ ∧ e.val = 0) ∨
      ((edg e).left.index.val = p₂ ∧ e.val = 1) ∨ ((edg e).left.index.val = 1 ∧ 2 ≤ e.val) := by
    rintro ⟨e, he⟩
    have he4 : e < 4 := he
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [he₀]
      exact .inl ⟨hd₁l, rfl⟩
    · rw [he₁]
      exact .inr (.inl ⟨hd₂l, rfl⟩)
    · rw [he₂]
      exact .inr (.inr ⟨hd₃l, Nat.le_refl 2⟩)
    · rw [he₃]
      exact .inr (.inr ⟨hd₄l, Nat.le_succ 2⟩)
  have hsrc : ∀ e : Fin spiderGraph.edgeCount, ((spiderGraph.source e).val = 0 ∧ e.val ≤ 1) ∨
      ((spiderGraph.source e).val + 1 = e.val ∧ 2 ≤ e.val) := fun e => by
    have he4 : e.val < 4 := e.isLt
    show ((if e.val ≤ 1 then 0 else e.val - 1) = 0 ∧ e.val ≤ 1) ∨
      ((if e.val ≤ 1 then 0 else e.val - 1) + 1 = e.val ∧ 2 ≤ e.val)
    split <;> omega
  have htgt : ∀ e : Fin spiderGraph.edgeCount, (spiderGraph.target e).val = e.val + 1 :=
    fun _ => rfl
  have hinj : ∀ e f (b b' : Bool), hom.endPort e b = hom.endPort f b' → e = f ∧ b = b' := by
    intro e f b b' h
    have := hsrc e
    have := hsrc f
    have := hL e
    have := hL f
    have := hR e
    have := hR f
    have := htgt e
    have := htgt f
    cases b <;> cases b' <;> simp only [hF, hT, RayPort.mk.injEq] at h <;>
      have hv := congrArg Fin.val h.1 <;> have hp := h.2
    · exact ⟨Fin.ext (by omega), rfl⟩
    · exact absurd hv (by omega)
    · exact absurd hv (by omega)
    · exact ⟨Fin.ext (by omega), rfl⟩
  refine ⟨⟨spiderGraph, hom, spiderGraph_connected, hinj⟩, ?_⟩
  rintro ⟨⟨v, hv⟩, p⟩ ⟨out, d, hd₁, hd₂⟩
  change v < spiderGraph.vertexCount at hv
  change cond out d.source d.target = hom.vertex ⟨v, hv⟩ at hd₁
  change cond out d.left.index.val d.right.index.val = p at hd₂
  rw [hhv] at hd₁
  have key := hS.end_cases d out
  rw [hd₁, hd₂] at key
  clear hd₁ hd₂
  have hv5 : v < 5 := hv
  show ∃ e b, hom.endPort e b = ⟨⟨v, hv⟩, p⟩
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [hv₀] at key
    rcases key with ⟨-, hp | hp⟩ | ⟨hw | hw, -⟩ | ⟨hh | hh, -⟩
    · refine ⟨⟨0, by decide⟩, false, ?_⟩
      rw [hF, he₀]
      exact rayPort_eq_mk rfl (hd₁l.trans hp.symm)
    · refine ⟨⟨1, by decide⟩, false, ?_⟩
      rw [hF, he₁]
      exact rayPort_eq_mk rfl (hd₂l.trans hp.symm)
    · exact absurd hw hcw₁
    · exact absurd hw hcw₂
    · exact absurd hh hch₁
    · exact absurd hh hch₂
  · rw [hv₁] at key
    rcases key with ⟨hc, -⟩ | ⟨-, rfl | rfl⟩ | ⟨hh | hh, -⟩
    · exact absurd hc.symm hcw₁
    · refine ⟨⟨0, by decide⟩, true, ?_⟩
      rw [hT, he₀]
      exact rayPort_eq_mk rfl hd₁r
    · refine ⟨⟨2, by decide⟩, false, ?_⟩
      rw [hF, he₂]
      exact rayPort_eq_mk rfl hd₃l
    · exact absurd hh hwh₁₁
    · exact absurd hh hwh₁₂
  · rw [hv₂] at key
    rcases key with ⟨hc, -⟩ | ⟨-, rfl | rfl⟩ | ⟨hh | hh, -⟩
    · exact absurd hc.symm hcw₂
    · refine ⟨⟨1, by decide⟩, true, ?_⟩
      rw [hT, he₁]
      exact rayPort_eq_mk rfl hd₂r
    · refine ⟨⟨3, by decide⟩, false, ?_⟩
      rw [hF, he₃]
      exact rayPort_eq_mk rfl hd₄l
    · exact absurd hh hwh₂₁
    · exact absurd hh hwh₂₂
  · rw [hv₃] at key
    rcases key with ⟨hc, -⟩ | ⟨hw | hw, -⟩ | ⟨-, rfl⟩
    · exact absurd hc.symm hch₁
    · exact absurd hw.symm hwh₁₁
    · exact absurd hw.symm hwh₂₁
    · refine ⟨⟨2, by decide⟩, true, ?_⟩
      rw [hT, he₂]
      exact rayPort_eq_mk rfl hd₃r
  · rw [hv₄] at key
    rcases key with ⟨hc, -⟩ | ⟨hw | hw, -⟩ | ⟨-, rfl⟩
    · exact absurd hc.symm hch₂
    · exact absurd hw.symm hwh₁₂
    · exact absurd hw.symm hwh₂₂
    · refine ⟨⟨3, by decide⟩, true, ?_⟩
      rw [hT, he₃]
      exact rayPort_eq_mk rfl hd₄r

/-- **An edge's equation, from the site rays at its ends** (support; ledger S0.exec): at one site,
the equation of the two payloads, each under its vertex's substitution. -/
theorem LinkDiagram.EdgeAt.edgeHolds_iff {X : RawConstellation signature} {R : LinkRelation}
    {δ : LinkDiagram X R} {e : Fin δ.graph.edgeCount} {v v' : Fin δ.graph.vertexCount}
    {p p' : Nat} (h : δ.EdgeAt e v p v' p') {b b' : Bool} {ℓ : StableSite} {t t' : Term signature}
    (hr : X.rayRef (δ.map.vertex v) p = some (LocalisedStellar.siteRay b ℓ t))
    (hr' : X.rayRef (δ.map.vertex v') p' = some (LocalisedStellar.siteRay b' ℓ t'))
    (ht : PlainTerm t) (ht' : PlainTerm t') (ξ : Fin δ.graph.vertexCount → Nat → Term signature) :
    δ.EdgeHolds ξ e ↔ Term.subst (ξ v) t = Term.subst (ξ v') t' := by
  obtain ⟨c, h₁, h₂⟩ := h
  have e₁ : δ.endRay e c = LocalisedStellar.siteRay b ℓ t := by
    have hh := δ.rayRef_endPort e c
    rw [h₁] at hh
    exact Option.some.inj (hh.symm.trans hr)
  have e₂ : δ.endRay e (!c) = LocalisedStellar.siteRay b' ℓ t' := by
    have hh := δ.rayRef_endPort e (!c)
    rw [h₂] at hh
    exact Option.some.inj (hh.symm.trans hr')
  have key : δ.endTerm ξ e c = δ.endTerm ξ e (!c) ↔
      Term.subst (ξ v) t = Term.subst (ξ v') t' := by
    unfold LinkDiagram.endTerm
    rw [h₁, h₂, e₁, e₂]
    constructor
    · exact subst_eq_of_underlying_siteRay ht ht'
    · intro hh
      rw [LocalisedStellar.subst_underlying_siteRay _ _ _ ht,
        LocalisedStellar.subst_underlying_siteRay _ _ _ ht', hh]
  rw [LinkDiagram.edgeHolds_iff_endTerm]
  cases c
  · exact key
  · exact Iff.trans eq_comm key

section EdgeAt

variable {X : RawConstellation signature} {R : LinkRelation} {δ : LinkDiagram X R}
  {e : Fin δ.graph.edgeCount} {v v' : Fin δ.graph.vertexCount} {p p' : Nat}

/-- **An edge's first end is used** (support; ledger S0.exec). -/
theorem LinkDiagram.EdgeAt.portUsed_left (h : δ.EdgeAt e v p v' p') : δ.PortUsed v p :=
  let ⟨b, h₁, _⟩ := h
  ⟨e, b, h₁⟩

/-- **An edge's second end is used** (support; ledger S0.exec). -/
theorem LinkDiagram.EdgeAt.portUsed_right (h : δ.EdgeAt e v p v' p') : δ.PortUsed v' p' :=
  let ⟨b, _, h₂⟩ := h
  ⟨e, !b, h₂⟩

/-- **An edge's two ends are its two ports** (support; ledger S0.exec). -/
theorem LinkDiagram.EdgeAt.eq_or_eq (h : δ.EdgeAt e v p v' p') (b : Bool) :
    δ.map.endPort e b = ⟨v, p⟩ ∨ δ.map.endPort e b = ⟨v', p'⟩ := by
  obtain ⟨b', h₁, h₂⟩ := h
  cases b <;> cases b'
  · exact .inl h₁
  · exact .inr h₂
  · exact .inr h₂
  · exact .inl h₁

end EdgeAt

/-- **The used ports of a frame** (support; ledger S0.exec): the centre's at `p₁` and `p₂`, the
wires' at `0` and `1`, and the ends' at `0`; for a frame's four edges, all its edges. -/
theorem LinkDiagram.portUsed_iff_of_edgeAt {X : RawConstellation signature} {R : LinkRelation}
    {δ : LinkDiagram X R} {vc u₁ u₂ x₁ x₂ : Fin δ.graph.vertexCount}
    {ε₁ ε₂ ε₃ ε₄ : Fin δ.graph.edgeCount} {p₁ p₂ : Nat} (E₁ : δ.EdgeAt ε₁ vc p₁ u₁ 0)
    (E₂ : δ.EdgeAt ε₂ vc p₂ u₂ 0) (E₃ : δ.EdgeAt ε₃ u₁ 1 x₁ 0) (E₄ : δ.EdgeAt ε₄ u₂ 1 x₂ 0)
    (hedges : ∀ e, e = ε₁ ∨ e = ε₂ ∨ e = ε₃ ∨ e = ε₄) (v : Fin δ.graph.vertexCount) (p : Nat) :
    δ.PortUsed v p ↔ (v = vc ∧ (p = p₁ ∨ p = p₂)) ∨ (v = u₁ ∧ (p = 0 ∨ p = 1)) ∨
      (v = u₂ ∧ (p = 0 ∨ p = 1)) ∨ (v = x₁ ∧ p = 0) ∨ (v = x₂ ∧ p = 0) := by
  constructor
  · rintro ⟨e, b, he⟩
    have key : ∀ {w w' : Fin δ.graph.vertexCount} {q q' : Nat}, δ.EdgeAt e w q w' q' →
        (w = v ∧ q = p) ∨ (w' = v ∧ q' = p) := fun hE => by
      rcases hE.eq_or_eq b with h | h <;> rw [h] at he
      · exact .inl (RayPort.mk.inj he)
      · exact .inr (RayPort.mk.inj he)
    rcases hedges e with rfl | rfl | rfl | rfl
    · rcases key E₁ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨h₁.symm, .inl h₂.symm⟩
      · exact .inr (.inl ⟨h₁.symm, .inl h₂.symm⟩)
    · rcases key E₂ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨h₁.symm, .inr h₂.symm⟩
      · exact .inr (.inr (.inl ⟨h₁.symm, .inl h₂.symm⟩))
    · rcases key E₃ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inr (.inl ⟨h₁.symm, .inr h₂.symm⟩)
      · exact .inr (.inr (.inr (.inl ⟨h₁.symm, h₂.symm⟩)))
    · rcases key E₄ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inr (.inr (.inl ⟨h₁.symm, .inr h₂.symm⟩))
      · exact .inr (.inr (.inr (.inr ⟨h₁.symm, h₂.symm⟩)))
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact E₁.portUsed_left
    · exact E₂.portUsed_left
    · exact E₁.portUsed_right
    · exact E₃.portUsed_left
    · exact E₂.portUsed_right
    · exact E₄.portUsed_left
    · exact E₃.portUsed_right
    · exact E₄.portUsed_right

/-- **The free ports of a frame** (support; ledger S0.exec): when the centre has three rays, its
links at `1` and `2`, the wires two and the ends `n`, the free ports are the centre's at `0` and the
ends' at `1, …, n − 1`. -/
theorem LinkDiagram.free_iff_of_edgeAt {X : RawConstellation signature} {R : LinkRelation}
    {δ : LinkDiagram X R} {vc u₁ u₂ x₁ x₂ : Fin δ.graph.vertexCount}
    {ε₁ ε₂ ε₃ ε₄ : Fin δ.graph.edgeCount} {c w₁ w₂ h₁ h₂ n : Nat} (hvc : δ.map.vertex vc = c)
    (hu₁ : δ.map.vertex u₁ = w₁) (hu₂ : δ.map.vertex u₂ = w₂) (hx₁ : δ.map.vertex x₁ = h₁)
    (hx₂ : δ.map.vertex x₂ = h₂) (E₁ : δ.EdgeAt ε₁ vc 1 u₁ 0) (E₂ : δ.EdgeAt ε₂ vc 2 u₂ 0)
    (E₃ : δ.EdgeAt ε₃ u₁ 1 x₁ 0) (E₄ : δ.EdgeAt ε₄ u₂ 1 x₂ 0)
    (hall : ∀ v, v = vc ∨ v = u₁ ∨ v = u₂ ∨ v = x₁ ∨ v = x₂)
    (hedges : ∀ e, e = ε₁ ∨ e = ε₂ ∨ e = ε₃ ∨ e = ε₄)
    (hd : vc ≠ u₁ ∧ vc ≠ u₂ ∧ vc ≠ x₁ ∧ vc ≠ x₂ ∧ u₁ ≠ u₂ ∧ u₁ ≠ x₁ ∧ u₁ ≠ x₂ ∧ u₂ ≠ x₁ ∧
      u₂ ≠ x₂ ∧ x₁ ≠ x₂)
    (hsc : ∀ p, (∃ x, X.rayRef c p = some x) ↔ p < 3)
    (hsw₁ : ∀ p, (∃ x, X.rayRef w₁ p = some x) ↔ p < 2)
    (hsw₂ : ∀ p, (∃ x, X.rayRef w₂ p = some x) ↔ p < 2)
    (hsh₁ : ∀ p, (∃ x, X.rayRef h₁ p = some x) ↔ p < n)
    (hsh₂ : ∀ p, (∃ x, X.rayRef h₂ p = some x) ↔ p < n) (v : Fin δ.graph.vertexCount) (p : Nat) :
    ((∃ x, X.rayRef (δ.map.vertex v) p = some x) ∧ ¬ δ.PortUsed v p) ↔
      (v = vc ∧ p = 0) ∨ (v = x₁ ∧ 0 < p ∧ p < n) ∨ (v = x₂ ∧ 0 < p ∧ p < n) := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀⟩ := hd
  have hU := LinkDiagram.portUsed_iff_of_edgeAt E₁ E₂ E₃ E₄ hedges
  constructor
  · rintro ⟨hx, hfree⟩
    rcases hall v with rfl | rfl | rfl | rfl | rfl
    · rw [hvc, hsc] at hx
      have : ¬ (p = 1 ∨ p = 2) := fun h => hfree ((hU _ _).mpr (.inl ⟨rfl, h⟩))
      exact .inl ⟨rfl, by omega⟩
    · rw [hu₁, hsw₁] at hx
      exact absurd ((hU _ _).mpr (.inr (.inl ⟨rfl, by omega⟩))) hfree
    · rw [hu₂, hsw₂] at hx
      exact absurd ((hU _ _).mpr (.inr (.inr (.inl ⟨rfl, by omega⟩)))) hfree
    · rw [hx₁, hsh₁] at hx
      have : p ≠ 0 := fun h => hfree ((hU _ _).mpr (.inr (.inr (.inr (.inl ⟨rfl, h⟩)))))
      exact .inr (.inl ⟨rfl, by omega, hx⟩)
    · rw [hx₂, hsh₂] at hx
      have : p ≠ 0 := fun h => hfree ((hU _ _).mpr (.inr (.inr (.inr (.inr ⟨rfl, h⟩)))))
      exact .inr (.inr ⟨rfl, by omega, hx⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hp, hn⟩ | ⟨rfl, hp, hn⟩)
    · refine ⟨(hsc 0).mpr (by decide) |>.imp fun _ h => hvc ▸ h, fun h => ?_⟩
      rcases (hU _ _).mp h with ⟨-, h | h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · cases h
      · cases h
      · exact d₁ h
      · exact d₂ h
      · exact d₃ h
      · exact d₄ h
    · refine ⟨(hsh₁ p).mpr hn |>.imp fun _ h => hx₁ ▸ h, fun h => ?_⟩
      rcases (hU _ _).mp h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · exact d₃ h.symm
      · exact d₆ h.symm
      · exact d₈ h.symm
      · omega
      · exact d₁₀ h
    · refine ⟨(hsh₂ p).mpr hn |>.imp fun _ h => hx₂ ▸ h, fun h => ?_⟩
      rcases (hU _ _).mp h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact d₄ h.symm
      · exact d₇ h.symm
      · exact d₉ h.symm
      · exact d₁₀ h.symm
      · omega

/-- **An output star, from its free ports** (support; ledger S0.exec): listed without repetition in
any order, the free ports give the output star up to the order of its rays, each ray being its
port's ray under the solution at its vertex, frozen. -/
theorem LinkDiagram.outputStar_variant_of_free {Φ : RawConstellation signature}
    {R : LinkRelation} (δ : LinkDiagram Φ R) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) {l : List (Fin δ.graph.vertexCount × Nat)} (hl : l.Nodup)
    (hmem : ∀ v p, (v, p) ∈ l ↔ (∃ x, Φ.rayRef (δ.map.vertex v) p = some x) ∧ ¬ δ.PortUsed v p) :
    (δ.outputStar u Lcut).Variant (listStar (l.map fun q => LocalisedStellar.freezeRay Lcut
      (Term.subst (δ.solutionAt u q.1) ((Φ.rayRef (δ.map.vertex q.1) q.2).getD X)))) := by
  let pos : δ.Port → Fin δ.graph.vertexCount × Nat := fun q => (q.1, q.2.val)
  let g : Fin δ.graph.vertexCount × Nat → Term signature := fun q =>
    LocalisedStellar.freezeRay Lcut (Term.subst (δ.solutionAt u q.1)
      ((Φ.rayRef (δ.map.vertex q.1) q.2).getD X))
  have hnd : (δ.freePorts.map pos).Nodup :=
    List.Pairwise.map pos (fun q q' hqq h => hqq (δ.port_ext (congrArg Prod.fst h)
      (congrArg Prod.snd h))) δ.nodup_freePorts
  have hperm : (δ.freePorts.map pos).Perm l := by
    refine (List.perm_ext_iff_of_nodup hnd hl).mpr fun a => ?_
    obtain ⟨v, p⟩ := a
    rw [hmem]
    constructor
    · intro h
      obtain ⟨q, hq, hqa⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqa
      exact ⟨⟨_, δ.rayRef_starAt q.1 q.2⟩, δ.mem_freePorts.mp hq⟩
    · rintro ⟨⟨x, hx⟩, hfree⟩
      obtain ⟨i, rfl, -⟩ := δ.exists_port_of_rayRef v hx
      exact List.mem_map.mpr ⟨⟨v, i⟩, δ.mem_freePorts.mpr hfree, rfl⟩
  have hmap : δ.freePorts.map (δ.outputRay u Lcut) = (δ.freePorts.map pos).map g := by
    rw [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    show δ.outputRay u Lcut q = LocalisedStellar.freezeRay Lcut (Term.subst (δ.solutionAt u q.1)
      ((Φ.rayRef (δ.map.vertex q.1) q.2.val).getD X))
    rw [LinkDiagram.outputRay_eq, δ.rayRef_starAt q.1 q.2]
    rfl
  show (listStar (δ.freePorts.map (δ.outputRay u Lcut))).Variant _
  rw [hmap]
  exact RawStar.variant_of_perm (hperm.map g)

/-- **A free ray's output, unfrozen** (support; ledger S0.exec): a site ray off the cut, whose
payload's image is plain, keeps its site and sign. -/
theorem LinkDiagram.freezeRay_subst_getD {Φ : RawConstellation signature} {R : LinkRelation}
    {δ : LinkDiagram Φ R} (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {Lcut : StableSite → Prop} {v : Fin δ.graph.vertexCount} {p : Nat} {b : Bool}
    {ℓ : StableSite} {t : Term signature}
    (hr : Φ.rayRef (δ.map.vertex v) p = some (LocalisedStellar.siteRay b ℓ t)) (hℓ : ¬ Lcut ℓ)
    (ht : PlainTerm (Term.subst (δ.solutionAt u v) t)) :
    LocalisedStellar.freezeRay Lcut (Term.subst (δ.solutionAt u v)
      ((Φ.rayRef (δ.map.vertex v) p).getD X)) =
      LocalisedStellar.siteRay b ℓ (Term.subst (δ.solutionAt u v) t) := by
  rw [hr, Option.getD_some, LocalisedStellar.subst_siteRay]
  exact freezeRay_siteRay hℓ ht

/-- **Two site rays at one site, of opposite signs, with unifiable plain payloads, are linked**
(support; ledger S0.exec): an edge of the dependency multigraph under `D`. -/
theorem exists_linkEdge_siteRay {X : RawConstellation signature} {k k' p p' : Nat} {b : Bool}
    {ℓ : StableSite} {t t' : Term signature}
    (h : X.rayRef k p = some (LocalisedStellar.siteRay b ℓ t))
    (h' : X.rayRef k' p' = some (LocalisedStellar.siteRay (!b) ℓ t')) (ht : PlainTerm t)
    (ht' : PlainTerm t') (hu : LocalisedStellar.Unifiable t t') :
    ∃ d : LinkEdge X DualD, d.source = k ∧ d.left.index.val = p ∧ d.target = k' ∧
      d.right.index.val = p' := by
  obtain ⟨r, hr, hrv⟩ := RawConstellation.exists_ray_of_rayRef h
  obtain ⟨r', hr', hrv'⟩ := RawConstellation.exists_ray_of_rayRef h'
  refine ⟨⟨k, k', r, r', ?_⟩, rfl, hr, rfl, hr'⟩
  show DualD r.value r'.value
  rw [hrv, hrv']
  exact (LocalisedStellar.dual_siteRay_iff ht ht').mpr ⟨(Bool.not_not b).symm, rfl, hu⟩

/-- **A spider whose saturated diagrams are correct has an execution** (support; ledger S0.exec),
under `HMGU`: one star, the output star of a saturated diagram under a principal solution; every
correct saturated diagram is isomorphic to it (`Spider.isoRel`). -/
theorem Spider.exists_execution (hS : Spider U c w₁ w₂ h₁ h₂ p₁ p₂)
    (hcorr : ∀ δ : LinkDiagram U DualD, δ.Saturated → δ.Correct) (hMGU : HMGU)
    (Lcut : StableSite → Prop) : ∃ E, IsExecution DualD Lcut U E := by
  obtain ⟨δ, hsat⟩ := hS.exists_saturated
  have hc := hcorr δ hsat
  obtain ⟨u⟩ := ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
    (hMGU δ.graph.vertexCount) δ.graph.edgeCount δ.equation hc
  have hzero : ∀ o : (RawConstellation.ofList [δ.outputStar u Lcut]).Occurrence, o.val = 0 :=
    fun o => by
      have h := RawConstellation.ofList_isSome_iff.mp o.property
      simp only [List.length_cons, List.length_nil] at h
      omega
  refine ⟨RawConstellation.ofList [δ.outputStar u Lcut], fun _ => δ, fun _ => ⟨hc, hsat⟩,
    fun o o' _ => Subtype.ext ((hzero o).trans (hzero o').symm),
    fun δ' hδ' => ⟨⟨0, rfl⟩, hS.isoRel hδ'.2 hsat⟩, fun o => ⟨u, ?_⟩⟩
  obtain ⟨k, hk⟩ := o
  obtain rfl : k = 0 := hzero ⟨k, hk⟩
  exact RawStar.Variant.refl _

/-- **A spider's executions have one star** (support; ledger S0.exec): when its saturated diagrams
are correct, every execution has exactly one occurrence, by `Spider.isoRel` and the injectivity of
its representatives, whose star is a variant of a saturated diagram's output star under a principal
solution. -/
theorem Spider.execution_unique (hS : Spider U c w₁ w₂ h₁ h₂ p₁ p₂)
    (hcorr : ∀ δ : LinkDiagram U DualD, δ.Saturated → δ.Correct) {Lcut : StableSite → Prop}
    {E : RawConstellation signature} (hE : IsExecution DualD Lcut U E) :
    ∃ o₀ : E.Occurrence, (∀ o, o = o₀) ∧ ∃ (δ : LinkDiagram U DualD)
      (u : ScopedEquation.PrincipalFamilySolution δ.equation), δ.Saturated ∧
        (E.starAt o₀).Variant (δ.outputStar u Lcut) := by
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := hE
  obtain ⟨δ₀, hsat₀⟩ := hS.exists_saturated
  obtain ⟨o₀, -⟩ := hcov δ₀ ⟨hcorr δ₀ hsat₀, hsat₀⟩
  refine ⟨o₀, fun o => hiso o o₀ (hS.isoRel (hcs o).2 (hcs o₀).2), ?_⟩
  obtain ⟨u, hu⟩ := hvar o₀
  exact ⟨rep o₀, u, (hcs o₀).2, hu⟩

/-- **Two one-star constellations with variant stars are `~ps`** (support; ledger S0.exec). -/
theorem plainSiteEquivalent_of_unique {E E' : RawConstellation signature} {o : E.Occurrence}
    {o' : E'.Occurrence} (ho : ∀ x, x = o) (ho' : ∀ x, x = o')
    (h : (E.starAt o).Variant (E'.starAt o')) : LocalisedStellar.PlainSiteEquivalent E E' := by
  refine LocalisedStellar.plainSiteEquivalent_iff.mpr
    ⟨⟨fun _ => o', fun _ => o, fun x => (ho x).symm, fun y => (ho' y).symm⟩, fun x => ?_⟩
  obtain rfl := ho x
  obtain ⟨π, ν, hν⟩ := h
  exact ⟨π, ν, fun i => .inl (hν i)⟩

/-- **Renaming a variable payload to `X`** (support; ledger S0.exec): a star whose first ray is a
site ray at a variable, its other rays without variables, is a variant of the same star with `X`
there. -/
theorem variant_listStar_var_head {b : Bool} {ℓ : StableSite} (y : Nat)
    (L : List (Term signature)) (hL : ∀ r ∈ L, ∀ g : Nat → Nat, Term.rename g r = r) :
    (listStar (LocalisedStellar.siteRay b ℓ (.var y) :: L)).Variant
      (listStar (LocalisedStellar.siteRay b ℓ X :: L)) := by
  obtain ⟨ν, hν⟩ := VariablePermutation.exists_extending [(y, 0)] fun a ha a' ha' => by
    simp only [List.mem_singleton] at ha ha'
    subst ha ha'
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨IndexBijection.identity _, ν, fun i => ?_⟩
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    show Term.rename ν.forward (LocalisedStellar.siteRay b ℓ (.var y)) =
      LocalisedStellar.siteRay b ℓ X
    rw [LocalisedStellar.rename_siteRay]
    show LocalisedStellar.siteRay b ℓ (.var (ν.forward y)) = _
    rw [hν (y, 0) (List.mem_singleton.mpr rfl)]
    rfl
  | succ j =>
    have hj : j < L.length := Nat.lt_of_succ_lt_succ hi
    show Term.rename ν.forward (L[j]'hj) = L[j]'hj
    exact hL _ (List.getElem_mem hj) _

end SpiderExecutions

/-! ## `P`'s copy and discard laws on the nose -/

section PLaws

/-- **`⋆` is plain** (support; ledger S0.exec). -/
theorem plainTerm_unitTerm : PlainTerm (unitTerm : Term signature) :=
  plainTerm_ctorTerm (plainTerm_branchTerm _)

/-- **A site ray at `⋆` has no variables to rename** (support; ledger S0.exec). -/
theorem rename_siteRay_unitTerm (g : Nat → Nat) (b : Bool) (ℓ : StableSite) :
    Term.rename g (LocalisedStellar.siteRay b ℓ unitTerm) =
      LocalisedStellar.siteRay b ℓ unitTerm := by
  rw [LocalisedStellar.rename_siteRay, Term.rename_eq_subst, subst_unitTerm]

/-- **The rays of a star, read off a list** (support; ledger S0.exec): a ray at each position below
the list's length. -/
theorem exists_rayRef_iff_of_list {Φ : RawConstellation signature} {k : Nat}
    {l : List (Term signature)} (h : ∀ p, Φ.rayRef k p = l[p]?) (p : Nat) :
    (∃ x, Φ.rayRef k p = some x) ↔ p < l.length := by
  rw [h]
  constructor
  · rintro ⟨x, hx⟩
    exact (List.getElem?_eq_some_iff.mp hx).1
  · intro hp
    exact ⟨_, List.getElem?_eq_getElem hp⟩

variable {outs : List StableSite}

/-- **The rays of a one-cut composite's hub** (support; ledger S0.exec): `+(2)(x)`, then `−ℓ(x)`
for each output site `ℓ`. -/
theorem oneCut_rayRef_hub {b : Nat} {f : RawConstellation signature} (p : Nat) :
    (oneCutUnion b f outs).rayRef 1 p = (LocalisedStellar.siteRay true (rootSite 2) X ::
      outs.map fun ℓ => LocalisedStellar.siteRay false ℓ X)[p]? := by
  unfold oneCutUnion
  rw [cutUnion_rayRef, ite_eq_left (show 1 % 2 = 1 by decide), hubStar, rayRef_ofList_listStar]
  rfl

/-- **`P`'s rays in its one-cut composites** (calibration; ledger G1.D4): `P`'s at the star `0`,
the wire's at `2` and the hub's at `1`. -/
theorem oneCutP_rayRef {k p : Nat} {x : Term signature}
    (h : (oneCutUnion 1 Fixtures.starP outs).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∨
      (k = 0 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∨
      (k = 0 ∧ p = 2 ∧ x = LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∨
      (k = 2 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 1) X) ∨
      (k = 2 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 2) X) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
      (k = 1 ∧ ∃ ℓ ∈ outs, x = LocalisedStellar.siteRay false ℓ X) := by
  rcases oneCut_rayRef_cases h with ⟨hk, h'⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | hℓ⟩
  · obtain ⟨hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := starP_rayRef h'
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨by omega, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hℓ⟩)))))

/-- **`P`'s star in its one-cut composites** (calibration; ledger G1.D4): at `0`, `P`'s rays. -/
theorem oneCutP_rayRef_P (p : Nat) :
    (oneCutUnion 1 Fixtures.starP outs).rayRef 0 p =
      [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) unitTerm,
        LocalisedStellar.siteRay false (rootSite 1) unitTerm][p]? :=
  (oneCut_rayRef_arrow 0 p).trans ((rayRef_ofList_listStar _ 0 p).trans (ite_eq_left rfl))

/-- **`P`'s one-cut composites are spiders** (calibration; ledger G1.D4): `P` the centre, at its two
outputs `1` and `2`, the one wire `2` twice, and the one hub `1` twice; when the hub's output sites
are off `P`'s input and the cut. -/
theorem spider_oneCutP (hout : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2) :
    Spider (oneCutUnion 1 Fixtures.starP outs) 0 2 2 1 1 1 2 where
  links d := by
    have hpX : PlainTerm (X : Term signature) := plainTerm_X
    have hpu := plainTerm_unitTerm
    have hd : DualD d.left.value d.right.value := d.link
    unfold SpiderLink
    rcases oneCutP_rayRef (IndexedRay.rayRef_eq d.left) with ⟨hk, hp, hx⟩ | ⟨hk, hp, hx⟩ |
      ⟨hk, hp, hx⟩ | ⟨hk, hp, hx⟩ | ⟨hk, hp, hx⟩ | ⟨hk, hp, hx⟩ | ⟨hk, ℓ, hℓ, hx⟩ <;>
    rcases oneCutP_rayRef (IndexedRay.rayRef_eq d.right) with ⟨hk', hp', hx'⟩ | ⟨hk', hp', hx'⟩ |
      ⟨hk', hp', hx'⟩ | ⟨hk', hp', hx'⟩ | ⟨hk', hp', hx'⟩ | ⟨hk', hp', hx'⟩ |
      ⟨hk', ℓ', hℓ', hx'⟩ <;>
    rw [hx, hx'] at hd <;>
    first
      | (exfalso
         obtain ⟨hb, hs, -⟩ :=
           (LocalisedStellar.dual_siteRay_iff (by assumption) (by assumption)).mp hd
         first
           | exact absurd hb (by decide)
           | exact absurd hs (by decide)
           | exact (hout _ hℓ).1 hs
           | exact (hout _ hℓ).2.1 hs
           | exact (hout _ hℓ).2.2 hs
           | exact (hout _ hℓ').1 hs.symm
           | exact (hout _ hℓ').2.1 hs.symm
           | exact (hout _ hℓ').2.2 hs.symm)
      | omega
  link₁ := exists_linkEdge_siteRay ((oneCutP_rayRef_P 1).trans rfl) oneCut_rayRef_wire_zero
    plainTerm_unitTerm plainTerm_X (LocalisedStellar.unifiable_X _).symm
  link₂ := exists_linkEdge_siteRay ((oneCutP_rayRef_P 2).trans rfl) oneCut_rayRef_wire_zero
    plainTerm_unitTerm plainTerm_X (LocalisedStellar.unifiable_X _).symm
  link₃ := exists_linkEdge_siteRay oneCut_rayRef_wire_one oneCut_rayRef_hub_zero plainTerm_X
    plainTerm_X (LocalisedStellar.unifiable_X _)
  link₄ := exists_linkEdge_siteRay oneCut_rayRef_wire_one oneCut_rayRef_hub_zero plainTerm_X
    plainTerm_X (LocalisedStellar.unifiable_X _)
  occurs k hk := by
    rcases oneCut_isSome hk with ⟨h4, hs⟩ | rfl | rfl
    · have : k / 4 = 0 := by
        cases hj : k / 4 with
        | zero => rfl
        | succ m =>
          rw [hj] at hs
          simp [Fixtures.starP, Fixtures.stars, RawConstellation.ofList] at hs
      exact .inl (by omega)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inl rfl)))
  ports := by decide
  apart := by decide
  legs _ := rfl

/-- **The diagrams of `P`'s one-cut composites** (calibration; ledger G1.D4): every saturated
diagram is correct, its free ports are `P`'s input and the hub occurrences' outputs, and under a
principal solution `P`'s variable goes to a variable and each hub occurrence's to `⋆`. -/
theorem oneCutP_frame (hout : ∀ ℓ ∈ outs, ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2)
    {δ : LinkDiagram (oneCutUnion 1 Fixtures.starP outs) DualD} (hsat : δ.Saturated) :
    δ.Correct ∧ ∃ vc x₁ x₂ : Fin δ.graph.vertexCount, δ.map.vertex vc = 0 ∧
      δ.map.vertex x₁ = 1 ∧ δ.map.vertex x₂ = 1 ∧ vc ≠ x₁ ∧ vc ≠ x₂ ∧ x₁ ≠ x₂ ∧
      (∀ v p, ((∃ x, (oneCutUnion 1 Fixtures.starP outs).rayRef (δ.map.vertex v) p = some x) ∧
          ¬ δ.PortUsed v p) ↔ (v = vc ∧ p = 0) ∨ (v = x₁ ∧ 0 < p ∧ p < outs.length + 1) ∨
            (v = x₂ ∧ 0 < p ∧ p < outs.length + 1)) ∧
      ∀ u : ScopedEquation.PrincipalFamilySolution δ.equation,
        (∃ y, δ.solutionAt u vc 0 = .var y) ∧ δ.solutionAt u x₁ 0 = unitTerm ∧
          δ.solutionAt u x₂ 0 = unitTerm := by
  obtain ⟨vc, u₁, u₂, x₁, x₂, ε₁, ε₂, ε₃, ε₄, hvc, hu₁, hu₂, hx₁, hx₂, E₁, E₂, E₃, E₄, hall,
    hedges, hd, -⟩ := (spider_oneCutP hout).frame hsat
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀⟩ := hd
  have hpX : PlainTerm (X : Term signature) := plainTerm_X
  have hpu := plainTerm_unitTerm
  have r01 := (oneCutP_rayRef_P (outs := outs) 1).trans rfl
  have r02 := (oneCutP_rayRef_P (outs := outs) 2).trans rfl
  have eq₁ := E₁.edgeHolds_iff (by rw [hvc]; exact r01) (by rw [hu₁]; exact oneCut_rayRef_wire_zero)
    hpu hpX
  have eq₂ := E₂.edgeHolds_iff (by rw [hvc]; exact r02) (by rw [hu₂]; exact oneCut_rayRef_wire_zero)
    hpu hpX
  have eq₃ := E₃.edgeHolds_iff (by rw [hu₁]; exact oneCut_rayRef_wire_one)
    (by rw [hx₁]; exact oneCut_rayRef_hub_zero) hpX hpX
  have eq₄ := E₄.edgeHolds_iff (by rw [hu₂]; exact oneCut_rayRef_wire_one)
    (by rw [hx₂]; exact oneCut_rayRef_hub_zero) hpX hpX
  obtain ⟨ξ₀, hξc, hξo⟩ : ∃ ξ : Fin δ.graph.vertexCount → Nat → Term signature,
      (∀ y, ξ vc y = .var y) ∧ ∀ v, v ≠ vc → ∀ y, ξ v y = unitTerm :=
    ⟨fun v y => if v = vc then .var y else unitTerm, fun y => ite_eq_left rfl,
      fun v hv y => ite_eq_right hv⟩
  have hξ₀ : δ.Solves ξ₀ := fun e => by
    rcases hedges e with rfl | rfl | rfl | rfl
    · rw [eq₁, subst_unitTerm]
      exact (hξo u₁ d₁.symm 0).symm
    · rw [eq₂, subst_unitTerm]
      exact (hξo u₂ d₂.symm 0).symm
    · rw [eq₃]
      exact (hξo u₁ d₁.symm 0).trans (hξo x₁ d₃.symm 0).symm
    · rw [eq₄]
      exact (hξo u₂ d₂.symm 0).trans (hξo x₂ d₄.symm 0).symm
  have hsP : ∀ p, (∃ x, (oneCutUnion 1 Fixtures.starP outs).rayRef 0 p = some x) ↔ p < 3 :=
    exists_rayRef_iff_of_list oneCutP_rayRef_P
  have hsW : ∀ p, (∃ x, (oneCutUnion 1 Fixtures.starP outs).rayRef 2 p = some x) ↔ p < 2 := by
    intro p
    constructor
    · rintro ⟨x, hx⟩
      rcases oneCutP_rayRef hx with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, hp, -⟩ | ⟨-, hp, -⟩ |
        ⟨hk, -⟩ | ⟨hk, -⟩ <;> omega
    · intro hp
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact ⟨_, oneCut_rayRef_wire_zero⟩
      · exact ⟨_, oneCut_rayRef_wire_one⟩
  have hsH : ∀ p, (∃ x, (oneCutUnion 1 Fixtures.starP outs).rayRef 1 p = some x) ↔
      p < outs.length + 1 := fun p => by
    rw [exists_rayRef_iff_of_list oneCut_rayRef_hub p, List.length_cons, List.length_map]
  refine ⟨δ.correct_of_solves hξ₀, vc, x₁, x₂, hvc, hx₁, hx₂, d₃, d₄, d₁₀,
    LinkDiagram.free_iff_of_edgeAt hvc hu₁ hu₂ hx₁ hx₂ E₁ E₂ E₃ E₄ hall hedges
      ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀⟩ hsP hsW hsW hsH hsH, fun u => ?_⟩
  have hs := δ.solves_solutionAt u
  have h₁ := (eq₁ _).mp (hs ε₁)
  have h₂ := (eq₂ _).mp (hs ε₂)
  have h₃ := (eq₃ _).mp (hs ε₃)
  have h₄ := (eq₄ _).mp (hs ε₄)
  rw [subst_unitTerm] at h₁ h₂
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hξ₀
  obtain ⟨y, hy, -⟩ := exists_var_of_subst_eq_var ((hμ vc 0).symm.trans (hξc 0))
  exact ⟨⟨y, hy⟩, (h₃.symm.trans h₁.symm), (h₄.symm.trans h₂.symm)⟩

/-- **Every execution of `δ_1 ∘ P` is `[+i(x), −o₀(⋆), −o₀(⋆), −o₁(⋆), −o₁(⋆)]`** (calibration;
ledger G1.D4; VDT report l. 218): it has one star, a variant of that one; by `P`'s one-cut spider,
whose class is one, and its output under a principal solution: `P`'s input at a variable, and each
copy occurrence's two outputs at `⋆`. -/
theorem copyP_execution {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.starP
      (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E) :
    ∃ o₀ : E.Occurrence, (∀ o, o = o₀) ∧ (E.starAt o₀).Variant
      (listStar [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (leafSite 3 .left) unitTerm,
        LocalisedStellar.siteRay false (leafSite 3 .left) unitTerm,
        LocalisedStellar.siteRay false (leafSite 3 .right) unitTerm,
        LocalisedStellar.siteRay false (leafSite 3 .right) unitTerm]) := by
  have hout : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by
    intro ℓ hℓ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hℓ
    rcases hℓ with rfl | rfl <;> decide
  obtain ⟨o₀, ho, δ, u, hsat, hv⟩ :=
    (spider_oneCutP hout).execution_unique (fun δ hδ => (oneCutP_frame hout hδ).1) hE
  obtain ⟨-, vc, x₁, x₂, hvc, hx₁, hx₂, d₁, d₂, d₃, hfree, hsol⟩ := oneCutP_frame hout hsat
  obtain ⟨⟨y, hy⟩, h₁, h₂⟩ := hsol u
  have hl : [(vc, 0), (x₁, 1), (x₂, 1), (x₁, 2), (x₂, 2)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, or_false, Prod.mk.injEq, d₁, d₂, d₃, d₃.symm,
      false_and, or_self, not_false_eq_true, List.not_mem_nil, List.nodup_nil, and_self]
    decide
  have hmem : ∀ v p, (v, p) ∈ [(vc, 0), (x₁, 1), (x₂, 1), (x₁, 2), (x₂, 2)] ↔
      ((∃ x, (oneCutUnion 1 Fixtures.starP [leafSite 3 .left, leafSite 3 .right]).rayRef
        (δ.map.vertex v) p = some x) ∧ ¬ δ.PortUsed v p) := fun v p => by
    rw [hfree v p]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq, List.length_cons,
      List.length_nil]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, by decide, by decide⟩)
      · exact .inr (.inr ⟨rfl, by decide, by decide⟩)
      · exact .inr (.inl ⟨rfl, by decide, by decide⟩)
      · exact .inr (.inr ⟨rfl, by decide, by decide⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, hp, hp'⟩ | ⟨rfl, hp, hp'⟩)
      · exact .inl ⟨rfl, rfl⟩
      · rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      · rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
        · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
        · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  refine ⟨o₀, ho, hv.trans ((δ.outputStar_variant_of_free u _ hl hmem).trans ?_)⟩
  have hcut : ∀ ℓ, ℓ = rootSite 0 ∨ ℓ = leafSite 3 .left ∨ ℓ = leafSite 3 .right →
      ¬ cutSites (.negAtom 1) (1, []) (2, []) ℓ := by
    rintro ℓ (rfl | rfl | rfl) <;> exact not_cutSites_oneCut (by decide) (by decide)
  have g₀ := (LinkDiagram.freezeRay_subst_getD u (v := vc) (p := 0) (t := X)
    (by rw [hvc]; exact (oneCutP_rayRef_P 0).trans rfl) (hcut _ (.inl rfl))
    (by show PlainTerm (δ.solutionAt u vc 0); rw [hy]; exact .var y)).trans
      (congrArg (LocalisedStellar.siteRay true (rootSite 0)) hy)
  have gx : ∀ {v : Fin δ.graph.vertexCount} {p : Nat} {ℓ : StableSite},
      δ.map.vertex v = 1 → δ.solutionAt u v 0 = unitTerm →
      (oneCutUnion 1 Fixtures.starP [leafSite 3 .left, leafSite 3 .right]).rayRef 1 p =
        some (LocalisedStellar.siteRay false ℓ X) →
      (ℓ = leafSite 3 .left ∨ ℓ = leafSite 3 .right) →
      LocalisedStellar.freezeRay (cutSites (.negAtom 1) (1, []) (2, []))
        (Term.subst (δ.solutionAt u v) (((oneCutUnion 1 Fixtures.starP
          [leafSite 3 .left, leafSite 3 .right]).rayRef (δ.map.vertex v) p).getD X)) =
        LocalisedStellar.siteRay false ℓ unitTerm := fun hv hs hr hℓ =>
    (LinkDiagram.freezeRay_subst_getD u (t := X) (by rw [hv]; exact hr) (hcut _ (.inr hℓ))
      (by show PlainTerm (δ.solutionAt u _ 0); rw [hs]; exact plainTerm_unitTerm)).trans
      (congrArg (LocalisedStellar.siteRay false _) hs)
  have r₁ : (oneCutUnion 1 Fixtures.starP [leafSite 3 .left, leafSite 3 .right]).rayRef 1 1 =
      some (LocalisedStellar.siteRay false (leafSite 3 .left) X) := (oneCut_rayRef_hub 1).trans rfl
  have r₂ : (oneCutUnion 1 Fixtures.starP [leafSite 3 .left, leafSite 3 .right]).rayRef 1 2 =
      some (LocalisedStellar.siteRay false (leafSite 3 .right) X) := (oneCut_rayRef_hub 2).trans rfl
  simp only [List.map_cons, List.map_nil]
  rw [g₀, gx hx₁ h₁ r₁ (.inl rfl), gx hx₂ h₂ r₁ (.inl rfl), gx hx₁ h₁ r₂ (.inr rfl),
    gx hx₂ h₂ r₂ (.inr rfl)]
  refine variant_listStar_var_head y _ fun r hr g => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact rename_siteRay_unitTerm g _ _

/-- **Every execution of `ε_1 ∘ P` is `[+i(x)]`** (calibration; ledger G1.D4; VDT report l. 218):
it has one star, a variant of that one; by `P`'s one-cut spider with the consumer as hub, whose
class is one, and its output under a principal solution, `P`'s input at a variable. -/
theorem discardP_execution {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.starP (discardStar (rootSite 2))
      E) :
    ∃ o₀ : E.Occurrence, (∀ o, o = o₀) ∧
      (E.starAt o₀).Variant (listStar [LocalisedStellar.siteRay true (rootSite 0) X]) := by
  have hout : ∀ ℓ ∈ ([] : List StableSite), ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 :=
    fun _ h => absurd h List.not_mem_nil
  rw [discardStar_eq_hub] at hE
  obtain ⟨o₀, ho, δ, u, hsat, hv⟩ :=
    (spider_oneCutP hout).execution_unique (fun δ hδ => (oneCutP_frame hout hδ).1) hE
  obtain ⟨-, vc, x₁, x₂, hvc, -, -, -, -, -, hfree, hsol⟩ := oneCutP_frame hout hsat
  obtain ⟨⟨y, hy⟩, -, -⟩ := hsol u
  have hmem : ∀ v p, (v, p) ∈ [(vc, 0)] ↔
      ((∃ x, (oneCutUnion 1 Fixtures.starP []).rayRef (δ.map.vertex v) p = some x) ∧
        ¬ δ.PortUsed v p) := fun v p => by
    rw [hfree v p]
    simp only [List.mem_singleton, Prod.mk.injEq, List.length_nil]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact .inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨-, hp, hp'⟩ | ⟨-, hp, hp'⟩)
      · exact ⟨rfl, rfl⟩
      · omega
      · omega
  refine ⟨o₀, ho, hv.trans ((δ.outputStar_variant_of_free u _
    (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    hmem).trans ?_)⟩
  have g₀ := (LinkDiagram.freezeRay_subst_getD u (v := vc) (p := 0) (t := X)
    (by rw [hvc]; exact (oneCutP_rayRef_P 0).trans rfl)
    (not_cutSites_oneCut (b := 1) (by decide) (by decide))
    (by show PlainTerm (δ.solutionAt u vc 0); rw [hy]; exact .var y)).trans
      (congrArg (LocalisedStellar.siteRay true (rootSite 0)) hy)
  simp only [List.map_cons, List.map_nil]
  rw [g₀]
  exact variant_listStar_var_head y [] fun r hr => absurd hr List.not_mem_nil

variable {ρ₀ ρ₁ : SiteRelocation}

/-- **The first copy of `P` in `(P ⅋ P) ∘ δ_1`** (calibration; ledger G1.D4): `+i₀(x)`, then
`−o₀(⋆)` twice, at the star `1`. -/
theorem copyCutP_rayRef_first (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left) (p : Nat) :
    (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef 1 p =
      [LocalisedStellar.siteRay true (leafSite 5 .left) X,
        LocalisedStellar.siteRay false (leafSite 3 .left) unitTerm,
        LocalisedStellar.siteRay false (leafSite 3 .left) unitTerm][p]? := by
  have e : Fixtures.starP.rayRef 0 p = [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) unitTerm,
      LocalisedStellar.siteRay false (rootSite 1) unitTerm][p]? :=
    (rayRef_ofList_listStar _ 0 p).trans (ite_eq_left rfl)
  rw [show (1 : Nat) = 4 * 0 + 1 from rfl, copyCut_rayRef_first]
  change (Fixtures.starP.mapRays ρ₀.ray).rayRef 0 p = _
  rw [RawConstellation.rayRef_mapRays, e, ← List.getElem?_map]
  simp only [List.map_cons, List.map_nil, LocalisedStellar.relocate_siteRay, hρ₀i, hρ₀o]

/-- **The second copy of `P` in `(P ⅋ P) ∘ δ_1`** (calibration; ledger G1.D4): `+i₁(x)`, then
`−o₁(⋆)` twice, at the star `3`. -/
theorem copyCutP_rayRef_second (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) (p : Nat) :
    (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef 3 p =
      [LocalisedStellar.siteRay true (leafSite 5 .right) X,
        LocalisedStellar.siteRay false (leafSite 3 .right) unitTerm,
        LocalisedStellar.siteRay false (leafSite 3 .right) unitTerm][p]? := by
  have e : Fixtures.starP.rayRef 0 p = [LocalisedStellar.siteRay true (rootSite 0) X,
      LocalisedStellar.siteRay false (rootSite 1) unitTerm,
      LocalisedStellar.siteRay false (rootSite 1) unitTerm][p]? :=
    (rayRef_ofList_listStar _ 0 p).trans (ite_eq_left rfl)
  rw [show (3 : Nat) = 4 * 0 + 3 from rfl, copyCut_rayRef_second]
  change (Fixtures.starP.mapRays ρ₁.ray).rayRef 0 p = _
  rw [RawConstellation.rayRef_mapRays, e, ← List.getElem?_map]
  simp only [List.map_cons, List.map_nil, LocalisedStellar.relocate_siteRay, hρ₁i, hρ₁o]

/-- **`P`'s rays in `(P ⅋ P) ∘ δ_1`** (calibration; ledger G1.D4): the copies of `P` at `1` and
`3`, `δ_1` at `0`, and the wires at `2` and `6`. -/
theorem copyCutP_rayRef (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) {k p : Nat} {x : Term signature}
    (h : (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef k p = some x) :
    (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (leafSite 5 .left) X) ∨
      (k = 1 ∧ (p = 1 ∨ p = 2) ∧ x = LocalisedStellar.siteRay false (leafSite 3 .left) unitTerm) ∨
      (k = 3 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (leafSite 5 .right) X) ∨
      (k = 3 ∧ (p = 1 ∨ p = 2) ∧
        x = LocalisedStellar.siteRay false (leafSite 3 .right) unitTerm) ∨
      (k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∨
      (k = 0 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (leafSite 4 .left) X) ∨
      (k = 0 ∧ p = 2 ∧ x = LocalisedStellar.siteRay false (leafSite 4 .right) X) ∨
      (k = 2 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (leafSite 4 .left) X) ∨
      (k = 2 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (leafSite 5 .left) X) ∨
      (k = 6 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (leafSite 4 .right) X) ∨
      (k = 6 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (leafSite 5 .right) X) := by
  rcases copyCut_rayRef_cases h with ⟨hk, h'⟩ | ⟨hk, h'⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · change (Fixtures.starP.mapRays ρ₀.ray).rayRef (k / 4) p = some x at h'
    rw [RawConstellation.rayRef_mapRays] at h'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := starP_rayRef hy
    · exact .inl ⟨by omega, rfl, by rw [LocalisedStellar.relocate_siteRay, hρ₀i]⟩
    · exact .inr (.inl ⟨by omega, .inl rfl, by rw [LocalisedStellar.relocate_siteRay, hρ₀o]⟩)
    · exact .inr (.inl ⟨by omega, .inr rfl, by rw [LocalisedStellar.relocate_siteRay, hρ₀o]⟩)
  · change (Fixtures.starP.mapRays ρ₁.ray).rayRef (k / 4) p = some x at h'
    rw [RawConstellation.rayRef_mapRays] at h'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := starP_rayRef hy
    · exact .inr (.inr (.inl ⟨by omega, rfl, by rw [LocalisedStellar.relocate_siteRay, hρ₁i]⟩))
    · exact .inr (.inr (.inr (.inl ⟨by omega, .inl rfl,
        by rw [LocalisedStellar.relocate_siteRay, hρ₁o]⟩)))
    · exact .inr (.inr (.inr (.inl ⟨by omega, .inr rfl,
        by rw [LocalisedStellar.relocate_siteRay, hρ₁o]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))))))))

/-- **`P`'s rays in `(P ⅋ P) ∘ δ_1`, by site and sign** (calibration; ledger G1.D4): each a site
ray at a plain payload; at each of the four cut sites, one ray of each sign, and at the others, rays
of one sign only. -/
theorem copyCutP_signed (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) {k p : Nat} {x : Term signature}
    (h : (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef k p = some x) :
    ∃ (b : Bool) (ℓ : StableSite) (t : Term signature), x = LocalisedStellar.siteRay b ℓ t ∧
      PlainTerm t ∧
      ((ℓ = leafSite 5 .left ∧ ((b = true ∧ k = 1 ∧ p = 0) ∨ (b = false ∧ k = 2 ∧ p = 1))) ∨
        (ℓ = leafSite 5 .right ∧ ((b = true ∧ k = 3 ∧ p = 0) ∨ (b = false ∧ k = 6 ∧ p = 1))) ∨
        (ℓ = leafSite 4 .left ∧ ((b = false ∧ k = 0 ∧ p = 1) ∨ (b = true ∧ k = 2 ∧ p = 0))) ∨
        (ℓ = leafSite 4 .right ∧ ((b = false ∧ k = 0 ∧ p = 2) ∨ (b = true ∧ k = 6 ∧ p = 0))) ∨
        (ℓ = leafSite 3 .left ∧ b = false) ∨ (ℓ = leafSite 3 .right ∧ b = false) ∨
        (ℓ = rootSite 0 ∧ b = true)) := by
  rcases copyCutP_rayRef hρ₀i hρ₀o hρ₁i hρ₁o h with ⟨hk, hp, rfl⟩ | ⟨hk, hp, rfl⟩ |
    ⟨hk, hp, rfl⟩ | ⟨hk, hp, rfl⟩ | ⟨hk, hp, rfl⟩ | ⟨hk, hp, rfl⟩ | ⟨hk, hp, rfl⟩ |
    ⟨hk, hp, rfl⟩ | ⟨hk, hp, rfl⟩ | ⟨hk, hp, rfl⟩ | ⟨hk, hp, rfl⟩
  · exact ⟨_, _, _, rfl, plainTerm_X, .inl ⟨rfl, .inl ⟨rfl, hk, hp⟩⟩⟩
  · exact ⟨_, _, _, rfl, plainTerm_unitTerm, .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩
  · exact ⟨_, _, _, rfl, plainTerm_X, .inr (.inl ⟨rfl, .inl ⟨rfl, hk, hp⟩⟩)⟩
  · exact ⟨_, _, _, rfl, plainTerm_unitTerm,
      .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))⟩
  · exact ⟨_, _, _, rfl, plainTerm_X, .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))⟩
  · exact ⟨_, _, _, rfl, plainTerm_X, .inr (.inr (.inl ⟨rfl, .inl ⟨rfl, hk, hp⟩⟩))⟩
  · exact ⟨_, _, _, rfl, plainTerm_X, .inr (.inr (.inr (.inl ⟨rfl, .inl ⟨rfl, hk, hp⟩⟩)))⟩
  · exact ⟨_, _, _, rfl, plainTerm_X, .inr (.inr (.inl ⟨rfl, .inr ⟨rfl, hk, hp⟩⟩))⟩
  · exact ⟨_, _, _, rfl, plainTerm_X, .inl ⟨rfl, .inr ⟨rfl, hk, hp⟩⟩⟩
  · exact ⟨_, _, _, rfl, plainTerm_X, .inr (.inr (.inr (.inl ⟨rfl, .inr ⟨rfl, hk, hp⟩⟩)))⟩
  · exact ⟨_, _, _, rfl, plainTerm_X, .inr (.inl ⟨rfl, .inr ⟨rfl, hk, hp⟩⟩)⟩

/-- **`(P ⅋ P) ∘ δ_1` is a spider** (calibration; ledger G1.D4): `δ_1` the centre, at its outputs
`1` and `2`, the wires `2` and `6`, and the two copies of `P`, `1` and `3`. -/
theorem spider_copyCutP (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    Spider (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP) 0 2 6 1 3 1 2 where
  links d := by
    obtain ⟨b, ℓ, t, hx, ht, hT⟩ :=
      copyCutP_signed hρ₀i hρ₀o hρ₁i hρ₁o (IndexedRay.rayRef_eq d.left)
    obtain ⟨b', ℓ', t', hx', ht', hT'⟩ :=
      copyCutP_signed hρ₀i hρ₀o hρ₁i hρ₁o (IndexedRay.rayRef_eq d.right)
    have hd : DualD d.left.value d.right.value := d.link
    rw [hx, hx'] at hd
    obtain ⟨hb, rfl, -⟩ := (LocalisedStellar.dual_siteRay_iff ht ht').mp hd
    clear hd hx hx' ht ht'
    unfold SpiderLink
    rcases hT with ⟨rfl, hT⟩ | ⟨rfl, hT⟩ | ⟨rfl, hT⟩ | ⟨rfl, hT⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;>
    rcases hT' with ⟨hs, hT'⟩ | ⟨hs, hT'⟩ | ⟨hs, hT'⟩ | ⟨hs, hT'⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩ |
      ⟨hs, rfl⟩ <;>
    first
      | exact absurd hs (by decide)
      | exact absurd hb (by decide)
      | (rcases hT with ⟨rfl, hk, hp⟩ | ⟨rfl, hk, hp⟩ <;>
          rcases hT' with ⟨rfl, hk', hp'⟩ | ⟨rfl, hk', hp'⟩ <;>
          first
            | exact absurd hb (by decide)
            | simp [hk, hp, hk', hp'])
  link₁ := exists_linkEdge_siteRay copyCut_rayRef_hub_one
    ((copyCut_rayRef_wire_l 0).trans rfl) plainTerm_X plainTerm_X (LocalisedStellar.unifiable_X _)
  link₂ := exists_linkEdge_siteRay copyCut_rayRef_hub_two
    ((copyCut_rayRef_wire_r 0).trans rfl) plainTerm_X plainTerm_X (LocalisedStellar.unifiable_X _)
  link₃ := exists_linkEdge_siteRay ((copyCut_rayRef_wire_l 1).trans rfl)
    ((copyCutP_rayRef_first hρ₀i hρ₀o 0).trans rfl) plainTerm_X plainTerm_X
    (LocalisedStellar.unifiable_X _)
  link₄ := exists_linkEdge_siteRay ((copyCut_rayRef_wire_r 1).trans rfl)
    ((copyCutP_rayRef_second hρ₁i hρ₁o 0).trans rfl) plainTerm_X plainTerm_X
    (LocalisedStellar.unifiable_X _)
  occurs k hk := by
    rcases copyCut_isSome hk with ⟨h4, hs⟩ | ⟨h4, hs⟩ | rfl | rfl | rfl
    · have : k / 4 = 0 := by
        cases hj : k / 4 with
        | zero => rfl
        | succ m =>
          rw [hj] at hs
          simp [Fixtures.starP, Fixtures.stars, RawConstellation.ofList] at hs
      exact .inr (.inr (.inr (.inl (by omega))))
    · have : k / 4 = 0 := by
        cases hj : k / 4 with
        | zero => rfl
        | succ m =>
          rw [hj] at hs
          simp [Fixtures.starP, Fixtures.stars, RawConstellation.ofList] at hs
      exact .inr (.inr (.inr (.inr (by omega))))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  ports := by decide
  apart := by decide
  legs h := absurd h (by decide)

/-- **The diagrams of `(P ⅋ P) ∘ δ_1`** (calibration; ledger G1.D4): every saturated diagram is
correct, its free ports are `δ_1`'s input and the outputs of the two copies of `P`, and under a
principal solution `δ_1`'s variable goes to a variable. -/
theorem copyCutP_frame (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right)
    {δ : LinkDiagram (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP) DualD} (hsat : δ.Saturated) :
    δ.Correct ∧ ∃ vc x₁ x₂ : Fin δ.graph.vertexCount, δ.map.vertex vc = 0 ∧
      δ.map.vertex x₁ = 1 ∧ δ.map.vertex x₂ = 3 ∧ vc ≠ x₁ ∧ vc ≠ x₂ ∧ x₁ ≠ x₂ ∧
      (∀ v p, ((∃ x, (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef (δ.map.vertex v) p = some x) ∧
          ¬ δ.PortUsed v p) ↔ (v = vc ∧ p = 0) ∨ (v = x₁ ∧ 0 < p ∧ p < 3) ∨
            (v = x₂ ∧ 0 < p ∧ p < 3)) ∧
      ∀ u : ScopedEquation.PrincipalFamilySolution δ.equation,
        ∃ y, δ.solutionAt u vc 0 = .var y := by
  obtain ⟨vc, u₁, u₂, x₁, x₂, ε₁, ε₂, ε₃, ε₄, hvc, hu₁, hu₂, hx₁, hx₂, E₁, E₂, E₃, E₄, hall,
    hedges, hd, -⟩ := (spider_copyCutP hρ₀i hρ₀o hρ₁i hρ₁o).frame hsat
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀⟩ := hd
  have hpX : PlainTerm (X : Term signature) := plainTerm_X
  have eq₁ := E₁.edgeHolds_iff (by rw [hvc]; exact copyCut_rayRef_hub_one)
    (by rw [hu₁]; exact (copyCut_rayRef_wire_l 0).trans rfl) hpX hpX
  have eq₂ := E₂.edgeHolds_iff (by rw [hvc]; exact copyCut_rayRef_hub_two)
    (by rw [hu₂]; exact (copyCut_rayRef_wire_r 0).trans rfl) hpX hpX
  have eq₃ := E₃.edgeHolds_iff (by rw [hu₁]; exact (copyCut_rayRef_wire_l 1).trans rfl)
    (by rw [hx₁]; exact (copyCutP_rayRef_first hρ₀i hρ₀o 0).trans rfl) hpX hpX
  have eq₄ := E₄.edgeHolds_iff (by rw [hu₂]; exact (copyCut_rayRef_wire_r 1).trans rfl)
    (by rw [hx₂]; exact (copyCutP_rayRef_second hρ₁i hρ₁o 0).trans rfl) hpX hpX
  have hξ₀ : δ.Solves fun _ y => .var y := fun e => by
    rcases hedges e with rfl | rfl | rfl | rfl
    · exact (eq₁ _).mpr rfl
    · exact (eq₂ _).mpr rfl
    · exact (eq₃ _).mpr rfl
    · exact (eq₄ _).mpr rfl
  have hsC : ∀ p, (∃ x, (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef 0 p = some x) ↔ p < 3 :=
    exists_rayRef_iff_of_list copyCut_rayRef_hub
  have hsW₁ : ∀ p, (∃ x, (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef 2 p = some x) ↔ p < 2 :=
    exists_rayRef_iff_of_list copyCut_rayRef_wire_l
  have hsW₂ : ∀ p, (∃ x, (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef 6 p = some x) ↔ p < 2 :=
    exists_rayRef_iff_of_list copyCut_rayRef_wire_r
  have hsH₁ : ∀ p, (∃ x, (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef 1 p = some x) ↔ p < 3 :=
    exists_rayRef_iff_of_list (copyCutP_rayRef_first hρ₀i hρ₀o)
  have hsH₂ : ∀ p, (∃ x, (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef 3 p = some x) ↔ p < 3 :=
    exists_rayRef_iff_of_list (copyCutP_rayRef_second hρ₁i hρ₁o)
  refine ⟨δ.correct_of_solves hξ₀, vc, x₁, x₂, hvc, hx₁, hx₂, d₃, d₄, d₁₀,
    LinkDiagram.free_iff_of_edgeAt hvc hu₁ hu₂ hx₁ hx₂ E₁ E₂ E₃ E₄ hall hedges
      ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀⟩ hsC hsW₁ hsW₂ hsH₁ hsH₂, fun u => ?_⟩
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hξ₀
  obtain ⟨y, hy, -⟩ := exists_var_of_subst_eq_var (hμ vc 0).symm
  exact ⟨y, hy⟩

/-- **Every execution of `(P ⅋ P) ∘ δ_1` is `[+i(x), −o₀(⋆), −o₀(⋆), −o₁(⋆), −o₁(⋆)]`**
(calibration; ledger G1.D4; VDT report l. 218): it has one star, a variant of that one; by the
spider `(P ⅋ P) ∘ δ_1`, whose class is one, and its output under a principal solution: `δ_1`'s
input at a variable, and the two copies' outputs. -/
theorem parCopyP_execution (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) {E : RawConstellation signature}
    (hE : WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
      (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
      (parTwice ρ₀ ρ₁ Fixtures.starP) E) :
    ∃ o₀ : E.Occurrence, (∀ o, o = o₀) ∧ (E.starAt o₀).Variant
      (listStar [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (leafSite 3 .left) unitTerm,
        LocalisedStellar.siteRay false (leafSite 3 .left) unitTerm,
        LocalisedStellar.siteRay false (leafSite 3 .right) unitTerm,
        LocalisedStellar.siteRay false (leafSite 3 .right) unitTerm]) := by
  obtain ⟨o₀, ho, δ, u, hsat, hv⟩ := (spider_copyCutP hρ₀i hρ₀o hρ₁i hρ₁o).execution_unique
    (fun δ hδ => (copyCutP_frame hρ₀i hρ₀o hρ₁i hρ₁o hδ).1) hE
  obtain ⟨-, vc, x₁, x₂, hvc, hx₁, hx₂, d₁, d₂, d₃, hfree, hsol⟩ :=
    copyCutP_frame hρ₀i hρ₀o hρ₁i hρ₁o hsat
  obtain ⟨y, hy⟩ := hsol u
  have hl : [(vc, 0), (x₁, 1), (x₁, 2), (x₂, 1), (x₂, 2)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, or_false, Prod.mk.injEq, d₁, d₂, d₃, false_and,
      or_self, not_false_eq_true, List.not_mem_nil, List.nodup_nil, and_self]
    decide
  have hmem : ∀ v p, (v, p) ∈ [(vc, 0), (x₁, 1), (x₁, 2), (x₂, 1), (x₂, 2)] ↔
      ((∃ x, (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef (δ.map.vertex v) p = some x) ∧
        ¬ δ.PortUsed v p) := fun v p => by
    rw [hfree v p]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, by decide, by decide⟩)
      · exact .inr (.inl ⟨rfl, by decide, by decide⟩)
      · exact .inr (.inr ⟨rfl, by decide, by decide⟩)
      · exact .inr (.inr ⟨rfl, by decide, by decide⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, hp, hp'⟩ | ⟨rfl, hp, hp'⟩)
      · exact .inl ⟨rfl, rfl⟩
      · rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
        · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
        · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
  refine ⟨o₀, ho, hv.trans ((δ.outputStar_variant_of_free u _ hl hmem).trans ?_)⟩
  have g₀ := (LinkDiagram.freezeRay_subst_getD u (v := vc) (p := 0) (t := X)
    (by rw [hvc]; exact copyCut_rayRef_hub 0) (not_cutSites_par (a := 0) (.inr (.inr rfl)))
    (by show PlainTerm (δ.solutionAt u vc 0); rw [hy]; exact .var y)).trans
      (congrArg (LocalisedStellar.siteRay true (rootSite 0)) hy)
  have gx : ∀ {v : Fin δ.graph.vertexCount} {k p : Nat} {ℓ : StableSite},
      δ.map.vertex v = k →
      (copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef k p =
        some (LocalisedStellar.siteRay false ℓ unitTerm) →
      (ℓ = leafSite 3 .left ∨ ℓ = leafSite 3 .right) →
      LocalisedStellar.freezeRay (cutSites (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, []))
        (Term.subst (δ.solutionAt u v) (((copyCutUnion 0 ρ₀ ρ₁ Fixtures.starP).rayRef
          (δ.map.vertex v) p).getD X)) = LocalisedStellar.siteRay false ℓ unitTerm :=
    fun hv hr hℓ =>
      (LinkDiagram.freezeRay_subst_getD u (t := unitTerm) (by rw [hv]; exact hr)
        (not_cutSites_par (hℓ.elim .inl fun h => .inr (.inl h)))
        (by rw [subst_unitTerm]; exact plainTerm_unitTerm)).trans
        (congrArg (LocalisedStellar.siteRay false _) (subst_unitTerm _))
  simp only [List.map_cons, List.map_nil]
  rw [g₀, gx hx₁ ((copyCutP_rayRef_first hρ₀i hρ₀o 1).trans rfl) (.inl rfl),
    gx hx₁ ((copyCutP_rayRef_first hρ₀i hρ₀o 2).trans rfl) (.inl rfl),
    gx hx₂ ((copyCutP_rayRef_second hρ₁i hρ₁o 1).trans rfl) (.inr rfl),
    gx hx₂ ((copyCutP_rayRef_second hρ₁i hρ₁o 2).trans rfl) (.inr rfl)]
  refine variant_listStar_var_head y _ fun r hr g => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact rename_siteRay_unitTerm g _ _

/-- **DT's `P` satisfies both laws on the nose and is no member** (calibration; ledger G1.D4; DT
report l. 83; VDT report ll. 217–223, claim 4f): `Fixtures.fixtureP`. The shape, typing, H3_c,
`P_sh` and `P × P` clauses are `universeOne_starP`, `not_rcShaped_starP`,
`placedTestsC_pointDiscardTest`, `not_arrowSequent_starP`, `not_h3c_starP`, `not_psh_starP` and
`not_prodTwice_starP`; under `HMGU`, the three cut unions are spiders whose saturated diagrams are
correct, so they have executions (`Spider.exists_execution`), and every execution has one star, a
variant of the expected one (`copyP_execution`, `parCopyP_execution`, `discardP_execution`), so
any two are `~ps` (`plainSiteEquivalent_of_unique`). -/
theorem Fixtures.fixtureP_holds : Fixtures.fixtureP := by
  have hout₁ : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by
    intro ℓ hℓ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hℓ
    rcases hℓ with rfl | rfl <;> decide
  have hout₀ : ∀ ℓ ∈ ([] : List StableSite), ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 :=
    fun _ h => absurd h List.not_mem_nil
  refine ⟨universeOne_starP, fun κ a b ha hb => ⟨not_rcShaped_starP ha,
    placedTestsC_pointDiscardTest ha hb, not_arrowSequent_starP ha hb⟩, not_h3c_starP _,
    not_psh_starP, fun hMGU ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o =>
      ⟨⟨?_, ?_, fun E₁ E₂ hE₁ hE₂ => ?_⟩, ?_, fun E hE => ?_⟩, not_prodTwice_starP⟩
  · exact (spider_oneCutP hout₁).exists_execution (fun δ hδ => (oneCutP_frame hout₁ hδ).1) hMGU _
  · exact (spider_copyCutP hρ₀i hρ₀o hρ₁i hρ₁o).exists_execution
      (fun δ hδ => (copyCutP_frame hρ₀i hρ₀o hρ₁i hρ₁o hδ).1) hMGU _
  · obtain ⟨o₁, ho₁, hv₁⟩ := copyP_execution hE₁
    obtain ⟨o₂, ho₂, hv₂⟩ := parCopyP_execution hρ₀i hρ₀o hρ₁i hρ₁o hE₂
    exact plainSiteEquivalent_of_unique ho₁ ho₂ (hv₁.trans hv₂.symm)
  · rw [discardStar_eq_hub]
    exact (spider_oneCutP hout₀).exists_execution (fun δ hδ => (oneCutP_frame hout₀ hδ).1) hMGU _
  · obtain ⟨o, ho, hv⟩ := discardP_execution hE
    rw [listStar_singleton] at hv
    refine plainSiteEquivalent_of_unique ho (o' := ⟨0, rfl⟩) (fun x => Subtype.ext ?_) hv
    have h := RawConstellation.ofList_isSome_iff.mp x.property
    simp only [List.length_cons, List.length_nil] at h
    show x.val = 0
    omega

end PLaws

/-! ## Regression: a fresh output of a singleton type -/

/-- **A singleton-type fresh output: its copy pairs are `≃_c` but neither `~E` nor `~ps`**
(calibration; ledger G1.D4; the review of #493, §3: "A variable permutation cannot identify the
two fresh images that the pre-copy side separates", at a singleton sort too; the review of #490's
suite, "a singleton-sort fresh output (observational copy yes but literal determinacy no)"):
`[+i(x), −o(v)]` at `1 → 1`, with principal unifiers. Both composites have executions; every two
are `≃_c` (`calFreshArrow_unit`), and no two are `~E`, nor `~ps`, since the arrow is not literally
determinate (`parPair_erasedEquivalent_iff`, `parPair_plainSiteEquivalent_iff`), although the
fresh variable `v` has one value. -/
theorem calFreshArrow_literal (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
        (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
      (∃ E₂, WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
        (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
        (parTwice ρ₀ ρ₁ calFreshArrow) E₂) ∧
      ∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ calFreshArrow) E₂ →
        EquivC ((Location.single (S := genSignature) (rootSite 0) .one).union
            ((Location.single (S := genSignature) (leafSite 3 .left) .one).union
              (Location.single (S := genSignature) (leafSite 3 .right) .one))) E₁ E₂ ∧
          ¬ LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂ := by
  have ha : calKappa .one .one 0 = some (CaseSort.one : CaseSort genSignature.Base) := rfl
  have hb : calKappa .one .one 1 = some (CaseSort.one : CaseSort genSignature.Base) := rfl
  have hf := calFreshArrow_rcShaped .one
  have hne : ∃ k, (calFreshArrow k).isSome = true := ⟨0, rfl⟩
  obtain ⟨hE₁, hE₂⟩ := parPair_executions hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb
    hf hne hρ₀i hρ₀o hρ₁i hρ₁o
  refine ⟨hE₁, hE₂, fun E₁ E₂ h₁ h₂ => ⟨(calFreshArrow_unit hMGU hρ₀i hρ₀o hρ₁i hρ₁o).1 E₁ E₂ h₁ h₂,
    fun h => ?_, fun h => ?_⟩⟩
  · exact not_determinate_calFreshArrow
      ((parPair_erasedEquivalent_iff ha hb hf hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mp h)
  · exact not_determinate_calFreshArrow
      ((parPair_plainSiteEquivalent_iff ha hb hf hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mp h).2

/-- **A singleton-type fresh output in `×` form: its copy triples are `≃_c` but neither `~E` nor
`~ps`** (calibration; ledger G1.D4; the review of #499, 4(c): "the singleton fresh product fixture
once R1× is proved"; the review of #507, 4(a): "singleton fresh output gives EquivC but neither ~E
nor ~ps"): `[+i(x), −o(v)]` at `1 → 1`, at `copyLawProduct`'s cuts and sites.
- *Existence*, with principal unifiers: `Diag_1 ∘ f`, an `f × f` and `(f × f) ∘ Diag_1` have
  executions (`copyLawProduct_executions`).
- *Every triple*, with no `HMGU`: every execution `E₁` of `Diag_1 ∘ f`, every `f × f` and every
  execution `E₂` of `(f × f) ∘ Diag_1` are `≃_c`, `R_f` being functional, since `v` has one value
  (`prodPair_equivC_iff`, `functional_of_freshOutputsOneValue`); and neither `~E` nor `~ps`, the
  arrow not being literally determinate (`prodPair_erasedEquivalent_iff`,
  `prodPair_plainSiteEquivalent_iff`): `E₁` repeats `v`'s image in both coordinates of its output,
  and `E₂` keeps the two images apart, at a singleton sort too. -/
theorem calFreshArrow_prod :
    (HMGU → (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
        (diagStar (rootSite 2) (rootSite 3)) E₁) ∧
      ∃ F E₂, ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          calFreshArrow F ∧
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂) ∧
      ∀ E₁ F E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          calFreshArrow F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        EquivC (diagLoc (S := genSignature) .one .one) E₁ E₂ ∧
          ¬ LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂ := by
  have ha : calKappa .one .one 0 = some (CaseSort.one : CaseSort genSignature.Base) := rfl
  have hb : calKappa .one .one 1 = some (CaseSort.one : CaseSort genSignature.Base) := rfl
  have hf := calFreshArrow_rcShaped .one
  have hne : ∃ k, Occurs calFreshArrow k := ⟨0, rfl⟩
  obtain ⟨hcti, hcto⟩ := arrowLocation_isCaseTyped ha hb
  have hfun := functional_of_freshOutputsOneValue hcti hcto (arrowShape_of_rcShaped ha hb hf)
    hf.splits freshOutputsOneValue_calFreshArrow
  refine ⟨fun hMGU => ?_, fun E₁ F E₂ h₁ hF h₂ => ⟨?_, fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨⟨hE₁, -⟩, ⟨F, hF⟩, hE₂ex⟩ := copyLawProduct_executions hMGU SortOracle.gen
      SortCode.gen sortInhabited_gen ha hb hf hne
    obtain ⟨⟨E₂, hE₂⟩, -⟩ := hE₂ex F hF
    exact ⟨hE₁, F, E₂, hF, hE₂⟩
  · exact (prodPair_equivC_iff SortOracle.gen SortCode.gen sortInhabited_gen ha hb hf hne h₁ hF
      h₂).mpr hfun
  · exact not_determinate_calFreshArrow ((prodPair_erasedEquivalent_iff SortOracle.gen SortCode.gen
      sortInhabited_gen ha hb hf hne h₁ hF h₂).mp h)
  · exact not_determinate_calFreshArrow ((prodPair_plainSiteEquivalent_iff SortOracle.gen
      SortCode.gen sortInhabited_gen ha hb hf hne h₁ hF h₂).mp h).2

/-! ## Regression: a fresh output of type `1 + 1` -/

/-- **A fresh output of type `1 + 1` in `×` form: its copy triples are neither `≃_c`, nor `~E`, nor
`~ps`** (calibration; ledger G1.D4; the review of #499, 4(c): "a negative nonfunctional product
fixture (fresh Bool output)"; the review of #507, 4(a): "fresh Bool output fails all three"; DT
report ll. 24–25, Study 8's counterexample): `[+i(x), −o(v)]` at `1 → 1 + 1`, at
`copyLawProduct`'s cuts and sites.
- *Existence*, with principal unifiers: `Diag_{1+1} ∘ f`, an `f × f` and `(f × f) ∘ Diag_1` have
  executions (`copyLawProduct_executions`).
- *Every triple*, with no `HMGU`: every execution `E₁` of `Diag_{1+1} ∘ f`, every `f × f` and every
  execution `E₂` of `(f × f) ∘ Diag_1` are not `≃_c`, `R_f` relating `⋆` to both values of `1 + 1`
  (`prodPair_equivC_iff`, `freshOutputsOneValue_of_functional`,
  `not_freshOutputsOneValue_calFreshArrow`); and neither `~E` nor `~ps`, the arrow not being
  literally determinate (`prodPair_erasedEquivalent_iff`, `prodPair_plainSiteEquivalent_iff`,
  through `freshOutputsOneValue_of_determinate`). The per-pair form makes the failure of `≃_c` hold
  of every triple, not only of some. -/
theorem calFreshArrow_two_prod :
    (HMGU → (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
        (diagStar (rootSite 2) (rootSite 3)) E₁) ∧
      ∃ F E₂, ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          calFreshArrow F ∧
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂) ∧
      ∀ E₁ F E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          calFreshArrow F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        ¬ EquivC (diagLoc (S := genSignature) .one (.sum .one .one)) E₁ E₂ ∧
          ¬ LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂ := by
  have ha : calKappa .one (.sum .one .one) 0 =
      some (CaseSort.one : CaseSort genSignature.Base) := rfl
  have hb : calKappa .one (.sum .one .one) 1 =
      some (CaseSort.sum .one .one : CaseSort genSignature.Base) := rfl
  have hf := calFreshArrow_rcShaped (.sum .one .one)
  have hne : ∃ k, Occurs calFreshArrow k := ⟨0, rfl⟩
  have hnd : ¬ Determinate (arrowLocation (calKappa .one (.sum .one .one)) 0 1)
      (arrowPlacement 0 1) calFreshArrow := fun h =>
    not_freshOutputsOneValue_calFreshArrow (freshOutputsOneValue_of_determinate ha hb hf h)
  refine ⟨fun hMGU => ?_, fun E₁ F E₂ h₁ hF h₂ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨⟨hE₁, -⟩, ⟨F, hF⟩, hE₂ex⟩ := copyLawProduct_executions hMGU SortOracle.gen
      SortCode.gen sortInhabited_gen ha hb hf hne
    obtain ⟨⟨E₂, hE₂⟩, -⟩ := hE₂ex F hF
    exact ⟨hE₁, F, E₂, hF, hE₂⟩
  · exact not_freshOutputsOneValue_calFreshArrow (freshOutputsOneValue_of_functional SortOracle.gen
      ((prodPair_equivC_iff SortOracle.gen SortCode.gen sortInhabited_gen ha hb hf hne h₁ hF
        h₂).mp h))
  · exact hnd ((prodPair_erasedEquivalent_iff SortOracle.gen SortCode.gen sortInhabited_gen ha hb
      hf hne h₁ hF h₂).mp h)
  · exact hnd ((prodPair_plainSiteEquivalent_iff SortOracle.gen SortCode.gen sortInhabited_gen ha
      hb hf hne h₁ hF h₂).mp h).2

/-! ## Regression: a determinate arrow with two stars -/

section TwoStars

/-- **The identity on `1 + 1` by cases**, `[+i(inl(x)), −o(inl(x))]` and `[+i(inr(x)),
−o(inr(x))]` (calibration; ledger G1.D4): a pad-free determinate arrow with two stars, whose
guards are apart. -/
def calSplitIdentity : RawConstellation signature :=
  Fixtures.stars [[Fixtures.plusRay (rootSite 0) (inlTerm X),
      Fixtures.minusRay (rootSite 1) (inlTerm X)],
    [Fixtures.plusRay (rootSite 0) (inrTerm X), Fixtures.minusRay (rootSite 1) (inrTerm X)]]

/-- **The rays of the identity by cases** (calibration; ledger G1.D4). -/
theorem calSplitIdentity_rayRef {k p : Nat} {x : Term signature}
    (h : calSplitIdentity.rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inlTerm X)) ∨
      (k = 0 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) (inlTerm X)) ∨
      (k = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) (inrTerm X)) ∨
      (k = 1 ∧ p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) (inrTerm X)) := by
  match k, p, h with
  | 0, 0, h => exact .inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
  | 0, 1, h => exact .inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩)
  | 1, 0, h => exact .inr (.inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩))
  | 1, 1, h => exact .inr (.inr (.inr ⟨rfl, rfl, (Option.some.inj h).symm⟩))
  | 0, n + 2, h => exact absurd h (by simp [calSplitIdentity, Fixtures.stars,
      RawConstellation.ofList, RawConstellation.rayRef, listStar]; intro h; omega)
  | 1, n + 2, h => exact absurd h (by simp [calSplitIdentity, Fixtures.stars,
      RawConstellation.ofList, RawConstellation.rayRef, listStar]; intro h; omega)
  | k + 2, p, h => exact absurd h (by simp [calSplitIdentity, Fixtures.stars,
      RawConstellation.ofList, RawConstellation.rayRef])

theorem occurs_calSplitIdentity {k : Nat} (hk : Occurs calSplitIdentity k) : k = 0 ∨ k = 1 := by
  match k, hk with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | k + 2, hk => exact absurd hk (by simp [Occurs, calSplitIdentity, Fixtures.stars,
      RawConstellation.ofList])

/-- **`inl(x)` and `inr(y)` do not unify** (calibration; ledger G1.D4). -/
theorem not_unifiable_inl_inr : ¬ LocalisedStellar.Unifiable (inlTerm X : Term signature)
    (inrTerm X) := fun ⟨α, β, h⟩ =>
  ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide) h

/-- **The identity by cases is R_c-admissible at `1 + 1 → 1 + 1`** (calibration; ledger G1.D4):
arrow-shaped, typed, with disjoint guards (`rcShaped_of_arrowShape`), and determinate, each
output payload being its input payload (`determinate_iff_outputs`). -/
theorem calSplitIdentity_rcAdmissible {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    RcAdmissible κ (arrowPlacement a b) calSplitIdentity := by
  have hsh : RcShaped κ (arrowPlacement a b) calSplitIdentity := by
    refine rcShaped_of_arrowShape ha hb ⟨fun {k p c ℓ u} h => ?_, fun k hk => ?_,
      fun k hk => ?_, fun {k p p' c ℓ u u'} h h' => ?_⟩ (fun k s hs => ?_) ⟨2, fun k hk => ?_⟩
      ⟨0, rfl⟩ fun {k k' p p' π π'} hne h h' => ?_
    · rcases calSplitIdentity_rayRef h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
        obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj e
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
    · rcases occurs_calSplitIdentity hk with rfl | rfl
      · exact ⟨0, _, rfl⟩
      · exact ⟨0, _, rfl⟩
    · rcases occurs_calSplitIdentity hk with rfl | rfl
      · exact ⟨1, _, rfl⟩
      · exact ⟨1, _, rfl⟩
    · rcases calSplitIdentity_rayRef h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ |
          ⟨rfl, rfl, e⟩ <;>
        rcases calSplitIdentity_rayRef h' with ⟨h₁, rfl, e'⟩ | ⟨h₁, rfl, e'⟩ | ⟨h₁, rfl, e'⟩ |
          ⟨h₁, rfl, e'⟩ <;>
        first
          | rfl
          | exact absurd h₁ (by decide)
          | exact absurd ((LocalisedStellar.siteRay_inj e).1.symm.trans
              (LocalisedStellar.siteRay_inj e').1) (by decide)
    · have hk : Occurs calSplitIdentity k := by
        unfold Occurs
        rw [hs]
        rfl
      refine ⟨fun n => if n = 0 then some .one else none, fun j => ?_⟩
      rcases occurs_calSplitIdentity hk with rfl | rfl <;>
        obtain rfl := Option.some.inj hs.symm <;>
        match j with
        | ⟨0, _⟩ => exact .inl ⟨true, rootSite 0, _, rfl, arrowLocation_sites.mpr (.inl rfl),
            .inl ⟨.sum .one .one, arrowLocation_sortAt_input.trans ha,
              by first
                | exact .inl (.var ⟨rfl, sortInhabited_gen _⟩)
                | exact .inr (.var ⟨rfl, sortInhabited_gen _⟩)⟩⟩
        | ⟨1, _⟩ => exact .inl ⟨false, rootSite 1, _, rfl, arrowLocation_sites.mpr (.inr rfl),
            .inl ⟨.sum .one .one, arrowLocation_sortAt_output.trans hb,
              by first
                | exact .inl (.var ⟨rfl, sortInhabited_gen _⟩)
                | exact .inr (.var ⟨rfl, sortInhabited_gen _⟩)⟩⟩
    · rcases occurs_calSplitIdentity hk with rfl | rfl <;> decide
    · rcases calSplitIdentity_rayRef h with ⟨rfl, -, e⟩ | ⟨-, -, e⟩ | ⟨rfl, -, e⟩ | ⟨-, -, e⟩ <;>
        rcases calSplitIdentity_rayRef h' with ⟨rfl, -, e'⟩ | ⟨-, -, e'⟩ | ⟨rfl, -, e'⟩ |
          ⟨-, -, e'⟩ <;>
        first
          | exact absurd rfl hne
          | exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
          | exact absurd (LocalisedStellar.siteRay_inj e').1 (by decide)
          | (obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e
             obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e'
             first
               | exact not_unifiable_inl_inr
               | exact fun hu => not_unifiable_inl_inr hu.symm)
  refine ⟨hsh, (determinate_iff_outputs ha hb hsh).mpr fun k p q π t hp hq x hx => ?_⟩
  rcases calSplitIdentity_rayRef hp with ⟨rfl, -, e⟩ | ⟨-, -, e⟩ | ⟨rfl, -, e⟩ | ⟨-, -, e⟩ <;>
    rcases calSplitIdentity_rayRef hq with ⟨-, -, e'⟩ | ⟨h₁, -, e'⟩ | ⟨-, -, e'⟩ | ⟨h₁, -, e'⟩ <;>
    first
      | exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
      | exact absurd (LocalisedStellar.siteRay_inj e').1 (by decide)
      | exact absurd h₁ (by decide)
      | (obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e
         obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj e'
         exact hx)

/-- **A determinate arrow with two stars satisfies the copy law in both forms** (calibration;
ledger G1.D4; the review of #493, §4: "a multi-star determinate product case"): the identity on
`1 + 1` by cases, with principal unifiers. In `×` form, every execution of `Diag_2 ∘ f` is `≃_c` to
every execution of `(f × f) ∘ Diag_2`, for every `f × f`, whose joint refinement pairs the two
stars in all four ways before the diagonal cut keeps two (`copy_law_product`); in `⅋` form, every
two executions are `~ps` (`parPair_plainSiteEquivalent_iff`), the arrow being pad-free and
literally determinate. R1's `×` pair on the nose is not claimed. -/
theorem calSplitIdentity_copy (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∀ E₁ F E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calSplitIdentity
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          calSplitIdentity F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        EquivC ((Location.single (rootSite 0) Fixtures.two).union
          (Location.single (rootSite 3) (.prod Fixtures.two Fixtures.two))) E₁ E₂) ∧
      ∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calSplitIdentity
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ calSplitIdentity) E₂ →
        LocalisedStellar.PlainSiteEquivalent E₁ E₂ := by
  have ha : calKappa Fixtures.two Fixtures.two 0 = some Fixtures.two := rfl
  have hb : calKappa Fixtures.two Fixtures.two 1 = some Fixtures.two := rfl
  have hadm := calSplitIdentity_rcAdmissible ha hb
  have hne : ∃ k, (calSplitIdentity k).isSome = true := ⟨0, rfl⟩
  have hpad : PadFree calSplitIdentity := fun k p r hr => by
    rcases calSplitIdentity_rayRef hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact LocalisedStellar.siteRay_not_plain
  exact ⟨(copy_law_product hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb
      hadm.toRcShaped hne).mpr (functional_of_rcAdmissible ha hb hadm),
    fun E₁ E₂ h₁ h₂ => (parPair_plainSiteEquivalent_iff ha hb hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i
      hρ₁o h₁ h₂).mpr ⟨hpad, hadm.determinate⟩⟩

/-- **A determinate arrow with two stars in `×` form: four occurrences of `f × f`, two final
residual occurrences, and every triple `≃_c`, `~E` and `~ps`** (calibration; ledger G1.D4; the
review of #499, 4(c): "Strengthen calSplitIdentity_copy with a 4-occurrence F and 2-occurrence
diagonal-output regression, existence separately"; the review of #507, 4(a): "explicit existence
and counts for a two-star determinate f (four F occurrences, two final residual occurrences) with
both ~E and ~ps"): the identity on `1 + 1` by cases, at `copyLawProduct`'s cuts and sites.
- *Existence*, with principal unifiers: `Diag_2 ∘ f`, an `f × f` and `(f × f) ∘ Diag_2` have
  executions (`copyLawProduct_executions`).
- *Four occurrences of every `f × f`*, with no `HMGU`: one for each ordered pair of the two stars,
  the one through the stars `k` and `l` in their joint normal form, the four distinct, and no other
  (`prodTwice_bijection`): the joint refinement pairs the stars in all four ways.
- *Two final residual occurrences*: every execution of `Diag_2 ∘ f` has exactly two, one through
  each star (`diagOut_bijection`), and so has every execution of `(f × f) ∘ Diag_2`, for every
  `f × f`, the diagonal cut keeping, of the four, the two that pair a star with itself
  (`diagIn_bijection`).
- *Every triple*: every execution `E₁` of `Diag_2 ∘ f`, every `f × f` and every execution `E₂` of
  `(f × f) ∘ Diag_2` are `≃_c` (`prodPair_equivC_iff`), `~E` (`prodPair_erasedEquivalent_iff`) and
  `~ps` (`prodPair_plainSiteEquivalent_iff`), the arrow being pad-free and literally
  determinate. -/
theorem calSplitIdentity_prod :
    (HMGU → (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) calSplitIdentity
        (diagStar (rootSite 2) (rootSite 3)) E₁) ∧
      ∃ F E₂, ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          calSplitIdentity F ∧
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂) ∧
      (∀ F, ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          calSplitIdentity F →
        ∃ c₀₀ c₀₁ c₁₀ c₁₁ : F.Occurrence,
          JointStarNF calSplitIdentity 0 0 (F.starAt c₀₀) ∧
          JointStarNF calSplitIdentity 0 1 (F.starAt c₀₁) ∧
          JointStarNF calSplitIdentity 1 0 (F.starAt c₁₀) ∧
          JointStarNF calSplitIdentity 1 1 (F.starAt c₁₁) ∧
          c₀₀ ≠ c₀₁ ∧ c₀₀ ≠ c₁₀ ∧ c₀₀ ≠ c₁₁ ∧ c₀₁ ≠ c₁₀ ∧ c₀₁ ≠ c₁₁ ∧ c₁₀ ≠ c₁₁ ∧
          ∀ c, c = c₀₀ ∨ c = c₀₁ ∨ c = c₁₀ ∨ c = c₁₁) ∧
      (∀ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) calSplitIdentity
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ∃ o₀ o₁ : E₁.Occurrence, DiagOutNF calSplitIdentity 0 (E₁.starAt o₀) ∧
          DiagOutNF calSplitIdentity 1 (E₁.starAt o₁) ∧ o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁) ∧
      (∀ F E₂, ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          calSplitIdentity F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        ∃ o₀ o₁ : E₂.Occurrence, DiagInNF calSplitIdentity 0 (E₂.starAt o₀) ∧
          DiagInNF calSplitIdentity 1 (E₂.starAt o₁) ∧ o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁) ∧
      ∀ E₁ F E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calSplitIdentity
          (diagStar (rootSite 2) (rootSite 3)) E₁ →
        ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
          calSplitIdentity F →
        WiredCutExecution (.negAtom 0) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E₂ →
        EquivC (diagLoc Fixtures.two Fixtures.two) E₁ E₂ ∧
          LocalisedStellar.ErasedEquivalent E₁ E₂ ∧ LocalisedStellar.PlainSiteEquivalent E₁ E₂ := by
  have ha : calKappa Fixtures.two Fixtures.two 0 = some Fixtures.two := rfl
  have hb : calKappa Fixtures.two Fixtures.two 1 = some Fixtures.two := rfl
  have hadm := calSplitIdentity_rcAdmissible ha hb
  have hf := hadm.toRcShaped
  have hne : ∃ k, Occurs calSplitIdentity k := ⟨0, rfl⟩
  have hpad : PadFree calSplitIdentity := fun k p r hr => by
    rcases calSplitIdentity_rayRef hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact LocalisedStellar.siteRay_not_plain
  -- the two stars of `f`
  let k₀ : calSplitIdentity.Occurrence := ⟨0, rfl⟩
  let k₁ : calSplitIdentity.Occurrence := ⟨1, rfl⟩
  have hk : ∀ k : calSplitIdentity.Occurrence, k = k₀ ∨ k = k₁ := fun k => by
    rcases occurs_calSplitIdentity k.property with h | h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext h)
  have hk₀₁ : k₀ ≠ k₁ := fun h => absurd (congrArg Subtype.val h) (by decide)
  -- an execution keyed one to one by the two stars has two occurrences, one through each
  have two : ∀ {X : RawConstellation signature} {N : Nat → RawStar signature → Prop}
      (e : IndexBijection X.Occurrence calSplitIdentity.Occurrence),
      (∀ o (k : calSplitIdentity.Occurrence), e.forward o = k ↔ N k.val (X.starAt o)) →
      ∃ o₀ o₁ : X.Occurrence, N 0 (X.starAt o₀) ∧ N 1 (X.starAt o₁) ∧ o₀ ≠ o₁ ∧
        ∀ o, o = o₀ ∨ o = o₁ := by
    intro X N e he
    refine ⟨e.backward k₀, e.backward k₁, (he _ k₀).mp (e.rightInv k₀),
      (he _ k₁).mp (e.rightInv k₁), fun h => hk₀₁ (e.backward_injective h), fun o => ?_⟩
    rcases hk (e.forward o) with h | h
    · exact .inl (by rw [← h, e.leftInv])
    · exact .inr (by rw [← h, e.leftInv])
  refine ⟨fun hMGU => ?_, fun F hF => ?_, fun E₁ h₁ => ?_, fun F E₂ hF h₂ => ?_,
    fun E₁ F E₂ h₁ hF h₂ => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨⟨hE₁, -⟩, ⟨F, hF⟩, hE₂ex⟩ := copyLawProduct_executions hMGU SortOracle.gen
      SortCode.gen sortInhabited_gen ha hb hf hne
    obtain ⟨⟨E₂, hE₂⟩, -⟩ := hE₂ex F hF
    exact ⟨hE₁, F, E₂, hF, hE₂⟩
  · obtain ⟨e, he⟩ := prodTwice_bijection SortOracle.gen SortCode.gen sortInhabited_gen ha hb hf
      hne hF
    have hback : ∀ c k l, e.forward c = (k, l) → c = e.backward (k, l) := fun c k l h => by
      rw [← h, e.leftInv]
    refine ⟨e.backward (k₀, k₀), e.backward (k₀, k₁), e.backward (k₁, k₀), e.backward (k₁, k₁),
      (he _ k₀ k₀).mp (e.rightInv _), (he _ k₀ k₁).mp (e.rightInv _),
      (he _ k₁ k₀).mp (e.rightInv _), (he _ k₁ k₁).mp (e.rightInv _),
      fun h => hk₀₁ (congrArg Prod.snd (e.backward_injective h)),
      fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
      fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
      fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
      fun h => hk₀₁ (congrArg Prod.fst (e.backward_injective h)),
      fun h => hk₀₁ (congrArg Prod.snd (e.backward_injective h)), fun c => ?_⟩
    rcases hk (e.forward c).1 with h₁ | h₁ <;> rcases hk (e.forward c).2 with h₂ | h₂
    · exact .inl (hback c _ _ (Prod.ext h₁ h₂))
    · exact .inr (.inl (hback c _ _ (Prod.ext h₁ h₂)))
    · exact .inr (.inr (.inl (hback c _ _ (Prod.ext h₁ h₂))))
    · exact .inr (.inr (.inr (hback c _ _ (Prod.ext h₁ h₂))))
  · obtain ⟨e, he⟩ := diagOut_bijection SortOracle.gen SortCode.gen sortInhabited_gen ha hb hf hne
      h₁
    exact two (N := DiagOutNF calSplitIdentity) e he
  · obtain ⟨e, he⟩ := diagIn_bijection SortOracle.gen SortCode.gen sortInhabited_gen ha hb hf hne
      hF h₂
    exact two (N := DiagInNF calSplitIdentity) e he
  · exact (prodPair_equivC_iff SortOracle.gen SortCode.gen sortInhabited_gen ha hb hf hne h₁ hF
      h₂).mpr (functional_of_rcAdmissible ha hb hadm)
  · exact (prodPair_erasedEquivalent_iff SortOracle.gen SortCode.gen sortInhabited_gen ha hb hf hne
      h₁ hF h₂).mpr hadm.determinate
  · exact (prodPair_plainSiteEquivalent_iff SortOracle.gen SortCode.gen sortInhabited_gen ha hb hf
      hne h₁ hF h₂).mpr ⟨hpad, hadm.determinate⟩

end TwoStars

end TranscendentalSyntax.MLL.CaseTyped
