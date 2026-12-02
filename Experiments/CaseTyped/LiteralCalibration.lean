import Experiments.CaseTyped.ProductExecutions
import Experiments.CaseTyped.ProductCopyLaw
import Experiments.CaseTyped.LiteralCopyLaw
import Experiments.CaseTyped.ProductLiteralCopyLaw
import Experiments.CaseTyped.DeterminacyCalibration

/-!
# R_c⁺: the literal copy law's calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves D-5's fixture `fixturePaddedIdentity`, the
clauses of `fixtureP` that the shapes settle, and the regressions the review of #493 names.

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
  (`not_arrowSequent_starP`); and there is no `P × P`, unconditionally (`not_prodTwice_starP`):
  `P ∘ π₁` is a hub chain (`upArrow_starP`), and the class of any of its executions through `P`'s
  star keeps both of `P`'s outputs free, so its star, a variant, is no arrow star.
- *Two regressions*: a singleton-type fresh output, `[+i(x), −o(v)]` at `1 → 1`, has copy pairs
  that are `≃_c` but neither `~E` nor `~ps` (`calFreshArrow_literal`); and a determinate arrow with
  two stars, the identity on `1 + 1` by cases (`calSplitIdentity`, R_c-admissible:
  `calSplitIdentity_rcAdmissible`), satisfies the copy law in `×` form up to `≃_c`, for every
  `f × f`, whose joint refinement pairs its stars in all four ways, and in `⅋` form on the nose
  (`calSplitIdentity_copy`).

**Source contract.** DT's final report l. 83 and ll. 335–340; VDT's final report l. 25, ll.
198–205 (the padded identity) and ll. 217–223 (claim 4f, `P`). The review of #493, §4: "The
sequent test's consumer has two partners in P's star, violating H3c(iii); this failure is
independent of HMGU. The negative ProdTwice statement is unconditional ... the supposed execution
supplies its own witness"; "Reuse #492's calibration via equality or a presentation lemma instead
of redoing its membership proof"; "A singleton-fresh-output literal/erasure negative case ... and a
multi-star determinate product case are useful proof-phase regressions".

**What is not claimed.** `fixtureP`'s copy and discard laws on the nose, which need `P`'s
diagrams classified directly, repeated hub and consumer occurrences included; so `fixtureP` is not
proved here. VDT's minimality of `P`, an enumeration.

**Choices made here.** The padded identity is reached through #492's datum by an equality
(`idArrowPadded_eq`), and its admissibility re-run at any `κ`, `a`, `b` with #492's one-star
lemmas (`rcShaped_calOneStar`, `calArrowStar_typed`). `P`'s H3_c failure uses the unifiable
disjunct of `D_c`, so it holds at every location; its non-membership follows at
`arrowLocation κ a b`.

**Choice.** The padded identity's admissibility and laws (`idArrowPadded_admissible`,
`idArrowPadded_par`, `idArrowPadded_prod`, `Fixtures.fixturePaddedIdentity_holds`),
`not_prodTwice_starP`,
`calFreshArrow_literal` and the two-star arrow's laws (`calSplitIdentity_copy`) use
`Classical.choice`, through `copyLaw_holds`, IC6 and the executions. `P`'s rays, shape, typing,
H3_c and `P_sh` failures, the sequent test and non-membership, the padded identity's equality and
pad, `upArrow_starP`, and the two-star arrow's rays, guards and admissibility use none.

**Ledger** (plan §4). Scope: base. Calibration: the theorems here and `calSplitIdentity` (G1.D4).
Support: `starP_rayRef`, `starP_rayRef_output`, `calSplitIdentity_rayRef`,
`occurs_calSplitIdentity` (S0.sequent), `not_unifiable_inl_inr` (S0.H3c), `upArrow_starP`
(S0.exec) and `point_caseType_one` (S0.pres). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ProductExecutions`, for the projections' hub chain and the two-site
locations (`upChain`, `projCut`, `union_single_sortAt_left`); `CaseTyped.ProductCopyLaw`, for the
copy law in `×` form (`copy_law_product`); `CaseTyped.LiteralCopyLaw`, for R1's
`⅋` pair per pair (`parPair_plainSiteEquivalent_iff`, `parPair_erasedEquivalent_iff`,
`parPair_executions`); `CaseTyped.ProductLiteralCopyLaw`, for R1's `×` pair per pair and the class
ray forms (`prodPair_plainSiteEquivalent_iff`, `prodPair_erasedEquivalent_iff`, `diagIn_padFree`,
`padFree_of_diagOut`); `CaseTyped.DeterminacyCalibration`, #492's calibration (`calPaddedIdentity`,
`calFreshArrow`, `calFreshArrow_unit`). No calibration module of another wave is imported but
#492's, as the review asks.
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
diagrams, and those of `(P ⅋ P) ∘ δ_1`, are classified here directly, by connectedness, static saturation and
ray injectivity, the repeated wire and hub occurrences included: each union links a centre at two
ports to a wire, and each wire to an end (`Spider`); every saturated diagram is then the five
vertices and four links of one frame (`Spider.frame`), and any two are isomorphic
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

end TwoStars

end TranscendentalSyntax.MLL.CaseTyped
