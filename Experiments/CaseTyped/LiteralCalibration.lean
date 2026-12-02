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
