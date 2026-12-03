import Experiments.CaseTyped.ContextualCongruenceLawsCalibration
import Experiments.CaseTyped.PerStarPairingCalibration
import Experiments.CaseTyped.PairingContextProofs

/-!
# R_c⁺: contexts with pairing, calibration over both halves of the product-context pair

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module joins two calibrations of one pair of arrows, the
pair of the product-context note (7357204609): its rectangle side, in
`CaseTyped.ContextualCongruenceLawsCalibration` (#533), and its pairing side, in
`CaseTyped.PerStarPairingCalibration` (#532). It is the "dedicated integration calibration over
both" that the review of #533 allows, so that neither calibration imports the other and no theory
module imports a calibration. It also holds the fixtures of the invariant for contexts with
pairing (`CaseTyped.PairingContexts`, proved in `CaseTyped.PairingContextProofs`), all on that
one pair. Nothing imports this module.

**What it proves.**
- *The bridges* (`calIdentityLR_eq_calDiagSplit`, `calThreePoints_eq_calTriple`): #533's two row
  tables are #532's, by `rfl`. The two branches wrote the same pair under two names.
- *The joined statement* (`calPairingContext_joined`), at #532's typing `calCtxTyping` (the atoms
  `0 : 2`, `1 : 2 × 2` and `2 : 1`), for `F` the identity star with the star `l ↦ r`
  (`calDiagSplit`) and `F′` the three stars `l ↦ l`, `l ↦ r` and `r ↦ r` (`calTriple`):
  - `F` and `F′` are context-equivalent (`ContextEquiv`), as arrows `2 → 2`, with no `HMGU`;
  - neither is a member of `⊢ 2^⊥, 2`;
  - every pairing of `F` with the identity, and every pairing of `F′` with it, is a per-star arrow
    `2 → 2 × 2`;
  - for every such pair of pairings `P` and `P′`, and all selected composites through the generic
    point `⋆ ↦ x` in front and the diagonal guard `pair(y, y) ↦ ⋆` behind: the one from `P` is a
    member of `⊢ 1^⊥, 1`, the one from `P′` fails every test, and the two are not `≃_c`;
  - so, where those composites exist, `P` and `P′` are not equivalent in two-sided contexts
    (`TwoSidedContextEquiv`), the fourth clause of `ContextEquiv`'s definition, and so are not
    context-equivalent;
  - existence, apart, under `HMGU`: the pairings, and for every pair of pairings the four
    composites; so, under `HMGU`, no pairing of `F` with the identity is context-equivalent to a
    pairing of `F′` with it.

  **What this shows, exactly:** pairing with the identity does not preserve `ContextEquiv`, on
  these two ill-split per-star arrows. `ContextEquiv` reads contexts built by selected composition
  alone; a context that also pairs with a fixed arrow separates two arrows that it identifies.
- *(J1) is strict* (`Fixtures.fixtureJointHittingStrict_holds`, the fixture of
  `CaseTyped.PairingContexts`): the pair has the same capped hitting function on rectangles and
  not on joint patterns; at the diagonal `pair(x, x)` one star of `F` hits, and two of `F′`.
- *The reading context at the diagonal is #532's* (`calIdRow_eq_oneStarArrow`,
  `calPoint_eq_oneStarArrow`, `calDiagGuard_eq_oneStarArrow`, by `rfl`), and the general reading
  (J5) at the fixture gives its two verdicts (`calPairingContext_read`): a member for `F`, and a
  constellation that fails every test for `F′`, for every selected execution.
- *Some atom of a product sort is needed* (`calNoProductAtom_greatest`): at a typing with an
  atom of sort `1` and none of a product sort (`calNoProductTyping`), under `HMGU`, context
  equivalence on per-star arrows is kept by the four formers, the pairing ones having nowhere to
  land, and relates `F` and `F′`, which do not have `SameJointHitting`. So the greatest clause
  of (J6) fails at such a typing. That its atom must be of sort `B × A` is not shown.
- *The one-hole contexts with pairing refine `ContextEquiv` strictly*
  (`calPairingContext_strict`): `F` and `F′` are context-equivalent, and under `HMGU` they are
  not equivalent in the one-hole contexts with pairing (`PairingContextEquiv`).

**Source contract.**
- The review of #533 (review 6166037431), item 8: "I compared the actual definitions:
  calIdentityLR and calThreePoints (848–857) have the same rowTable bodies, in the same order, as
  #532's calDiagSplit and calTriple … The intended bridges should be rfl; add actual Lean checks in
  a downstream module after both merge. Use calCtxTyping from #532 and one coherent typed
  assignment including unit and product endpoints. State a single theorem combining ContextEquiv
  with existence (HMGU) and ALL supplied outcomes of the pairing context, hence failure of
  preservation of ContextEquiv under pairing with identity (using the composition context in the
  definition). No need to wait for a full grammar or characterization to prove this
  noncongruence." And item 10: "Avoid a reverse import of a calibration into theory: shared F/F'
  definitions or a dedicated integration calibration over both."
- The review of #532 (review 6165622414), item 7: "Combine the two halves before claiming
  noncongruence … Use ONE shared owner for F/F' (or prove literal equality of the presentations
  in both modules), import the #526 follow-up and this calibration in a downstream module, and
  state the actual ContextEquiv + separating expanded-context theorem with explicit existence
  under HMGU, including all-witness outcomes … the two inputs are ill-split and need not be arrow
  members … Do not infer failure of pairing congruence on CaseHom, or a new invariant theorem
  merely from the fixture."
- The product-context note, #58 record 7357204609, ll. 25–34, "A smallest separated pair".
- The two halves: `calIdentityLR_threePoints` (`CaseTyped.ContextualCongruenceLawsCalibration`)
  and `calPairing_diagonalContext` (`CaseTyped.PerStarPairingCalibration`), whose statements are
  not changed.
- The brief of this step (porter C2, wave 6 of #58's C3 programme), item 1: the clauses of the
  joined theorem and their order; item 2, (J1): "F, F′ of item 1 have SameHitting and not
  SameJointHitting, at the diagonal"; (J5): "This is #532's fixture with the diagonal replaced by
  any W"; (J6): "Say which clauses take HMGU and which an atom of sort 1".
- The review of #533, item 8: "define the expanded one-hole context relation and prove strict
  refinement"; the review of #532, item 7: "A minimal counterexample is enough for strict
  refinement if the expanded grammar includes the old contexts".

**What is not claimed.**
- Anything about the case-defined arrows. Neither `F` nor `F′` is a member, and on the
  case-defined arrows pairing respects `≃_c` (#519's `pairing_congr`): nothing here bears on it.
- A general statement: every theorem here is about one pair of arrows. The general statements
  are `CaseTyped.PairingContexts`'s, proved in `CaseTyped.PairingContextProofs`.
- That an atom of sort `1` is needed for (J5) or (J6), or that the product atom must be of sort
  `B × A`: only that some atom of a product sort is needed is shown. An atom of sort `A × B`
  supports the pairing in the other order, and other product atoms may suffice.
- A category, a quotient type or an identity type, anything about univalence, anything about
  coproducts, or a context with more than one hole.
- The product-context note's class counts (120 against 124, and the others). They are computed
  in a bounded abstract model, which is not Lean; nothing here checks them.
- A count of shadow classes: the verdict on `F′`'s composite is the universe's split condition
  (`not_psh_of_not_splitsWellShaped`), as in #532.

**Choices made here.**
- *The typing* is `calCtxTyping` throughout. `F` and `F′` are read as arrows `2 → 2` at its atoms
  `0` and `0`, the one atom of sort `2`; their pairings stand at `0` and `1`, the point at `2` and
  `0`, the guard at `1` and `2`, and the composites at `2` and `2`.
- *The pairing* is the ordinary `PairingExecution`, as in #532's fixture. Both factors have a
  star, so it is the selected pairing (`selectedPairingExecution_iff`).
- *The clause of `ContextEquiv` that fails* is named in the statement: the two-sided one, with the
  generic point as left context and the diagonal guard as right context, bracketed to the left as
  `TwoSidedContextEquiv` is.
- *"Neither is a member"* is a clause of the theorem, so that the docstring's scope is checked.
- *The theorem is stated on #532's names*; the bridges carry #533's results to them.
- *`calPairingContext_read` is on the selected pairing*, as (J5) is; it is the ordinary one
  there. It recovers the two verdicts of #532's fixture, and not its occurrences or guards.
- *The typing with no atom of a product sort* is the smallest that has an atom of sort `2` and
  one of sort `1`: the atoms `0 : 2` and `1 : 1`.

**Choice.** Four of the eleven public declarations use `Classical.choice`:
`calPairingContext_joined`, `calPairingContext_read`, `calNoProductAtom_greatest` and
`calPairingContext_strict`, through `ContextEquiv`, `PairingExecution`,
`SelectedCompositeExecution` and `SelectedPairingExecution`, whose definitions depend on it, and
through the theorems they apply. The five bridges and
`Fixtures.fixtureJointHittingStrict_holds` use `propext` and `Quot.sound` at most, and
`calNoProductTyping` no axiom.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here: nothing. Calibration,
proved: `calIdentityLR_eq_calDiagSplit`, `calThreePoints_eq_calTriple`,
`calIdRow_eq_oneStarArrow`, `calPoint_eq_oneStarArrow`, `calDiagGuard_eq_oneStarArrow` and
`Fixtures.fixtureJointHittingStrict_holds` (G1.comp, given S0.*); `calPairingContext_read`
(G1.comp, given S0.*, S1.syntax and S1.wire); `calPairingContext_joined`,
`calNoProductAtom_greatest` and `calPairingContext_strict` (G1.comp, given S0.*, S1.syntax,
S1.wire and L.hMGU); with the data `calNoProductTyping` (G1.comp).

**Imports.** `CaseTyped.ContextualCongruenceLawsCalibration`, for the rectangle side
(`calIdentityLR`, `calThreePoints`, `calIdentityLR_threePoints`, `calIdentityLR_sameHitting`,
`starRelates_calIdentityLR_iff`, `starRelates_calThreePoints_iff`); through it
`CaseTyped.ContextualCongruenceProofs` (`exists_selected_perStar`, `keyedJoin_of_selected`),
`CaseTyped.ContextualCongruenceLaws` (`contextEquiv_greatestCongruence`) and
`CaseTyped.Members` (`rcShaped_of_arrowSequent`, `arrowSequent_of_equivC`).
`CaseTyped.PerStarPairingCalibration`, for the pairing side (`calDiagSplit`, `calTriple`,
`calIdRow`, `calPoint`, `calDiagGuard`, `calCtxTyping`, `calPairing_diagonalContext`); through it
`CaseTyped.ProductPairing` (`pairing_execution_perStarArrow`).
`CaseTyped.PairingContextProofs`, for the general statements (`jointWindowRead_holds`,
`pairingContextCompleteness_holds`, `PairingContexts.instanceSet_pair_iff`). The first two are
calibration modules, and this is one: no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The bridges -/

/-- **#533's `F` is #532's** (calibration; ledger G1.comp, given S0.*; the review of #533, item 8:
"calIdentityLR and calThreePoints … have the same rowTable bodies, in the same order, as #532's
calDiagSplit and calTriple … The intended bridges should be rfl"): the table of the rows `(x, x)`
and `(l, r)`, written once in each calibration. By `rfl`. -/
theorem calIdentityLR_eq_calDiagSplit : calIdentityLR = calDiagSplit := rfl

/-- **#533's `F′` is #532's** (calibration; ledger G1.comp, given S0.*; the review of #533, item
8): the table of the rows `(l, l)`, `(l, r)` and `(r, r)`. By `rfl`. -/
theorem calThreePoints_eq_calTriple : calThreePoints = calTriple := rfl

/-! ## The joined statement -/

/-- **Pairing with the identity does not preserve context equivalence, on the pair of the
product-context note** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU;
the review of #533, item 8: "State a single theorem combining ContextEquiv with existence (HMGU)
and ALL supplied outcomes of the pairing context, hence failure of preservation of ContextEquiv
under pairing with identity (using the composition context in the definition)"; the review of
#532, item 7: "state the actual ContextEquiv + separating expanded-context theorem with explicit
existence under HMGU, including all-witness outcomes"). At `calCtxTyping`, with `F` the identity
star with the star `l ↦ r` (`calDiagSplit`) and `F′` the three stars `l ↦ l`, `l ↦ r` and `r ↦ r`
(`calTriple`), read as arrows `2 → 2` at the atom `0`:
1. *`F` and `F′` are context-equivalent* (`ContextEquiv`): `≃_c`, and equivalent in every left,
   right and two-sided context of per-star arrows, for every selected execution of each side. No
   `HMGU`. This is #533's `calIdentityLR_threePoints`, through the bridges.
2. *Neither is a member* of `⊢ 2^⊥, 2`: both have ill-shaped splits.
3. *Every pairing* of `F` with the identity, and every pairing of `F′` with it
   (`PairingExecution`), is a per-star arrow `2 → 2 × 2`, at the atoms `0` and `1`
   (`pairing_execution_perStarArrow`).
4. *Every execution of the context:* for every pairing `P` of `F` and `P′` of `F′` with the
   identity, every selected composite `Q` of the generic point then `P` and `Q′` of it then `P′`,
   and every selected composite `E` of `Q` then the diagonal guard and `E′` of `Q′` then it: `E`
   is a member of `⊢ 1^⊥, 1`, `E′` fails every test, and `E` and `E′` are not `≃_c`. The first two
   are #532's `calPairing_diagonalContext`; a member is `≃_c` to members only
   (`arrowSequent_of_equivC`), and a member's splits are well-shaped (`rcShaped_of_arrowSequent`).
5. *So `P` and `P′` are not context-equivalent, where those composites exist:* they are then not
   equivalent in two-sided contexts (`TwoSidedContextEquiv`), which is the fourth clause of
   `ContextEquiv`'s definition, the left context being the generic point `1 → 2` and the right
   one the diagonal guard `2 × 2 → 1`.
6. *Existence, apart, under `HMGU`:* a pairing of each of `F` and `F′` with the identity; and,
   for every such `P` and `P′`, the four composites (`exists_selected_perStar`). So, under `HMGU`,
   no pairing of `F` with the identity is context-equivalent to a pairing of `F′` with it.

**What this shows:** pairing with the identity does not preserve `ContextEquiv`, on these two
ill-split per-star arrows. Neither is a member (clause 2). Nothing follows for the case-defined
arrows, where pairing respects `≃_c` (#519). No invariant for contexts with pairing is derived
from this one context, and the product-context note's class counts are not checked here. -/
theorem calPairingContext_joined :
    ContextEquiv calCtxTyping 0 0 calDiagSplit calTriple ∧
    (¬ arrowSequent calCtxTyping 0 0 calDiagSplit ∧ ¬ arrowSequent calCtxTyping 0 0 calTriple) ∧
    ((∀ P, PairingExecution 0 calDiagSplit calIdRow P → PerStarArrow calCtxTyping 0 1 P) ∧
      ∀ P', PairingExecution 0 calTriple calIdRow P' → PerStarArrow calCtxTyping 0 1 P') ∧
    (∀ P P' Q Q' E E', PairingExecution 0 calDiagSplit calIdRow P →
      PairingExecution 0 calTriple calIdRow P' →
      SelectedCompositeExecution 0 calPoint P Q → SelectedCompositeExecution 0 calPoint P' Q' →
      SelectedCompositeExecution 1 Q calDiagGuard E →
      SelectedCompositeExecution 1 Q' calDiagGuard E' →
        arrowSequent calCtxTyping 2 2 E ∧ (∀ T, ¬ PSh (arrowLocation calCtxTyping 2 2) E' T) ∧
          ¬ EquivC (arrowLocation calCtxTyping 2 2) E E') ∧
    (∀ P P', PairingExecution 0 calDiagSplit calIdRow P →
      PairingExecution 0 calTriple calIdRow P' →
      (∃ Q Q' E E', SelectedCompositeExecution 0 calPoint P Q ∧
        SelectedCompositeExecution 0 calPoint P' Q' ∧
        SelectedCompositeExecution 1 Q calDiagGuard E ∧
        SelectedCompositeExecution 1 Q' calDiagGuard E') →
        ¬ TwoSidedContextEquiv calCtxTyping 0 1 P P' ∧ ¬ ContextEquiv calCtxTyping 0 1 P P') ∧
    (HMGU → (∃ P, PairingExecution 0 calDiagSplit calIdRow P) ∧
      (∃ P', PairingExecution 0 calTriple calIdRow P') ∧
      ∀ P P', PairingExecution 0 calDiagSplit calIdRow P →
        PairingExecution 0 calTriple calIdRow P' →
        (∃ Q Q' E E', SelectedCompositeExecution 0 calPoint P Q ∧
          SelectedCompositeExecution 0 calPoint P' Q' ∧
          SelectedCompositeExecution 1 Q calDiagGuard E ∧
          SelectedCompositeExecution 1 Q' calDiagGuard E') ∧
          ¬ ContextEquiv calCtxTyping 0 1 P P') := by
  -- the rectangle side, at the atom `0` of `calCtxTyping`, through the bridges
  obtain ⟨-, -, -, hCE, -, -, hsw, hsw', -, -⟩ :=
    calIdentityLR_threePoints (κ := calCtxTyping) (a := 0) (b := 0) rfl rfl
  -- the pairing side
  obtain ⟨hex, hone, htwo⟩ := calPairing_diagonalContext
  have hid := calIdRow_perStarArrow
  have hper : ∀ {F P : RawConstellation signature},
      PerStarArrow (arrowTyping Fixtures.two Fixtures.two) 0 1 F → (∃ k, Occurs F k) →
      PairingExecution 0 F calIdRow P → PerStarArrow calCtxTyping 0 1 P := fun hF hne hP =>
    (pairing_execution_perStarArrow SortOracle.gen SortCode.gen sortInhabited_gen rfl rfl hF hne
      rfl rfl hid ⟨0, rfl⟩ (κ := calCtxTyping) rfl rfl hP).1
  have hperF := fun P => hper (P := P) calDiagSplit_perStarArrow ⟨0, rfl⟩
  have hperF' := fun P => hper (P := P) calTriple_perStarArrow ⟨0, rfl⟩
  -- every execution of the context: a member against a constellation that fails every test
  have hsep : ∀ P P' Q Q' E E', PairingExecution 0 calDiagSplit calIdRow P →
      PairingExecution 0 calTriple calIdRow P' →
      SelectedCompositeExecution 0 calPoint P Q → SelectedCompositeExecution 0 calPoint P' Q' →
      SelectedCompositeExecution 1 Q calDiagGuard E →
      SelectedCompositeExecution 1 Q' calDiagGuard E' →
        arrowSequent calCtxTyping 2 2 E ∧ (∀ T, ¬ PSh (arrowLocation calCtxTyping 2 2) E' T) ∧
          ¬ EquivC (arrowLocation calCtxTyping 2 2) E E' := by
    intro P P' Q Q' E E' hP hP' hQ hQ' hE hE'
    obtain ⟨-, -, hm⟩ := hone P Q E hP hQ hE
    obtain ⟨-, -, hsp, hno⟩ := htwo P' Q' E' hP' hQ' hE'
    exact ⟨hm, hno, fun heq => hsp (rcShaped_of_arrowSequent (A := .one) (B := .one) rfl rfl
      (arrowSequent_of_equivC (A := .one) (B := .one) rfl rfl hm heq.symm)).splits⟩
  -- so the two-sided clause of `ContextEquiv` fails, where the composites exist
  have hnot : ∀ P P', PairingExecution 0 calDiagSplit calIdRow P →
      PairingExecution 0 calTriple calIdRow P' →
      (∃ Q Q' E E', SelectedCompositeExecution 0 calPoint P Q ∧
        SelectedCompositeExecution 0 calPoint P' Q' ∧
        SelectedCompositeExecution 1 Q calDiagGuard E ∧
        SelectedCompositeExecution 1 Q' calDiagGuard E') →
        ¬ TwoSidedContextEquiv calCtxTyping 0 1 P P' ∧ ¬ ContextEquiv calCtxTyping 0 1 P P' := by
    rintro P P' hP hP' ⟨Q, Q', E, E', hQ, hQ', hE, hE'⟩
    have h2 : ¬ TwoSidedContextEquiv calCtxTyping 0 1 P P' := fun hT =>
      (hsep P P' Q Q' E E' hP hP' hQ hQ' hE hE').2.2
        (hT 2 2 .one .one rfl rfl calPoint calDiagGuard calPoint_perStarArrow
          calDiagGuard_perStarArrow Q Q' E E' hQ hQ' hE hE')
    exact ⟨h2, fun hce => h2 hce.2.2.2⟩
  -- existence of the context's composites, for a supplied pairing
  have hexC : HMGU → ∀ {P : RawConstellation signature}, PerStarArrow calCtxTyping 0 1 P →
      ∃ Q E, SelectedCompositeExecution 0 calPoint P Q ∧
        SelectedCompositeExecution 1 Q calDiagGuard E := fun hMGU {P} hP => by
    obtain ⟨Q, hQ⟩ := exists_selected_perStar hMGU (κ := calCtxTyping) (a := 2) (b := 0) (c := 1)
      rfl rfl rfl calPoint_perStarArrow hP
    have hQp := (keyedJoin_of_selected (κ := calCtxTyping) (a := 2) (b := 0) (c := 1) rfl rfl rfl
      calPoint_perStarArrow hP hQ).1
    obtain ⟨E, hE⟩ := exists_selected_perStar hMGU (κ := calCtxTyping) (a := 2) (b := 1) (c := 2)
      rfl rfl rfl hQp calDiagGuard_perStarArrow
    exact ⟨Q, E, hQ, hE⟩
  refine ⟨hCE,
    ⟨fun hm => hsw (rcShaped_of_arrowSequent (A := Fixtures.two) (B := Fixtures.two) rfl rfl
        hm).splits,
      fun hm => hsw' (rcShaped_of_arrowSequent (A := Fixtures.two) (B := Fixtures.two) rfl rfl
        hm).splits⟩,
    ⟨hperF, hperF'⟩, hsep, hnot, fun hMGU => ?_⟩
  obtain ⟨⟨P, -, -, hP, -, -⟩, ⟨P', -, -, hP', -, -⟩⟩ := hex hMGU
  refine ⟨⟨P, hP⟩, ⟨P', hP'⟩, fun P P' hP hP' => ?_⟩
  obtain ⟨Q, E, hQ, hE⟩ := hexC hMGU (hperF P hP)
  obtain ⟨Q', E', hQ', hE'⟩ := hexC hMGU (hperF' P' hP')
  exact ⟨⟨Q, Q', E, E', hQ, hQ', hE, hE'⟩,
    (hnot P P' hP hP' ⟨Q, Q', E, E', hQ, hQ', hE, hE'⟩).2⟩

/-! ## (J1) is strict: the pair at the diagonal -/

namespace Fixtures

/-- **Fixture, proved: the pair of the product-context note has one hitting function on
rectangles and two on joint patterns** (calibration; ledger G1.comp, given S0.*; the statement
`Fixtures.fixtureJointHittingStrict`): `SameHitting` is #533's `calIdentityLR_sameHitting`, the
two tables being `calIdentityLR` and `calThreePoints` by definition. At the diagonal `pair(x, x)`
a pair inside the pattern has equal components (`PairingContexts.instanceSet_pair_iff`): the
identity star of `F` has `(l, l)` there and its star `l ↦ r` has nothing, while the stars
`l ↦ l` and `r ↦ r` of `F′` both have a pair there (`starRelates_calIdentityLR_iff`,
`starRelates_calThreePoints_iff`). So one star of `F` hits the diagonal, and two of `F′`. No
execution enters, and no choice. -/
theorem fixtureJointHittingStrict_holds : fixtureJointHittingStrict := by
  intro κ a b ha hb
  have hl : IsValue genSignature two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature two (inrTerm unitTerm) := .inr .unit
  have hX : InT genSignature (genericCtx two) two X := inT_genericPoint (sortInhabited_gen two)
  -- the diagonal's window: the pairs of one value of `2` with itself
  have hdiag : ∀ {c : Term signature}, IsValue genSignature two c →
      InstanceSet genSignature (genericCtx two) (pairTerm X X) (pairTerm c c) := fun {c} hc => by
    obtain ⟨σ, hσ, hσ0⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen two) c).mpr hc
    exact PairingContexts.instanceSet_pair_iff.mpr ⟨σ, hσ, hσ0, hσ0⟩
  have heq : ∀ {x z : Term signature},
      InstanceSet genSignature (genericCtx two) (pairTerm X X) (pairTerm x z) → x = z :=
    fun {x z} h => by
      obtain ⟨σ, -, h₁, h₂⟩ := PairingContexts.instanceSet_pair_iff.mp h
      exact h₁.symm.trans h₂
  have hF0 : StarHitsJointWindow κ a b calIdentityLR (genericCtx two) (pairTerm X X) 0 :=
    ⟨_, _, hdiag hl, (starRelates_calIdentityLR_iff ha hb _ _ _).mpr (.inl ⟨rfl, hl, rfl⟩)⟩
  have hF'0 : StarHitsJointWindow κ a b calThreePoints (genericCtx two) (pairTerm X X) 0 :=
    ⟨_, _, hdiag hl, (starRelates_calThreePoints_iff ha hb _ _ _).mpr (.inl ⟨rfl, rfl, rfl⟩)⟩
  have hF'2 : StarHitsJointWindow κ a b calThreePoints (genericCtx two) (pairTerm X X) 2 :=
    ⟨_, _, hdiag hr,
      (starRelates_calThreePoints_iff ha hb _ _ _).mpr (.inr (.inr ⟨rfl, rfl, rfl⟩))⟩
  have honly : ∀ {k : Nat},
      StarHitsJointWindow κ a b calIdentityLR (genericCtx two) (pairTerm X X) k → k = 0 := by
    rintro k ⟨x, z, hi, hr'⟩
    rcases (starRelates_calIdentityLR_iff ha hb k x z).mp hr' with ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩
    · rfl
    · exact absurd (heq hi) inlTerm_ne_inrTerm
  have hnot : ¬ JointWindowHitTwice κ a b calIdentityLR (genericCtx two) (pairTerm X X) :=
    fun ⟨_, _, hkk, g, g'⟩ => hkk ((honly g).trans (honly g').symm)
  have htwo : JointWindowHitTwice κ a b calThreePoints (genericCtx two) (pairTerm X X) :=
    ⟨0, 2, by decide, hF'0, hF'2⟩
  exact ⟨calIdentityLR_sameHitting ha hb, .pair hX hX, ⟨0, hF0⟩, ⟨0, hF'0⟩, hnot, htwo,
    fun h => hnot ((h two two ha hb (genericCtx two) (pairTerm X X) (.pair hX hX)).2.mpr htwo)⟩

end Fixtures

/-! ## The reading context at the diagonal is #532's -/

/-- **#532's identity is the reading context's** (calibration; ledger G1.comp): the table of the
row `(x, x)` is the one-star arrow `[+i(x), −o(x)]`. By `rfl`. -/
theorem calIdRow_eq_oneStarArrow : calIdRow = oneStarArrow X X := rfl

/-- **#532's generic point is the reading context's** (calibration; ledger G1.comp): the table of
the row `(⋆, x)` is the one-star arrow `[+i(⋆), −o(x)]`. By `rfl`. -/
theorem calPoint_eq_oneStarArrow : calPoint = oneStarArrow unitTerm X := rfl

/-- **#532's diagonal guard is the reading context's guard at the diagonal** (calibration; ledger
G1.comp): the table of the row `(pair(x, x), ⋆)` is the one-star arrow
`[+i(pair(x, x)), −o(⋆)]`, (J5)'s guard `pair(Q, P)` at `P = Q = x`. By `rfl`. -/
theorem calDiagGuard_eq_oneStarArrow : calDiagGuard = oneStarArrow (pairTerm X X) unitTerm := rfl

/-- **The general reading, at #532's fixture** (calibration; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the brief of this step, (J5): "This is #532's fixture with the diagonal
replaced by any W"): (J5) (`jointWindowRead_holds`) at `calCtxTyping`, at the diagonal
`pair(x, x)`, with the hits of `Fixtures.fixtureJointHittingStrict_holds`. For every *selected*
pairing of `F` with the identity, and every selected composite through the generic point and the
diagonal guard, the result is a member of `⊢ 1^⊥, 1`, one star of `F` hitting the diagonal; and
for `F′` it fails every test, two stars hitting it. This recovers the two verdicts of #532's
`calPairing_diagonalContext` from the general theorem, on the selected pairing, which is the
ordinary one here; that theorem also gives the occurrences and the guards, which this does not.
No `HMGU`. -/
theorem calPairingContext_read :
    (∀ P₁ Q₁ E, SelectedPairingExecution 0 calDiagSplit calIdRow P₁ →
      SelectedCompositeExecution 0 calPoint P₁ Q₁ →
      SelectedCompositeExecution 1 Q₁ calDiagGuard E → arrowSequent calCtxTyping 2 2 E) ∧
    ∀ P₁ Q₁ E, SelectedPairingExecution 0 calTriple calIdRow P₁ →
      SelectedCompositeExecution 0 calPoint P₁ Q₁ →
      SelectedCompositeExecution 1 Q₁ calDiagGuard E →
        ∀ T, ¬ PSh (arrowLocation calCtxTyping 2 2) E T := by
  obtain ⟨-, hT, hF1, -, hFno, hF'2, -⟩ :=
    Fixtures.fixtureJointHittingStrict_holds calCtxTyping 0 0 rfl rfl
  have hX : InT genSignature (genericCtx Fixtures.two) Fixtures.two X :=
    inT_genericPoint (sortInhabited_gen _)
  constructor
  · intro P₁ Q₁ E hP₁ hQ₁ hE
    obtain ⟨-, -, -, hread, -⟩ := jointWindowRead_holds calCtxTyping 2 0 0 1 Fixtures.two
      Fixtures.two rfl rfl rfl rfl calDiagSplit
      (perStarArrow_calIdentityLR (κ := calCtxTyping) (a := 0) (b := 0) rfl rfl)
      (genericCtx Fixtures.two) X X hX hX
    exact (hread P₁ Q₁ E hP₁ hQ₁ hE).2.2.2.2.1 hF1 hFno
  · intro P₁ Q₁ E hP₁ hQ₁ hE
    obtain ⟨-, -, -, hread, -⟩ := jointWindowRead_holds calCtxTyping 2 0 0 1 Fixtures.two
      Fixtures.two rfl rfl rfl rfl calTriple
      (perStarArrow_calThreePoints (κ := calCtxTyping) (a := 0) (b := 0) rfl rfl)
      (genericCtx Fixtures.two) X X hX hX
    exact (hread P₁ Q₁ E hP₁ hQ₁ hE).2.2.2.2.2 hF'2

/-! ## With no atom of a product sort, the formers see what composition sees -/

/-- **A typing with an atom of sort `2` and an atom of sort `1`, and none of a product sort**
(calibration; ledger G1.comp): the atom `0 : 2` and the atom `1 : 1`. -/
def calNoProductTyping : Nat → Option (CaseSort genSignature.Base)
  | 0 => some Fixtures.two
  | 1 => some .one
  | _ => none

/-- **Without an atom of a product sort, the capped hitting function on joint patterns is not the
greatest relation that the four formers keep** (calibration; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; the brief of this step, (J6): "Say which clauses take HMGU and
which an atom of sort 1"): at `calNoProductTyping`, which has an atom of sort `1` and no atom of
a product sort,
- `F` and `F′`, the pair of the product-context note, are per-star arrows `2 → 2` without
  `SameJointHitting`;
- under `HMGU`, context equivalence on the per-star arrows (#533's `PerStarContextEquiv`) is a
  relation inside `≃_c` that the four formers keep (`PairingContexts.RespectedByFormers`): the
  two composition clauses are #533's (`contextEquiv_greatestCongruence`), and the two pairing
  clauses hold of every relation there, no pairing having an atom to land at;
- and it relates `F` and `F′`.

So (J6)'s greatest clause (`jointHittingGreatest_holds`, clause 6) fails where no atom has a
product sort, even with `HMGU` and an atom of sort `1`: where no pairing can be formed, the
greatest relation that the formers keep is the composition one, which is coarser. This does not
show that the atom must be of sort `B × A`: an atom of sort `A × B` supports the pairing in the
other order, and nothing is claimed at a typing that has an atom of another product sort. -/
theorem calNoProductAtom_greatest :
    (∀ (d : Nat) (B C : CaseSort genSignature.Base), calNoProductTyping d ≠ some (.prod B C)) ∧
    calNoProductTyping 1 = some .one ∧
    PerStarArrow calNoProductTyping 0 0 calDiagSplit ∧
    PerStarArrow calNoProductTyping 0 0 calTriple ∧
    ¬ SameJointHitting calNoProductTyping 0 0 calDiagSplit calTriple ∧
    (HMGU → PairingContexts.RespectedByFormers calNoProductTyping
        (PerStarContextEquiv calNoProductTyping) ∧
      PerStarContextEquiv calNoProductTyping 0 0 calDiagSplit calTriple) := by
  have hno : ∀ (d : Nat) (B C : CaseSort genSignature.Base),
      calNoProductTyping d ≠ some (.prod B C) := by
    intro d B C hd
    match d, hd with
    | 0, hd => cases hd
    | 1, hd => cases hd
    | _ + 2, hd => cases hd
  obtain ⟨hF, hF', -, hCE, -, -, -, -, -, -⟩ :=
    calIdentityLR_threePoints (κ := calNoProductTyping) (a := 0) (b := 0) rfl rfl
  refine ⟨hno, rfl, hF, hF',
    (Fixtures.fixtureJointHittingStrict_holds calNoProductTyping 0 0 rfl rfl).2.2.2.2.2.2,
    fun hMGU => ⟨⟨(contextEquiv_greatestCongruence calNoProductTyping).2.2.2.2.1 hMGU,
      fun a b c d B C G F₀ F₀' P P' _ _ hd => absurd hd (hno d B C),
      fun a b c d B C G F₀ F₀' P P' _ _ hd => absurd hd (hno d C B)⟩,
      ⟨Fixtures.two, rfl⟩, ⟨Fixtures.two, rfl⟩, hF, hF', hCE⟩⟩

/-! ## The one-hole contexts with pairing refine the composition contexts strictly -/

/-- **The equivalence in one-hole contexts with pairing is strictly finer than context
equivalence** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; the review
of #533, item 8: "define the expanded one-hole context relation and prove strict refinement"; the
review of #532, item 7: "A minimal counterexample is enough for strict refinement if the expanded
grammar includes the old contexts"): at `calCtxTyping`, for the pair `F`, `F′` of the
product-context note, read as arrows `2 → 2` at the atom `0`,
- they are context-equivalent (`ContextEquiv`), with no `HMGU`;
- under `HMGU` they are not equivalent in the one-hole contexts with pairing
  (`PairingContextEquiv`): that equivalence would give them the same capped hitting function on
  joint patterns (`pairingContextCompleteness_holds`, the typing having an atom of sort `1` and
  one of sort `2 × 2`), which they do not have (`Fixtures.fixtureJointHittingStrict_holds`).

The expanded grammar includes `ContextEquiv`'s contexts, and `PairingContextEquiv` implies
`ContextEquiv` on every pair of constellations (`pairingContextGreatest_holds`, clause 3); so
this one pair makes the refinement strict. The separating context is the one of
`calPairingContext_joined`. Both arrows are ill-split and neither is a member: nothing follows
for the case-defined arrows. -/
theorem calPairingContext_strict :
    ContextEquiv calCtxTyping 0 0 calDiagSplit calTriple ∧
    (HMGU → ¬ PairingContextEquiv calCtxTyping 0 0 calDiagSplit calTriple) :=
  ⟨calPairingContext_joined.1, fun hMGU h =>
    (Fixtures.fixtureJointHittingStrict_holds calCtxTyping 0 0 rfl rfl).2.2.2.2.2.2
      (pairingContextCompleteness_holds calCtxTyping 2 0 0 1 Fixtures.two Fixtures.two rfl rfl
        rfl rfl calDiagSplit calTriple
        (perStarArrow_calIdentityLR (κ := calCtxTyping) (a := 0) (b := 0) rfl rfl)
        (perStarArrow_calThreePoints (κ := calCtxTyping) (a := 0) (b := 0) rfl rfl) hMGU h)⟩

end TranscendentalSyntax.MLL.CaseTyped
