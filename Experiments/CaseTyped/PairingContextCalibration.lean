import Experiments.CaseTyped.ContextualCongruenceLawsCalibration
import Experiments.CaseTyped.PerStarPairingCalibration

/-!
# R_c⁺: contexts with pairing, calibration over both halves of the product-context pair

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module joins two calibrations of one pair of arrows, the
pair of the product-context note (7357204609): its rectangle side, in
`CaseTyped.ContextualCongruenceLawsCalibration` (#533), and its pairing side, in
`CaseTyped.PerStarPairingCalibration` (#532). It is the "dedicated integration calibration over
both" that the review of #533 allows, so that neither calibration imports the other and no theory
module imports a calibration. Nothing imports this module.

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
  joined theorem and their order.

**What is not claimed.**
- Anything about the case-defined arrows. Neither `F` nor `F′` is a member, and on the
  case-defined arrows pairing respects `≃_c` (#519's `pairing_congr`): nothing here bears on it.
- An invariant for contexts with pairing, or a congruence: this is one pair of arrows in one
  context. The general statements are `CaseTyped.PairingContexts`'s.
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

**Choice.** `calPairingContext_joined` uses `Classical.choice`, through `ContextEquiv`,
`PairingExecution` and `SelectedCompositeExecution`, whose definitions depend on it, and through
the two halves. The two bridges use no axiom.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here: nothing. Calibration,
proved: `calIdentityLR_eq_calDiagSplit` and `calThreePoints_eq_calTriple` (G1.comp, given S0.*);
`calPairingContext_joined` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU).

**Imports.** `CaseTyped.ContextualCongruenceLawsCalibration`, for the rectangle side
(`calIdentityLR`, `calThreePoints`, `calIdentityLR_threePoints`); through it
`CaseTyped.ContextualCongruenceProofs` (`exists_selected_perStar`, `keyedJoin_of_selected`) and
`CaseTyped.Members` (`rcShaped_of_arrowSequent`, `arrowSequent_of_equivC`).
`CaseTyped.PerStarPairingCalibration`, for the pairing side (`calDiagSplit`, `calTriple`,
`calIdRow`, `calPoint`, `calDiagGuard`, `calCtxTyping`, `calPairing_diagonalContext`); through it
`CaseTyped.ProductPairing` (`pairing_execution_perStarArrow`). Both are calibration modules, and
this is one: no module imports it.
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

end TranscendentalSyntax.MLL.CaseTyped
