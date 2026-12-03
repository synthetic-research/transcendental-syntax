import Experiments.CaseTyped.ArrowQuotientUniversal

/-!
# R_c⁺: the terminal object, binary products and binary coproducts at the quotient owner, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.ArrowQuotientUniversal` at the quotient owner, over any sort signature `S` with the raw
signature of terms fixed: the review of #551's item 6 (6175459804). The proofs are those that
`CaseTyped.TerminalObject`, `CaseTyped.Coproducts`, `CaseTyped.ProductPairing` and
`CaseTyped.ProductUniversal` gave at the generated types, with the signature as a parameter, as
#548 did for the typing transport: where those read `genSignature`, `SortOracle.gen`,
`SortCode.gen` and `isValue_genValue`, these read a signature, a sort oracle `O`, a code `K` and
closed values `hd`, and the owner's statements at the fixed typing (`arrowQuotientLemmaAAt`).

**What it proves.**
- *The terminal object.* The arrow `A → 1` is the constant arrow at `⋆`, so a case-defined arrow at
  every sort of a signature with a closed value of each sort (`caseArrow_toUnitArrow`), relating
  every closed value of `A` to `⋆` (`arrowRel_toUnitArrow`). Every R_c-shaped member of
  `⊢ A^⊥, 1`, determinate or not, is `≃_c` to it (`equivC_toUnitArrow_of_member`): its relation lies
  between `V_A` and `V_1 = {⋆}` and is total (IC6), and `≃_c` is equality of the relations (D1-b).
  So every class `A → 1` is its class (`eq_toUnit`), every actual cut into `1` is `≃_c` to it
  (`composite_toUnitArrow`, Lemma A), every composite of classes into `1` is it (`comp_toUnit`),
  and `1` is terminal in the owner's category relative to every sort (`isTerminal`). Together the
  targets `terminalArrow_holds`, `terminalUnique_holds` and `terminalObject_holds`.

**Hypotheses.** Each theorem takes what its proof reads: closed values `hd`, for IC6 and the
generic point; a sort oracle `O`, for D1-b; Lemma A at the fixed typing, `hA`, for an actual cut's
relation; and the owner's statements that its composition reads, for composites of classes. No
theorem takes `HMGU`: the existence of composites is the owner's `arrowQuotientExecutionsAt`,
taken as a hypothesis where a composite of classes enters.

**Source contract.** `CaseTyped.ArrowQuotientUniversal`'s, whose targets these prove: the reviews
of #551 (6175459804), item 6, and of #548 (6173764333), item 6; IK's report, ll. 329–334; TFb's
record 7230026267 §2, ll. 57–59. The proofs follow `CaseTyped.TerminalObject`
(`equivC_toUnitArrow_of_member`, `eq_toUnit`, `composite_toUnitArrow`,
`caseArrowCategory_isTerminal`), with D1-a's membership replaced by the hypothesis that the member
is R_c-shaped, D1-a being proved at the generated types only.

**What is not claimed.** What `CaseTyped.ArrowQuotientUniversal` does not state: no initial object,
no exponentials, no distributivity, no categorical equivalence, nothing without a closed value of
each sort, and nothing about dependent or higher types, identity types or univalence.

**Choices made here.**
- *The arrow `A → 1` is read as `CoproductContexts.constArrow unitTerm`*, which it is by
  definition, so that `CaseTyped.ConstantArrowsAt`'s lemmas over any signature apply as they are.
- *Uniqueness on members takes R_c-shape as a hypothesis*, where the generated types' form derives
  it from membership by D1-a.

**Choice.** `Classical.choice` enters through IC6 (`arrowSequent_iff_exhaustiveAt_at`), D1-b
(`equivC_iff_arrowRel`), the one-star arrows' membership (`caseArrow_twoRayStar_at`) and the
mention of `CompositeExecution`. Its users here: every declaration of this module.

**Ledger** (plan §4). Scope: base. Generated here: `terminalArrow_holds` (G1.comp, given S0.* and
S1.syntax); `terminalUnique_holds` and `terminalObject_holds` (G1.comp, given S0.*, S1.syntax and
S1.wire); `caseArrow_toUnitArrow`, `equivC_toUnitArrow_of_member` and `eq_toUnit` (G1.comp, given
S0.* and S1.syntax); `composite_toUnitArrow`, `comp_toUnit` and `isTerminal` (G1.comp, given S0.*,
S1.syntax and S1.wire). Support, proved: `arrowRel_toUnitArrow` (S0.sequent). Supplied here:
nothing.

**Imports.** `CaseTyped.ArrowQuotientUniversal`, for the statements and the operations, and through
it the owner (`CaseTyped.ArrowQuotientProofs`), the constant arrows over any signature
(`CaseTyped.ConstantArrowsAt`: `CoproductContexts.caseArrow_constArrow_at`,
`CoproductContexts.arrowRel_constArrow_at`), IC6 over any signature
(`CaseTyped.InternalCompleteness`: `arrowSequent_iff_exhaustiveAt_at`, `exists_occurs_of_rcShaped`),
D1-b and the relation lemmas (`CaseTyped.ArrowRelations`: `equivC_iff_arrowRel`,
`exhaustiveAt_iff_arrowRel`, `isValue_of_arrowRel`), the arrows' shape
(`CaseTyped.ArrowPlacement`: `arrowShape_of_rcShaped`) and `eq_unitTerm_of_isValue_one`
(`CaseTyped.PointBiorthogonals`). No module of an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ArrowQuotientUniversal

/-! ## The terminal object -/

section Terminal

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The arrow `A → 1` is a case-defined arrow at every sort, over a signature with a closed value
of each sort** (generated; ledger G1.comp, given S0.* and S1.syntax; TFb record 7230026267 §2,
l. 58, "Existence is by membership"): it is the constant arrow at `⋆`, a closed value of `1` in
every signature (`CoproductContexts.caseArrow_constArrow_at`). The generated types'
`caseArrow_toUnitArrow` is its instance. -/
theorem caseArrow_toUnitArrow (hd : ∀ s, IsValue S s (d s)) (A : CaseSort S.Base) :
    CaseArrow (arrowQuotientTyping A .one) 0 1 toUnitArrow :=
  CoproductContexts.caseArrow_constArrow_at hd rfl rfl .unit

/-- **The relation of the arrow `A → 1`** (support; ledger S0.sequent): it relates every closed
value of `A` to `⋆`, and nothing else (`CoproductContexts.arrowRel_constArrow_at`). An equality of
relations. No choice. -/
theorem arrowRel_toUnitArrow (hd : ∀ s, IsValue S s (d s)) (A : CaseSort S.Base)
    (x y : Term signature) :
    arrowQuotientRel A .one toUnitArrow x y ↔ IsValue S A x ∧ y = unitTerm :=
  CoproductContexts.arrowRel_constArrow_at ⟨d A, hd A⟩ rfl rfl .unit x y

/-- **Every R_c-shaped member of `⊢ A^⊥, 1` is `≃_c` to the arrow `A → 1`, over a signature with a
sort oracle and a closed value of each sort** (generated; ledger G1.comp, given S0.* and S1.syntax;
TS record 7229504670, l. 27, "Hence 1 is terminal"; the review of #529, item 1): its relation lies
between `V_A` and `V_1` (`isValue_of_arrowRel`), `V_1` has the one value `⋆`
(`eq_unitTerm_of_isValue_one`), and it is total, a member being exhaustive (IC6 over any signature,
`arrowSequent_iff_exhaustiveAt_at`); so it is `{(x, ⋆)}`, the arrow `A → 1`'s, and D1-b
(`equivC_iff_arrowRel`) gives `≃_c`. Determinacy is neither asked nor used. The generated types'
`equivC_toUnitArrow_of_member` is its instance there, with R_c-shape from D1-a. -/
theorem equivC_toUnitArrow_of_member (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    {A : CaseSort S.Base} {g : RawConstellation signature}
    (hgs : RcShaped (arrowQuotientTyping A .one) (arrowPlacement 0 1) g)
    (hgm : arrowSequent (arrowQuotientTyping A .one) 0 1 g) :
    EquivC (arrowLocation (arrowQuotientTyping A .one) 0 1) g toUnitArrow := by
  have hts := (caseArrow_toUnitArrow hd A).1.toRcShaped
  refine (equivC_iff_arrowRel O rfl rfl hgs hts (exists_occurs_of_rcShaped hgs)
    (exists_occurs_of_rcShaped hts)).mpr fun x y => ?_
  refine Iff.trans ?_ (arrowRel_toUnitArrow hd A x y).symm
  constructor
  · intro h
    have hv := isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
      (arrowLocation_sortAt_output.trans rfl) h
    exact ⟨hv.1, eq_unitTerm_of_isValue_one hv.2⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨e, he⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped rfl rfl hgs)).mp
      ((arrowSequent_iff_exhaustiveAt_at hd rfl rfl hgs).mp hgm) x hx
    have hv := isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
      (arrowLocation_sortAt_output.trans rfl) he
    rwa [eq_unitTerm_of_isValue_one hv.2] at he

/-- **Every class `A → 1` is the class of the arrow `A → 1`** (generated; ledger G1.comp, given
S0.* and S1.syntax): `equivC_toUnitArrow_of_member` on a representative. An equality of classes,
with no `HMGU`: no composite enters. The generated types' `CaseHom.eq_toUnit` is its instance. -/
theorem eq_toUnit (O : SortOracle S) (hd : ∀ s, IsValue S s (d s)) (hT : ToUnitAt S)
    {A : CaseSort S.Base} (p : ArrowQuotientHom A .one) : p = toUnit hT A :=
  Quotient.inductionOn p fun f =>
    Quotient.sound (equivC_toUnitArrow_of_member O hd f.2.1.toRcShaped f.2.2)

/-- **Every actual cut into `1` is `≃_c` to the arrow `A → 1`** (generated; ledger G1.comp, given
S0.*, S1.syntax and S1.wire; GC report l. 252, "!∘f ≃ ! always", here for representatives and
plain execution): for a representative `f : A → B` and every execution `E` of the wired cut of `f`
against the arrow `B → 1`, `E` is a case-defined arrow `A → 1` by Lemma A at the fixed typing, so
`≃_c` to the arrow `A → 1`. No `HMGU`: the execution is supplied. -/
theorem composite_toUnitArrow (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hA : arrowQuotientLemmaAAt S) {A B : CaseSort S.Base} (f : ArrowQuotientRep A B)
    {E : RawConstellation signature} (hE : CompositeExecution 1 f.1 toUnitArrow E) :
    EquivC (arrowLocation (arrowQuotientTyping A .one) 0 1) E toUnitArrow :=
  have hEc := (hA A B .one f ⟨toUnitArrow, caseArrow_toUnitArrow hd B⟩ E hE).1
  equivC_toUnitArrow_of_member O hd hEc.1.toRcShaped hEc.2

/-- **Composition into `1`, as an equation of classes: `!_B ∘ p = !_A`** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire): the composite is a class `A → 1` (`eq_toUnit`), at
every proof of the statements that the owner's composition reads. -/
theorem comp_toUnit (O : SortOracle S) (hd : ∀ s, IsValue S s (d s)) (hT : ToUnitAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) {A B : CaseSort S.Base} (p : ArrowQuotientHom A B) :
    ArrowQuotientHom.comp hex hA hc p (toUnit hT B) = toUnit hT A :=
  eq_toUnit O hd hT _

/-- **`1` is terminal in the owner's category, relative to every sort** (generated; ledger G1.comp,
given S0.*, S1.syntax and S1.wire; TFb record 7230026267 §2, l. 57; IK report l. 332): every sort
`Z` has the class of the arrow `Z → 1` (`toUnit`), and it is the only class `Z → 1` (`eq_toUnit`),
at every proof of the category's hypotheses. The generated types' `caseArrowCategory_isTerminal`
is its instance. -/
theorem isTerminal (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
    (hl : arrowQuotientClassLawsAt hι hex hA hc) :
    (arrowQuotientCategoryOf hι hex hA hc hl).IsTerminal (fun _ => True) .one :=
  ⟨trivial, fun Z _ => ⟨toUnit (caseArrow_toUnitArrow hd) Z, fun f' => eq_toUnit O hd _ f'⟩⟩

end Terminal

/-- **`terminalArrow`, proved** (generated; ledger G1.comp, given S0.* and S1.syntax): at every sort
the arrow `A → 1` is R_c-shaped and a member, determinate, so a representative
(`caseArrow_toUnitArrow`), with the relation `{(x, ⋆)}` (`arrowRel_toUnitArrow`). -/
theorem terminalArrow_holds : terminalArrow :=
  fun _ _ hd => ⟨fun A => ⟨(caseArrow_toUnitArrow hd A).1.toRcShaped,
      (caseArrow_toUnitArrow hd A).2⟩,
    fun A => (caseArrow_toUnitArrow hd A).1.determinate, caseArrow_toUnitArrow hd,
    fun A x y => arrowRel_toUnitArrow hd A x y⟩

/-- **`terminalUnique`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire):
`equivC_toUnitArrow_of_member`, `eq_toUnit`, `composite_toUnitArrow` and `comp_toUnit`. -/
theorem terminalUnique_holds : terminalUnique :=
  fun _ O _ hd => ⟨fun _ _ hgs hgm => equivC_toUnitArrow_of_member O hd hgs hgm,
    fun hT _ p => eq_toUnit O hd hT p, fun hA _ _ f _ hE => composite_toUnitArrow O hd hA f hE,
    fun hT hex hA hc _ _ p => comp_toUnit O hd hT hex hA hc p⟩

/-- **`terminalObject`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire):
`isTerminal`. -/
theorem terminalObject_holds : terminalObject :=
  fun _ O _ hd hι hex hA hc hl => isTerminal O hd hι hex hA hc hl

end ArrowQuotientUniversal

end TranscendentalSyntax.MLL.CaseTyped
