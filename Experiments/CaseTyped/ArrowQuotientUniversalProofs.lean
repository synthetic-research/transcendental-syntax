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
- *The relation of a representative*: total on the closed values of its source (`rel_total`, IC6),
  its pairs closed values (`isValue_of_rel`).
- *Binary coproducts*, as `CaseTyped.Coproducts` proves them at the generated types.
  - The injections are case-defined at every two sorts (`caseArrow_injArrow`, `injections_at`),
    with their relations (`arrowRel_injArrow`); `side` selects the summand, as `projSort` does
    there, and `inTWith_injTerm_iff` types `inl u` and `inr u`.
  - Closure, in separate steps before any congruence: tagging keeps a ray's typing
    (`rayTyped_tagRay_iff`); a copairing of per-star arrows is a per-star arrow
    (`copairOf_perStarArrow`) with the relation `[R_f, R_g]` (`arrowRel_copairOf`); its guards are
    disjoint (`copairOf_guards_apart`), so it is R_c-shaped (`copairOf_rcShaped`); it is exhaustive
    (`copairOf_exhaustiveAt`), so a member when the operands are (`copairOf_rcShaped_member`),
    with no determinacy; determinate when they are (`copairOf_determinate`); so case-defined
    (`copairOf_caseArrow`, `copairings_at`).
  - Witness independence (`copairOf_congr`, `copairCongr_at`); β and η for every actual cut
    (`copairOf_beta`, `copairOf_eta`), from Lemma A at the fixed typing and D1-b.
  - On the classes: every copairing computes the copairing class (`copair_ofRep`); β and η
    through the owner's composition (`copair_inl_inr`, `copair_eta`); uniqueness (`eq_copair`);
    and `B + C` is a coproduct in the owner's category relative to every sort (`isCoprod`).
  Together the targets `injections_holds`, `copairings_holds`, `copairLaws_holds` and
  `coproducts_holds`.

**Hypotheses.** Each theorem takes what its proof reads: closed values `hd`, for IC6 and the
generic point; a sort oracle `O`, for D1-b; Lemma A at the fixed typing, `hA`, for an actual cut's
relation; and the owner's statements that its composition reads, for composites of classes. No
theorem takes `HMGU`: the existence of composites is the owner's `arrowQuotientExecutionsAt`,
taken as a hypothesis where a composite of classes enters.

**Source contract.** `CaseTyped.ArrowQuotientUniversal`'s, whose targets these prove: the reviews
of #551 (6175459804), item 6, and of #548 (6173764333), item 6; IK's report, ll. 329–334; TFb's
record 7230026267 §2, ll. 49, 57–59, 64–65. The proofs follow `CaseTyped.TerminalObject`
(`equivC_toUnitArrow_of_member`, `eq_toUnit`, `composite_toUnitArrow`,
`caseArrowCategory_isTerminal`), with D1-a's membership replaced by the hypothesis that the member
is R_c-shaped, D1-a being proved at the generated types only; and `CaseTyped.Coproducts`
(`inTWith_injTerm_iff` to `copairOf_eta`, and the bundle `CaseHom.copair_ofRep` to
`caseArrowCategory_isCoprod`), statement for statement, with `arrowQuotientTyping` for
`arrowTyping`, `side` for `projSort`, the owner's Lemma A and Result S at the fixed typing
(`arrowQuotientLemmaAAt`, `arrowQuotientSeparation_at`) for the generated types' forms, and IC6
over any signature for IC6 at the generated types.

**What is not claimed.** What `CaseTyped.ArrowQuotientUniversal` does not state: no initial object,
no exponentials, no distributivity, no categorical equivalence, nothing without a closed value of
each sort, and nothing about dependent or higher types, identity types or univalence.

**Choices made here.**
- *The arrow `A → 1` is read as `CoproductContexts.constArrow unitTerm`*, which it is by
  definition, so that `CaseTyped.ConstantArrowsAt`'s lemmas over any signature apply as they are.
- *Uniqueness on members takes R_c-shape as a hypothesis*, where the generated types' form derives
  it from membership by D1-a.
- *The lemmas keep the generated types' names*, in the namespace `ArrowQuotientUniversal`, so that
  each is found beside the one it generalises; where they could clash, the generated types' are
  named in full (`CaseTyped.…`).
- *η is proved for case-defined arrows*, the hom-types' representatives; the generated types'
  `copairOf_eta_member`, for every member, reads D1-a, which is not proved over a signature.
- *Laws on the classes take the statements that their operations read*, at every proof; their
  proofs read a sort oracle and closed values besides, for D1-b and IC6.

**Choice.** `Classical.choice` enters through IC6 (`arrowSequent_iff_exhaustiveAt_at`), D1-b
(`equivC_iff_arrowRel`, and the owner's `arrowQuotientSeparation_at`), the one-star arrows'
membership (`caseArrow_twoRayStar_at`), the guards' disjointness (`exists_occurs_of_rcShaped`) and
the mention of `CompositeExecution`. Choice-free, by the axiom probe: `side`,
`inTWith_injTerm_iff`, `isValue_of_rel`, `arrowRel_toUnitArrow`, `arrowRel_injArrow`,
`rayTyped_tagRay_iff`, `copairOf_perStarArrow`, `copairOf_guards_apart`, `arrowRel_copairOf`,
`copairOf_exhaustiveAt` and `copair_ofRep`; every other declaration uses it.

**Ledger** (plan §4). Scope: base. Generated here: `terminalArrow_holds`, `injections_holds` and
`copairings_holds` (G1.comp, given S0.* and S1.syntax); `terminalUnique_holds`,
`terminalObject_holds`, `copairLaws_holds` and `coproducts_holds` (G1.comp, given S0.*, S1.syntax
and S1.wire); `caseArrow_toUnitArrow`, `equivC_toUnitArrow_of_member`, `eq_toUnit`,
`caseArrow_injArrow`, `injections_at`, `copairOf_rcShaped_member`, `copairOf_caseArrow`,
`copairings_at`, `copairOf_congr`, `copairCongr_at` and `copair_ofRep` (G1.comp, given S0.* and
S1.syntax); `composite_toUnitArrow`, `comp_toUnit`, `isTerminal`, `copairOf_beta`,
`copairOf_eta`, `copair_inl_inr`, `copair_eta`, `eq_copair` and `isCoprod` (G1.comp, given S0.*,
S1.syntax and S1.wire). Support, proved: `side` and `inTWith_injTerm_iff` (S0.sorts);
`arrowRel_toUnitArrow`, `rel_total`, `arrowRel_injArrow`, `copairOf_perStarArrow`,
`copairOf_rcShaped`, `arrowRel_copairOf`, `copairOf_exhaustiveAt` and `copairOf_determinate`
(S0.sequent); `isValue_of_rel` (S0.pres); `rayTyped_tagRay_iff` (S0.universe);
`copairOf_guards_apart` (S0.H3c). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowQuotientUniversal`, for the statements and the operations, and through
it the owner (`CaseTyped.ArrowQuotientProofs`), the constant arrows over any signature
(`CaseTyped.ConstantArrowsAt`: `CoproductContexts.caseArrow_constArrow_at`,
`CoproductContexts.arrowRel_constArrow_at`), IC6 over any signature
(`CaseTyped.InternalCompleteness`: `arrowSequent_iff_exhaustiveAt_at`, `exists_occurs_of_rcShaped`),
D1-b and the relation lemmas (`CaseTyped.ArrowRelations`: `equivC_iff_arrowRel`,
`exhaustiveAt_iff_arrowRel`, `isValue_of_arrowRel`), the arrows' shape
(`CaseTyped.ArrowPlacement`: `arrowShape_of_rcShaped`, `perStarArrow_of_rcShaped`,
`rcShaped_of_arrowShape`), `eq_unitTerm_of_isValue_one` (`CaseTyped.PointBiorthogonals`), the
copairing's syntax-level lemmas (`CaseTyped.Coproducts`: `copairOf_copairing`, `exists_copairOf`,
`CopairOf.sides`, `CopairOf.supportBelow`, `rayRef_of_tagged`, the `tagRay` lemmas,
`subst_injTerm`, `injTerm_inj`, `hasVar_injTerm`, the inversions of `inl` and `inr`),
`determinate_iff_outputs` (`CaseTyped.LiteralCopyLaw`), `arrow_guards_apart`
(`CaseTyped.CopyLawExecutions`), `isValue_sum_inv`, `inlTerm_inj`, `inrTerm_inj` and the generic
point (`CaseTyped.Exactness`). No module of an extension and no calibration module.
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

/-! ## Relations of representatives -/

section Relations

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The relation of an R_c-shaped member is total on the closed values of its source, over a
signature with a closed value of each sort** (support; ledger S0.sequent): a member is exhaustive
(IC6 over any signature, `arrowSequent_iff_exhaustiveAt_at`), and an exhaustive arrow relates every
closed value to something (`exhaustiveAt_iff_arrowRel`). The totality part of the generated types'
`valueFunction_arrowRel`, at the fixed typing over `S`; its typing part is `isValue_of_arrowRel`
and its functionality `caseArrow_functional_at`, used as they are. -/
theorem rel_total (hd : ∀ s, IsValue S s (d s)) {A B : CaseSort S.Base}
    {f : RawConstellation signature}
    (hfs : RcShaped (arrowQuotientTyping A B) (arrowPlacement 0 1) f)
    (hfm : arrowSequent (arrowQuotientTyping A B) 0 1 f) :
    ∀ x, IsValue S A x → ∃ y, arrowQuotientRel A B f x y :=
  (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped rfl rfl hfs)).mp
    ((arrowSequent_iff_exhaustiveAt_at hd rfl rfl hfs).mp hfm)

/-- **The pairs of a relation at the fixed typing are closed values of the two sorts** (support;
ledger S0.pres): `isValue_of_arrowRel` at the location of `⊢ A^⊥, B`. No choice. -/
theorem isValue_of_rel {A B : CaseSort S.Base} {f : RawConstellation signature}
    {x y : Term signature} (h : arrowQuotientRel A B f x y) : IsValue S A x ∧ IsValue S B y :=
  isValue_of_arrowRel (arrowLocation_sortAt_input.trans rfl)
    (arrowLocation_sortAt_output.trans rfl) h

end Relations

/-! ## Binary coproducts

The proofs of `CaseTyped.Coproducts` at the generated types, with the signature as a parameter:
the injections, the tagged rays, closure in separate steps before any congruence, witness
independence, β and η, and the bundle on the classes. The supplied syntax (`injTerm`, `injArrow`,
`tagRay`, `CopairOf`, `copairing`) and its lemmas that read no signature (`copairOf_copairing`,
`exists_copairOf`, `CopairOf.sides`, `CopairOf.supportBelow`, `rayRef_of_tagged`, the `tagRay`
lemmas, `PerStarArrow.arrowRay`, `rayTyped_siteRay_iff`, `rayTyped_plain_iff`, the inversions
`InTWith.sum_inlTerm_inv` and `InTWith.sum_inrTerm_inv`) are `CaseTyped.Coproducts`', used as they
are. -/

section Coproducts

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The summand of a side** (support; ledger S0.sorts): `B` for `false`, `C` for `true`, over any
signature. The generated types' `projSort` is its instance. No choice. -/
def side (c : Bool) (B C : CaseSort S.Base) : CaseSort S.Base :=
  if c then C else B

/-- **`inl(u)` or `inr(u)` is in `T_{B + C}` exactly when `u` is in the summand's language, over
any signature** (support; ledger S0.sorts), under any condition on variables. The generated types'
`inTWith_injTerm_iff` is its instance. No choice. -/
theorem inTWith_injTerm_iff {V : Nat → CaseSort S.Base → Prop} {B C : CaseSort S.Base} (c : Bool)
    {u : Term signature} :
    InTWith S V (.sum B C) (injTerm c u) ↔ InTWith S V (side c B C) u := by
  cases c
  · exact ⟨InTWith.sum_inlTerm_inv, .inl⟩
  · exact ⟨InTWith.sum_inrTerm_inv, .inr⟩

/-- **The injection `ι_c` is a case-defined arrow from its summand to `B + C`, over a signature with
a closed value of each sort** (generated; ledger G1.comp, given S0.* and S1.syntax; TFb record
7230026267 §2, l. 58, "Existence is by membership"): a one-star arrow (`caseArrow_twoRayStar_at`)
whose guard `x` has every closed value of the summand as an instance, and whose output `inl x`, or
`inr x`, has the one variable `x`. The generated types' `caseArrow_injArrow` is its instance. -/
theorem caseArrow_injArrow (hd : ∀ s, IsValue S s (d s)) (c : Bool) (B C : CaseSort S.Base) :
    CaseArrow (arrowQuotientTyping (side c B C) (.sum B C)) 0 1 (injArrow c) :=
  caseArrow_twoRayStar_at hd rfl rfl (inT_genericPoint ⟨d _, hd _⟩)
    ((inTWith_injTerm_iff c).mpr (inT_genericPoint ⟨d _, hd _⟩))
    (fun _ hx => hasVar_injTerm.mp hx)
    fun v hv => (instanceSet_genericPoint_iff ⟨d _, hd _⟩ v).mpr hv

/-- **The relation of `ι_c`, over a signature with a closed value of each sort** (support; ledger
S0.sequent): it relates every closed value `x` of the summand to `inl x`, or `inr x`, and nothing
else. An equality of relations. The generated types' `arrowRel_injArrow` is its instance. -/
theorem arrowRel_injArrow (hd : ∀ s, IsValue S s (d s)) (c : Bool) (B C : CaseSort S.Base)
    (x y : Term signature) :
    arrowQuotientRel (side c B C) (.sum B C) (injArrow c) x y ↔
      IsValue S (side c B C) x ∧ y = injTerm c x := by
  constructor
  · intro h
    have hv := (isValue_of_rel h).1
    obtain ⟨σ, rfl, rfl⟩ := arrowRel_twoRayStar_inv h
    exact ⟨hv, subst_injTerm σ c X⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := (instanceSet_genericPoint_iff ⟨d _, hd _⟩ x).mpr hx
    have h := arrowRel_twoRayStar (κ := arrowQuotientTyping (side c B C) (.sum B C)) (a := 0)
      (b := 1) rfl rfl (inT_genericPoint ⟨d _, hd _⟩)
      ((inTWith_injTerm_iff c).mpr (inT_genericPoint ⟨d _, hd _⟩)) hσ
    rwa [subst_injTerm] at h

/-- **The injections are representatives, over a signature with a closed value of each sort**
(generated; ledger G1.comp, given S0.* and S1.syntax): `InjectionsAt S`, by `caseArrow_injArrow`
at the two sides. -/
theorem injections_at (hd : ∀ s, IsValue S s (d s)) : InjectionsAt S :=
  fun B C => ⟨caseArrow_injArrow hd false B C, caseArrow_injArrow hd true B C⟩

/-- **Tagging keeps the typing of an arrow's ray, under the same sort context, over any signature**
(support; ledger S0.universe): a ray of an arrow from the summand to `A` is typed at its location
exactly when the tagged ray is typed at `⊢ (B + C)^⊥, A`. The guard `+i(π)` has `π` in the summand
iff `inl π`, or `inr π`, is in `T_{B + C}` (`inTWith_injTerm_iff`); the output and the pads are
unchanged. The generated types' `rayTyped_tagRay_iff` is its instance. No choice. -/
theorem rayTyped_tagRay_iff {A B C : CaseSort S.Base} (c : Bool) {Γ : SortCtx S}
    {r : Term signature} (hr : ArrowRay (rootSite 0) (rootSite 1) r) :
    RayTyped S (arrowLocation (arrowQuotientTyping (.sum B C) A) 0 1) Γ
        (tagRay c (rootSite 0) r) ↔
      RayTyped S (arrowLocation (arrowQuotientTyping (side c B C) A) 0 1) Γ r := by
  rcases hr with ⟨π, rfl⟩ | ⟨t, rfl⟩ | hp
  · rw [tagRay_siteRay_true,
      rayTyped_siteRay_iff (arrowLocation_sites.mpr (.inl rfl))
        (arrowLocation_sortAt_input.trans rfl),
      rayTyped_siteRay_iff (arrowLocation_sites.mpr (.inl rfl))
        (arrowLocation_sortAt_input.trans rfl)]
    exact inTWith_injTerm_iff c
  · rw [tagRay_siteRay_false,
      rayTyped_siteRay_iff (arrowLocation_sites.mpr (.inr rfl))
        (arrowLocation_sortAt_output.trans rfl),
      rayTyped_siteRay_iff (arrowLocation_sites.mpr (.inr rfl))
        (arrowLocation_sortAt_output.trans rfl)]
  · rw [tagRay_plain c _ hp, rayTyped_plain_iff hp, rayTyped_plain_iff hp]

variable {A B C : CaseSort S.Base} {f g F : RawConstellation signature}

/-- **A copairing of two per-star arrows is a per-star arrow `B + C → A`, over any signature**
(support; ledger S0.sequent): typed, each star under its source star's own sort context
(`rayTyped_tagRay_iff`); of the arrow shape, with its source star's pads, tagging keeping every
ray's sign and site (`tagRay_eq_siteRay`); and finite (`CopairOf.supportBelow`). No split
condition. The generated types' `copairOf_perStarArrow` is its instance. No choice. -/
theorem copairOf_perStarArrow (hf : PerStarArrow (arrowQuotientTyping B A) 0 1 f)
    (hg : PerStarArrow (arrowQuotientTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    PerStarArrow (arrowQuotientTyping (.sum B C) A) 0 1 F := by
  have hop : ∀ c₀ : Bool, PerStarArrow (arrowQuotientTyping (side c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => by cases c₀ <;> assumption
  obtain ⟨src, -, hstar, -⟩ := hF.sides
  refine ⟨?_, fun n s' hs' => ?_, fun {n p c' ℓ u} h => ?_, fun n hn => ?_, fun n hn => ?_,
    fun {n p p' c' ℓ u u'} h h' => ?_⟩
  · obtain ⟨Nf, hNf⟩ := hf.support
    obtain ⟨Ng, hNg⟩ := hg.support
    exact hF.supportBelow hNf hNg
  · rcases hsc : src ⟨n, by rw [hs']; rfl⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    obtain rfl : s.mapRays (tagRay c₀ (rootSite 0)) = s' := Option.some.inj (hFs.symm.trans hs')
    obtain ⟨Γ, hΓ⟩ := (hop c₀).typed k s hs
    exact ⟨Γ, fun j => (rayTyped_tagRay_iff c₀
      ((hop c₀).arrowRay (rayRef_of_lt hs j.isLt))).mpr (hΓ j)⟩
  · rcases hsc : src ⟨n, RawConstellation.isSome_of_rayRef h⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    rw [rayRef_of_tagged hs hFs] at h
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
    rcases tagRay_eq_siteRay ((hop c₀).arrowRay hr) he with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  · rcases hsc : src ⟨n, hn⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    obtain ⟨p, π, hp⟩ := (hop c₀).shape.input k (by unfold Occurs; rw [hs]; rfl)
    refine ⟨p, injTerm c₀ π, ?_⟩
    rw [rayRef_of_tagged hs hFs, hp]
    exact congrArg some (tagRay_siteRay_true c₀ _ π)
  · rcases hsc : src ⟨n, hn⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    obtain ⟨p, t, hp⟩ := (hop c₀).shape.output k (by unfold Occurs; rw [hs]; rfl)
    refine ⟨p, t, ?_⟩
    rw [rayRef_of_tagged hs hFs, hp]
    rfl
  · rcases hsc : src ⟨n, RawConstellation.isSome_of_rayRef h⟩ with ⟨c₀, k⟩
    obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
    rw [rayRef_of_tagged hs hFs] at h h'
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r', hr', he'⟩ := Option.map_eq_some_iff.mp h'
    rcases tagRay_eq_siteRay ((hop c₀).arrowRay hr) he with ⟨rfl, rfl, π, rfl, -⟩ |
        ⟨rfl, rfl, rfl⟩ <;>
      rcases tagRay_eq_siteRay ((hop c₀).arrowRay hr') he' with ⟨hb, -, π', rfl, -⟩ |
        ⟨hb, -, rfl⟩
    · exact (hop c₀).shape.uniq hr hr'
    · cases hb
    · cases hb
    · exact (hop c₀).shape.uniq hr hr'

/-- **Disjointness: the guards of a copairing are pairwise non-unifiable, over any signature**
(support; ledger S0.H3c; the review of #519, item 9, "prove disjointness/exhaustiveness/
determinacy before congruence"): within a branch because the operand's guards do not unify
(`arrow_guards_apart`), across the branches because `inl` and `inr` clash (`injTerm_inj`). The
generated types' `copairOf_guards_apart` is its instance. -/
theorem copairOf_guards_apart (hf : RcShaped (arrowQuotientTyping B A) (arrowPlacement 0 1) f)
    (hg : RcShaped (arrowQuotientTyping C A) (arrowPlacement 0 1) g)
    (hF : CopairOf (rootSite 0) f g F) {n n' p p' : Nat} {π π' : Term signature} (hne : n ≠ n')
    (h : F.rayRef n p = some (LocalisedStellar.siteRay true (rootSite 0) π))
    (h' : F.rayRef n' p' = some (LocalisedStellar.siteRay true (rootSite 0) π')) :
    ¬ LocalisedStellar.Unifiable π π' := by
  have hop : ∀ c₀ : Bool,
      RcShaped (arrowQuotientTyping (side c₀ B C) A) (arrowPlacement 0 1) (cond c₀ g f) :=
    fun c₀ => by cases c₀ <;> assumption
  have hps : ∀ c₀ : Bool,
      PerStarArrow (arrowQuotientTyping (side c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => perStarArrow_of_rcShaped rfl (hop c₀)
  obtain ⟨src, hinj, hstar, -⟩ := hF.sides
  rcases hsc : src ⟨n, RawConstellation.isSome_of_rayRef h⟩ with ⟨c₀, k⟩
  rcases hsc' : src ⟨n', RawConstellation.isSome_of_rayRef h'⟩ with ⟨c₀', k'⟩
  obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
  obtain ⟨s', hs', hFs'⟩ := hstar _ c₀' k' hsc'
  rw [rayRef_of_tagged hs hFs] at h
  rw [rayRef_of_tagged hs' hFs'] at h'
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨r', hr', he'⟩ := Option.map_eq_some_iff.mp h'
  rcases tagRay_eq_siteRay ((hps c₀).arrowRay hr) he with ⟨-, -, π₀, rfl, rfl⟩ | ⟨hb, -⟩
  · rcases tagRay_eq_siteRay ((hps c₀').arrowRay hr') he' with ⟨-, -, π₀', rfl, rfl⟩ | ⟨hb, -⟩
    · rintro ⟨α, β, e⟩
      rw [subst_injTerm, subst_injTerm] at e
      obtain ⟨hcc, e₀⟩ := injTerm_inj e
      subst hcc
      have hkk : k ≠ k' := fun hkk => hne (by
        subst hkk
        exact congrArg Subtype.val (hinj _ _ (hsc.trans hsc'.symm)))
      exact arrow_guards_apart rfl (hop c₀) hkk hr hr' ⟨α, β, e₀⟩
    · cases hb
  · cases hb

/-- **A copairing of two R_c-shaped arrows is R_c-shaped, over any signature** (support; ledger
S0.sequent): a per-star arrow (`copairOf_perStarArrow`) with a star and pairwise non-unifiable
guards (`copairOf_guards_apart`), so R_c-shaped (`rcShaped_of_arrowShape`). The generated types'
`copairOf_rcShaped` is its instance. -/
theorem copairOf_rcShaped (hf : RcShaped (arrowQuotientTyping B A) (arrowPlacement 0 1) f)
    (hg : RcShaped (arrowQuotientTyping C A) (arrowPlacement 0 1) g)
    (hF : CopairOf (rootSite 0) f g F) :
    RcShaped (arrowQuotientTyping (.sum B C) A) (arrowPlacement 0 1) F := by
  have hp := copairOf_perStarArrow (perStarArrow_of_rcShaped rfl hf)
    (perStarArrow_of_rcShaped rfl hg) hF
  refine rcShaped_of_arrowShape rfl rfl hp.shape hp.typed hp.support ?_
    fun hne h h' => copairOf_guards_apart hf hg hF hne h h'
  obtain ⟨k, hk⟩ := exists_occurs_of_rcShaped hf
  obtain ⟨src, -, -, hsurj⟩ := hF.sides
  obtain ⟨c, -⟩ := hsurj false k hk
  exact ⟨c.val, c.property⟩

/-- **The relation of a copairing, over any signature** (support; ledger S0.sequent; TFb record
7230026267 §2, l. 49): for per-star arrows `f : B → A` and `g : C → A`, every copairing relates
`inl u` to what `f` relates `u` to, `inr u` to what `g` relates `u` to, and nothing else. An
equality of relations; each pair comes from one star, under its source star's own sort context and
substitution. The generated types' `arrowRel_copairOf` is its instance. No choice. -/
theorem arrowRel_copairOf (hf : PerStarArrow (arrowQuotientTyping B A) 0 1 f)
    (hg : PerStarArrow (arrowQuotientTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F)
    (x y : Term signature) :
    arrowQuotientRel (.sum B C) A F x y ↔
      (∃ u, x = inlTerm u ∧ arrowQuotientRel B A f u y) ∨
        (∃ u, x = inrTerm u ∧ arrowQuotientRel C A g u y) := by
  have hop : ∀ c₀ : Bool, PerStarArrow (arrowQuotientTyping (side c₀ B C) A) 0 1 (cond c₀ g f) :=
    fun c₀ => by cases c₀ <;> assumption
  obtain ⟨src, -, hstar, hsurj⟩ := hF.sides
  have key : arrowQuotientRel (.sum B C) A F x y ↔ ∃ c₀ u, x = injTerm c₀ u ∧
      arrowQuotientRel (side c₀ B C) A (cond c₀ g f) u y := by
    constructor
    · rintro ⟨n, s', Γ, hs', hΓ', p, q, π', t, hp, hq, σ, hσ, rfl, rfl⟩
      rcases hsc : src ⟨n, by rw [hs']; rfl⟩ with ⟨c₀, k⟩
      obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
      obtain rfl : s.mapRays (tagRay c₀ (rootSite 0)) = s' :=
        Option.some.inj (hFs.symm.trans hs')
      have hray : ∀ j : Fin s.1, ArrowRay (rootSite 0) (rootSite 1) (s.2 j) := fun j =>
        (hop c₀).arrowRay (rayRef_of_lt hs j.isLt)
      have hΓ : ∀ j, RayTyped S (arrowLocation (arrowQuotientTyping (side c₀ B C) A) 0 1)
          Γ (s.2 j) := fun j => (rayTyped_tagRay_iff c₀ (hray j)).mp (hΓ' j)
      rcases tagRay_eq_siteRay (hray p) hp with ⟨-, -, π, hπ, rfl⟩ | ⟨hb, -⟩
      · rcases tagRay_eq_siteRay (hray q) hq with ⟨hb, -⟩ | ⟨-, -, hq'⟩
        · cases hb
        · exact ⟨c₀, Term.subst σ π, subst_injTerm σ c₀ π,
            k, s, Γ, hs, hΓ, p, q, π, t, hπ, hq', σ, hσ, rfl, rfl⟩
      · cases hb
    · rintro ⟨c₀, u, rfl, k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩
      obtain ⟨c, hsc⟩ := hsurj c₀ k (by rw [hs]; rfl)
      obtain ⟨s₂, hs₂, hFs⟩ := hstar c c₀ k hsc
      obtain rfl : s₂ = s := Option.some.inj (hs₂.symm.trans hs)
      have hray : ∀ j : Fin s₂.1, ArrowRay (rootSite 0) (rootSite 1) (s₂.2 j) := fun j =>
        (hop c₀).arrowRay (rayRef_of_lt hs j.isLt)
      refine ⟨c.val, _, Γ, hFs, fun j => (rayTyped_tagRay_iff c₀ (hray j)).mpr (hΓ j), p, q,
        injTerm c₀ π, t, ?_, ?_, σ, hσ, subst_injTerm σ c₀ π, rfl⟩
      · show tagRay c₀ (rootSite 0) (s₂.2 p) = _
        rw [hp, tagRay_siteRay_true]
      · show tagRay c₀ (rootSite 0) (s₂.2 q) = _
        rw [hq]
        rfl
  rw [key]
  constructor
  · rintro ⟨c₀, u, rfl, h⟩
    cases c₀
    · exact .inl ⟨u, rfl, h⟩
    · exact .inr ⟨u, rfl, h⟩
  · rintro (⟨u, rfl, h⟩ | ⟨u, rfl, h⟩)
    · exact ⟨false, u, rfl, h⟩
    · exact ⟨true, u, rfl, h⟩

/-- **Exhaustiveness: a copairing of two exhaustive arrows is exhaustive, over any signature**
(support; ledger S0.sequent; B19): a closed value of `B + C` is `inl u` or `inr u` with `u` a value
of the summand (`isValue_sum_inv`), which `f`, or `g`, relates to something; so does the
copairing (`arrowRel_copairOf`). The generated types' `copairOf_exhaustiveAt` is its instance. No
choice. -/
theorem copairOf_exhaustiveAt (hf : PerStarArrow (arrowQuotientTyping B A) 0 1 f)
    (hg : PerStarArrow (arrowQuotientTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F)
    (hfe : ExhaustiveAt S (arrowLocation (arrowQuotientTyping B A) 0 1) (rootSite 0) B f)
    (hge : ExhaustiveAt S (arrowLocation (arrowQuotientTyping C A) 0 1) (rootSite 0) C g) :
    ExhaustiveAt S (arrowLocation (arrowQuotientTyping (.sum B C) A) 0 1) (rootSite 0)
      (.sum B C) F := by
  refine (exhaustiveAt_iff_arrowRel (copairOf_perStarArrow hf hg hF).shape).mpr fun v hv => ?_
  rcases isValue_sum_inv hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · obtain ⟨e, he⟩ := (exhaustiveAt_iff_arrowRel hf.shape).mp hfe u hu
    exact ⟨e, (arrowRel_copairOf hf hg hF _ e).mpr (.inl ⟨u, rfl, he⟩)⟩
  · obtain ⟨e, he⟩ := (exhaustiveAt_iff_arrowRel hg.shape).mp hge u hu
    exact ⟨e, (arrowRel_copairOf hf hg hF _ e).mpr (.inr ⟨u, rfl, he⟩)⟩

/-- **Determinacy: a copairing of two determinate arrows is determinate, over any signature**
(support; ledger S0.sequent; B19): each star's output is its source star's, whose variables occur
in the source guard `π` (`determinate_iff_outputs`), so in the tagged guard `inl π`, or `inr π`
(`hasVar_injTerm`). The generated types' `copairOf_determinate` is its instance. -/
theorem copairOf_determinate (hf : RcShaped (arrowQuotientTyping B A) (arrowPlacement 0 1) f)
    (hg : RcShaped (arrowQuotientTyping C A) (arrowPlacement 0 1) g)
    (hF : CopairOf (rootSite 0) f g F)
    (hfd : Determinate (arrowLocation (arrowQuotientTyping B A) 0 1) (arrowPlacement 0 1) f)
    (hgd : Determinate (arrowLocation (arrowQuotientTyping C A) 0 1) (arrowPlacement 0 1) g) :
    Determinate (arrowLocation (arrowQuotientTyping (.sum B C) A) 0 1) (arrowPlacement 0 1) F := by
  have hout : ∀ c₀ : Bool, ∀ k p q π t,
      (cond c₀ g f).rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      (cond c₀ g f).rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∀ x, t.HasVar x → π.HasVar x := fun c₀ => by
    cases c₀
    · exact (determinate_iff_outputs rfl rfl hf).mp hfd
    · exact (determinate_iff_outputs rfl rfl hg).mp hgd
  have hps : ∀ c₀ : Bool,
      PerStarArrow (arrowQuotientTyping (side c₀ B C) A) 0 1 (cond c₀ g f) := fun c₀ => by
    cases c₀
    · exact perStarArrow_of_rcShaped rfl hf
    · exact perStarArrow_of_rcShaped rfl hg
  refine (determinate_iff_outputs rfl rfl (copairOf_rcShaped hf hg hF)).mpr
    fun n p q π t hp hq x hx => ?_
  obtain ⟨src, -, hstar, -⟩ := hF.sides
  rcases hsc : src ⟨n, RawConstellation.isSome_of_rayRef hp⟩ with ⟨c₀, k⟩
  obtain ⟨s, hs, hFs⟩ := hstar _ c₀ k hsc
  rw [rayRef_of_tagged hs hFs] at hp hq
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨r', hr', he'⟩ := Option.map_eq_some_iff.mp hq
  rcases tagRay_eq_siteRay ((hps c₀).arrowRay hr) he with ⟨-, -, π₀, rfl, rfl⟩ | ⟨hb, -⟩
  · rcases tagRay_eq_siteRay ((hps c₀).arrowRay hr') he' with ⟨hb, -⟩ | ⟨-, -, rfl⟩
    · cases hb
    · exact hasVar_injTerm.mpr (hout c₀ k p q π₀ t hr hr' x hx)
  · cases hb

/-- **Membership: a copairing of two R_c-shaped members is an R_c-shaped member, over a signature
with a closed value of each sort** (generated; ledger G1.comp, given S0.* and S1.syntax):
R_c-shaped (`copairOf_rcShaped`) and exhaustive (`copairOf_exhaustiveAt`, the operands being
exhaustive by IC6), so a member (IC6 over any signature, `arrowSequent_iff_exhaustiveAt_at`).
Determinacy is neither asked nor given. The generated types' `copairOf_rcShaped_member` is its
instance. -/
theorem copairOf_rcShaped_member (hd : ∀ s, IsValue S s (d s))
    (hf : RcShaped (arrowQuotientTyping B A) (arrowPlacement 0 1) f)
    (hfm : arrowSequent (arrowQuotientTyping B A) 0 1 f)
    (hg : RcShaped (arrowQuotientTyping C A) (arrowPlacement 0 1) g)
    (hgm : arrowSequent (arrowQuotientTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    RcShaped (arrowQuotientTyping (.sum B C) A) (arrowPlacement 0 1) F ∧
      arrowSequent (arrowQuotientTyping (.sum B C) A) 0 1 F := by
  have hFs := copairOf_rcShaped hf hg hF
  exact ⟨hFs, (arrowSequent_iff_exhaustiveAt_at hd rfl rfl hFs).mpr (copairOf_exhaustiveAt
    (perStarArrow_of_rcShaped rfl hf) (perStarArrow_of_rcShaped rfl hg) hF
    ((arrowSequent_iff_exhaustiveAt_at hd rfl rfl hf).mp hfm)
    ((arrowSequent_iff_exhaustiveAt_at hd rfl rfl hg).mp hgm))⟩

/-- **Closure: a copairing of two case-defined arrows is a case-defined arrow `B + C → A`, with the
relation `[R_f, R_g]`, over a signature with a closed value of each sort** (generated; ledger
G1.comp, given S0.* and S1.syntax; TFb record 7230026267 §2, ll. 49 and 58): R_c-shaped and a member
(`copairOf_rcShaped_member`), determinate (`copairOf_determinate`), with `arrowRel_copairOf`'s
relation. No `HMGU`: the copairing is no execution. The generated types' `copairOf_caseArrow` is
its instance. -/
theorem copairOf_caseArrow (hd : ∀ s, IsValue S s (d s))
    (hf : CaseArrow (arrowQuotientTyping B A) 0 1 f)
    (hg : CaseArrow (arrowQuotientTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    CaseArrow (arrowQuotientTyping (.sum B C) A) 0 1 F ∧ ∀ x y,
      arrowQuotientRel (.sum B C) A F x y ↔
        (∃ u, x = inlTerm u ∧ arrowQuotientRel B A f u y) ∨
          (∃ u, x = inrTerm u ∧ arrowQuotientRel C A g u y) := by
  have hfs := hf.1.toRcShaped
  have hgs := hg.1.toRcShaped
  obtain ⟨hFs, hFm⟩ := copairOf_rcShaped_member hd hfs hf.2 hgs hg.2 hF
  exact ⟨⟨⟨hFs, copairOf_determinate hfs hgs hF hf.1.determinate hg.1.determinate⟩, hFm⟩,
    arrowRel_copairOf (perStarArrow_of_rcShaped rfl hfs) (perStarArrow_of_rcShaped rfl hgs) hF⟩

/-- **Every copairing of two representatives is a representative, over a signature with a closed
value of each sort** (generated; ledger G1.comp, given S0.* and S1.syntax): `CopairingsAt S`, by
`copairOf_caseArrow`. -/
theorem copairings_at (hd : ∀ s, IsValue S s (d s)) : CopairingsAt S :=
  fun _ _ _ f g _ hF => (copairOf_caseArrow hd f.2 g.2 hF).1

/-- **Witness independence, over a signature with a sort oracle and a closed value of each sort**
(generated; ledger G1.comp, given S0.* and S1.syntax; the review of #519, item 9): for case-defined
`f ≃_c f'` and `g ≃_c g'`, every copairing of `f` and `g` is `≃_c` to every copairing of `f'` and
`g'`: their relations `[R_f, R_g]` and `[R_f', R_g']` are equal, `≃_c` being equality of the
relations (D1-b at the fixed typing, `arrowQuotientSeparation_at`). The generated types'
`copairOf_congr` is its instance. -/
theorem copairOf_congr (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    {f' g' F' : RawConstellation signature}
    (hf : CaseArrow (arrowQuotientTyping B A) 0 1 f)
    (hf' : CaseArrow (arrowQuotientTyping B A) 0 1 f')
    (hg : CaseArrow (arrowQuotientTyping C A) 0 1 g)
    (hg' : CaseArrow (arrowQuotientTyping C A) 0 1 g')
    (hff : EquivC (arrowLocation (arrowQuotientTyping B A) 0 1) f f')
    (hgg : EquivC (arrowLocation (arrowQuotientTyping C A) 0 1) g g')
    (hF : CopairOf (rootSite 0) f g F) (hF' : CopairOf (rootSite 0) f' g' F') :
    EquivC (arrowLocation (arrowQuotientTyping (.sum B C) A) 0 1) F F' := by
  obtain ⟨hFc, hFrel⟩ := copairOf_caseArrow hd hf hg hF
  obtain ⟨hFc', hFrel'⟩ := copairOf_caseArrow hd hf' hg' hF'
  have hfr := (arrowQuotientSeparation_at O B A ⟨f, hf⟩ ⟨f', hf'⟩).mp hff
  have hgr := (arrowQuotientSeparation_at O C A ⟨g, hg⟩ ⟨g', hg'⟩).mp hgg
  refine (arrowQuotientSeparation_at O (.sum B C) A ⟨F, hFc⟩ ⟨F', hFc'⟩).mpr fun x y => ?_
  rw [hFrel, hFrel']
  exact or_congr (exists_congr fun u => and_congr_right fun _ => hfr u y)
    (exists_congr fun u => and_congr_right fun _ => hgr u y)

/-- **Copairings of `≃_c` representatives are `≃_c`, over a signature with a sort oracle and a
closed value of each sort** (generated; ledger G1.comp, given S0.* and S1.syntax):
`CopairCongrAt S`, by `copairOf_congr`. -/
theorem copairCongr_at (O : SortOracle S) (hd : ∀ s, IsValue S s (d s)) : CopairCongrAt S :=
  fun _ _ _ f f' g g' hff hgg _ _ hF hF' => copairOf_congr O hd f.2 f'.2 g.2 g'.2 hff hgg hF hF'

/-- **β, for every actual cut, over a signature with a sort oracle and a closed value of each
sort** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire; TFb record 7230026267 §2,
l. 64, "[f, g]∘inl ~ps f"; IK report l. 334): for case-defined `f : B → A` and `g : C → A`, every
copairing `F`, and every execution of the wired cut of `ι₁` (resp. `ι₂`) against `F`, the
execution is `≃_c` to `f` (resp. `g`). Lemma A at the fixed typing gives the composite's relation,
`R_F ∘ R_{ι₁}`, which is `R_f`; D1-b gives `≃_c`. Only `≃_c` is claimed, not the sources' `~ps`. No
`HMGU`: the execution is supplied. The generated types' `copairOf_beta` is its instance. -/
theorem copairOf_beta (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hA : arrowQuotientLemmaAAt S) (hf : CaseArrow (arrowQuotientTyping B A) 0 1 f)
    (hg : CaseArrow (arrowQuotientTyping C A) 0 1 g) (hF : CopairOf (rootSite 0) f g F) :
    (∀ E, CompositeExecution 1 (injArrow false) F E →
        EquivC (arrowLocation (arrowQuotientTyping B A) 0 1) E f) ∧
      ∀ E, CompositeExecution 1 (injArrow true) F E →
        EquivC (arrowLocation (arrowQuotientTyping C A) 0 1) E g := by
  obtain ⟨hFc, hFrel⟩ := copairOf_caseArrow hd hf hg hF
  refine ⟨fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨hEc, hErel⟩ := hA B (.sum B C) A ⟨_, caseArrow_injArrow hd false B C⟩ ⟨F, hFc⟩ E hE
    refine (arrowQuotientSeparation_at O B A ⟨E, hEc⟩ ⟨f, hf⟩).mpr fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨-, rfl⟩ := (arrowRel_injArrow hd false B C x y).mp hy
      rcases (hFrel _ z).mp hyz with ⟨u, hu, hz⟩ | ⟨u, hu, -⟩
      · rwa [← inlTerm_inj hu] at hz
      · exact absurd hu inlTerm_ne_inrTerm
    · intro hz
      exact ⟨inlTerm x, (arrowRel_injArrow hd false B C x _).mpr ⟨(isValue_of_rel hz).1, rfl⟩,
        (hFrel _ z).mpr (.inl ⟨x, rfl, hz⟩)⟩
  · obtain ⟨hEc, hErel⟩ := hA C (.sum B C) A ⟨_, caseArrow_injArrow hd true B C⟩ ⟨F, hFc⟩ E hE
    refine (arrowQuotientSeparation_at O C A ⟨E, hEc⟩ ⟨g, hg⟩).mpr fun x z => ?_
    rw [hErel]
    constructor
    · rintro ⟨y, hy, hyz⟩
      obtain ⟨-, rfl⟩ := (arrowRel_injArrow hd true B C x y).mp hy
      rcases (hFrel _ z).mp hyz with ⟨u, hu, -⟩ | ⟨u, hu, hz⟩
      · exact absurd hu.symm inlTerm_ne_inrTerm
      · rwa [← inrTerm_inj hu] at hz
    · intro hz
      exact ⟨inrTerm x, (arrowRel_injArrow hd true B C x _).mpr ⟨(isValue_of_rel hz).1, rfl⟩,
        (hFrel _ z).mpr (.inr ⟨x, rfl, hz⟩)⟩

/-- **η, for every actual cut, over a signature with a sort oracle and a closed value of each
sort** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire; TFb record 7230026267 §2,
l. 65): for a case-defined `h : B + C → A`, every execution `E₁` of `ι₁` against `h`, every `E₂`
of `ι₂` against `h`, and every copairing `F` of the two, `F ≃_c h`. `E₁` and `E₂` are case-defined
with relations `R_h ∘ R_{ι₁}` and `R_h ∘ R_{ι₂}` (Lemma A at the fixed typing); so `F` is
(`copairOf_caseArrow`), with the relation `R_h`, a value of `B + C` being an `inl` or an `inr`
(`isValue_sum_inv`); D1-b gives `≃_c`. No `HMGU`: the executions are supplied. The generated
types' `copairOf_eta` is its instance. -/
theorem copairOf_eta (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hA : arrowQuotientLemmaAAt S) {h E₁ E₂ : RawConstellation signature}
    (hh : CaseArrow (arrowQuotientTyping (.sum B C) A) 0 1 h)
    (h₁ : CompositeExecution 1 (injArrow false) h E₁)
    (h₂ : CompositeExecution 1 (injArrow true) h E₂) (hF : CopairOf (rootSite 0) E₁ E₂ F) :
    EquivC (arrowLocation (arrowQuotientTyping (.sum B C) A) 0 1) F h := by
  obtain ⟨hE₁c, hE₁rel⟩ := hA B (.sum B C) A ⟨_, caseArrow_injArrow hd false B C⟩ ⟨h, hh⟩ E₁ h₁
  obtain ⟨hE₂c, hE₂rel⟩ := hA C (.sum B C) A ⟨_, caseArrow_injArrow hd true B C⟩ ⟨h, hh⟩ E₂ h₂
  obtain ⟨hFc, hFrel⟩ := copairOf_caseArrow hd hE₁c hE₂c hF
  refine (arrowQuotientSeparation_at O (.sum B C) A ⟨F, hFc⟩ ⟨h, hh⟩).mpr fun x y => ?_
  rw [hFrel]
  constructor
  · rintro (⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩)
    · obtain ⟨v, hv, hvy⟩ := (hE₁rel u y).mp hu
      obtain ⟨-, rfl⟩ := (arrowRel_injArrow hd false B C u v).mp hv
      exact hvy
    · obtain ⟨v, hv, hvy⟩ := (hE₂rel u y).mp hu
      obtain ⟨-, rfl⟩ := (arrowRel_injArrow hd true B C u v).mp hv
      exact hvy
  · intro hxy
    rcases isValue_sum_inv (isValue_of_rel hxy).1 with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · exact .inl ⟨u, rfl, (hE₁rel u y).mpr ⟨inlTerm u,
        (arrowRel_injArrow hd false B C u _).mpr ⟨hu, rfl⟩, hxy⟩⟩
    · exact .inr ⟨u, rfl, (hE₂rel u y).mpr ⟨inrTerm u,
        (arrowRel_injArrow hd true B C u _).mpr ⟨hu, rfl⟩, hxy⟩⟩

/-! ### On the classes -/

variable (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)

/-- **Every copairing computes the copairing class** (generated; ledger G1.comp, given S0.* and
S1.syntax): for representatives `f` and `g`, every copairing of theirs, however its stars are
indexed, lies in the class `copair [f] [g]`, by `CopairCongrAt S`. An equality of classes, at every
proof of the statements that copairing reads. The generated types' `CaseHom.copair_ofRep` is its
instance. -/
theorem copair_ofRep (f : ArrowQuotientRep B A) (g : ArrowQuotientRep C A)
    (hF : CopairOf (rootSite 0) f.1 g.1 F) :
    copair hk hkc (ArrowQuotientHom.ofRep f) (ArrowQuotientHom.ofRep g) =
      ArrowQuotientHom.ofRep ⟨F, hk A B C f g F hF⟩ :=
  Quotient.sound (hkc A B C f f g g (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) _ _
    (copairOf_copairing (rootSite 0) f.1 g.1) hF)

variable (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
  (hc : arrowQuotientCongrAt S)

/-- **β on the classes: `[p, q] ∘ ι₁ = p` and `[p, q] ∘ ι₂ = q`, through the owner's
composition** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): `copairOf_beta` on
the written-out copairing and the chosen composite (`ArrowQuotientRep.comp_spec`), at every proof
of the statements that composition and copairing read, over a signature with a sort oracle and a
closed value of each sort. The generated types' `CaseHom.copair_inl` and `CaseHom.copair_inr` are
its instance. -/
theorem copair_inl_inr (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (p : ArrowQuotientHom B A) (q : ArrowQuotientHom C A) :
    ArrowQuotientHom.comp hex hA hc (inl hj B C) (copair hk hkc p q) = p ∧
      ArrowQuotientHom.comp hex hA hc (inr hj B C) (copair hk hkc p q) = q :=
  ⟨Quotient.inductionOn₂ p q fun f g => Quotient.sound
      ((copairOf_beta O hd hA f.2 g.2 (copairOf_copairing (rootSite 0) f.1 g.1)).1 _
        (ArrowQuotientRep.comp_spec hex hA _ (copairRep hk f g))),
    Quotient.inductionOn₂ p q fun f g => Quotient.sound
      ((copairOf_beta O hd hA f.2 g.2 (copairOf_copairing (rootSite 0) f.1 g.1)).2 _
        (ArrowQuotientRep.comp_spec hex hA _ (copairRep hk f g)))⟩

/-- **η on the classes: `[h ∘ ι₁, h ∘ ι₂] = h`, through the owner's composition** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire): `copairOf_eta` on the chosen composites and
their written-out copairing, at every proof of the statements that composition and copairing read,
over a signature with a sort oracle and a closed value of each sort. The generated types'
`CaseHom.copair_eta` is its instance. -/
theorem copair_eta (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (h : ArrowQuotientHom (.sum B C) A) :
    copair hk hkc (ArrowQuotientHom.comp hex hA hc (inl hj B C) h)
      (ArrowQuotientHom.comp hex hA hc (inr hj B C) h) = h :=
  Quotient.inductionOn h fun h => Quotient.sound
    (copairOf_eta O hd hA h.2 (ArrowQuotientRep.comp_spec hex hA _ h)
      (ArrowQuotientRep.comp_spec hex hA _ h) (copairOf_copairing (rootSite 0) _ _))

/-- **Uniqueness, from η** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): a class
`h` with `h ∘ ι₁ = p` and `h ∘ ι₂ = q` is `[p, q]` (`copair_eta`). The generated types'
`CaseHom.eq_copair` is its instance. -/
theorem eq_copair (O : SortOracle S) (hd : ∀ s, IsValue S s (d s)) {p : ArrowQuotientHom B A}
    {q : ArrowQuotientHom C A} {h : ArrowQuotientHom (.sum B C) A}
    (h₁ : ArrowQuotientHom.comp hex hA hc (inl hj B C) h = p)
    (h₂ : ArrowQuotientHom.comp hex hA hc (inr hj B C) h = q) : h = copair hk hkc p q := by
  rw [← h₁, ← h₂, copair_eta hj hk hkc hex hA hc O hd]

omit hk hkc in
/-- **`B + C` is a coproduct in the owner's category, relative to every sort** (generated; ledger
G1.comp, given S0.*, S1.syntax and S1.wire; TFb record 7230026267 §2, l. 57; IK report l. 331): at
every proof of the category's hypotheses, over a signature with a sort oracle and a closed value of
each sort, every two classes `p : B → Z` and `q : C → Z` factor through the injections by the
copairing (`copair_inl_inr`), uniquely (`eq_copair`). The generated types'
`caseArrowCategory_isCoprod` is its instance. -/
theorem isCoprod (O : SortOracle S) (hd : ∀ s, IsValue S s (d s))
    (hι : arrowQuotientIdentityAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (B C : CaseSort S.Base) :
    (arrowQuotientCategoryOf hι hex hA hc hl).IsCoprod (fun _ => True) (inl hj B C)
      (inr hj B C) :=
  fun _ _ p q => ⟨copair (copairings_at hd) (copairCongr_at O hd) p q,
    copair_inl_inr hj (copairings_at hd) (copairCongr_at O hd) hex hA hc O hd p q,
    fun _ h₁ h₂ => eq_copair hj (copairings_at hd) (copairCongr_at O hd) hex hA hc O hd h₁ h₂⟩

end Coproducts

/-- **`injections`, proved** (generated; ledger G1.comp, given S0.* and S1.syntax): at every two
sorts the injections are R_c-shaped and members, determinate, so representatives
(`caseArrow_injArrow`, `injections_at`), with the relations of `arrowRel_injArrow`. -/
theorem injections_holds : injections :=
  fun _ _ hd => ⟨fun B C => ⟨⟨(caseArrow_injArrow hd false B C).1.toRcShaped,
        (caseArrow_injArrow hd false B C).2⟩,
      ⟨(caseArrow_injArrow hd true B C).1.toRcShaped, (caseArrow_injArrow hd true B C).2⟩⟩,
    fun B C => ⟨(caseArrow_injArrow hd false B C).1.determinate,
      (caseArrow_injArrow hd true B C).1.determinate⟩,
    injections_at hd,
    fun B C x y => ⟨arrowRel_injArrow hd false B C x y, arrowRel_injArrow hd true B C x y⟩⟩

/-- **`copairings`, proved** (generated; ledger G1.comp, given S0.* and S1.syntax): existence
(`exists_copairOf`); typing and relation (`copairOf_perStarArrow`, `arrowRel_copairOf`);
membership (`copairOf_rcShaped_member`); determinacy (`copairOf_determinate`); closure and witness
independence (`copairings_at`, `copairCongr_at`). -/
theorem copairings_holds : copairings :=
  fun _ => ⟨fun f g => exists_copairOf (rootSite 0) f g,
    fun _ _ _ _ _ _ hf hg hF => ⟨copairOf_perStarArrow hf hg hF, arrowRel_copairOf hf hg hF⟩,
    fun _ hd _ _ _ _ _ _ hf hfm hg hgm hF => copairOf_rcShaped_member hd hf hfm hg hgm hF,
    fun _ _ _ _ _ _ hf hg hfd hgd hF => copairOf_determinate hf hg hF hfd hgd,
    fun _ hd => ⟨copairings_at hd, fun O => copairCongr_at O hd⟩⟩

/-- **`copairLaws`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): β and η
for every actual cut (`copairOf_beta`, `copairOf_eta`), and on the classes (`copair_inl_inr`,
`copair_eta`). -/
theorem copairLaws_holds : copairLaws :=
  fun _ O _ hd hj hA => ⟨fun _ _ _ f g _ E hF =>
      ⟨fun hE => (copairOf_beta O hd hA f.2 g.2 hF).1 E hE,
        fun hE => (copairOf_beta O hd hA f.2 g.2 hF).2 E hE⟩,
    fun _ _ _ h _ _ _ h₁ h₂ hF => copairOf_eta O hd hA h.2 h₁ h₂ hF,
    fun hk hkc hex hc => ⟨fun _ _ _ p q => copair_inl_inr hj hk hkc hex hA hc O hd p q,
      fun _ _ _ h => copair_eta hj hk hkc hex hA hc O hd h⟩⟩

/-- **`coproducts`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire):
`isCoprod`. -/
theorem coproducts_holds : coproducts :=
  fun _ O _ hd hj hι hex hA hc hl B C => isCoprod hj hex hA hc O hd hι hl B C

end ArrowQuotientUniversal

end TranscendentalSyntax.MLL.CaseTyped
