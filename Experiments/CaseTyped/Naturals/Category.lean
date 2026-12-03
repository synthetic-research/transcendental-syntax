import Experiments.CaseTyped.Naturals.CategoryTargets
import Experiments.CaseTyped.Naturals.PM
import Experiments.CaseTyped.Naturals.Composition
import Experiments.CaseTyped.ArrowCategory

/-!
# R_c⁺ with N: the category of case-defined arrows `M_c^N`, bundled, and its comparison with PM

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the last step of P3's fourth proof wave, which
the reviews of #524 and #525 ask (6157092229, item 7: "PM adequacy and quotient/category
comparison"; 6164060826, item 7: "Bundle the quotient category and prove the comparison on
objects/homs, identity and composition with conditional execution existence; explicit
finite-signature embedding follows only once defined"). It proves the three targets of
`CaseTyped.Naturals.CategoryTargets`, each in full: `natArrowTypingImmaterial`, `natArrowCategory`
(IK's K1) and `natArrowCategoryComparison` (IK's K2 on the category).

**What it proves.**
- *The typing is immaterial, over any sort signature* (`arrowLocation_congr_at`,
  `rcShaped_arrow_congr_at`, `determinate_arrow_congr_at`, `rcAdmissible_arrow_congr_at`,
  `arrowSequent_congr_at`, `caseArrow_congr_at`): the location of `⊢ A^⊥, B` and its case-defined
  arrows read the assignment `κ` at the two atoms only, through their sorts. These are the general
  forms of `CaseTyped.ArrowCategory`'s six lemmas, which are stated at the generated types; its
  other typing lemmas, on the placement alone (`inputSite_arrow_congr`, `inputRayAt_arrow_congr`,
  `admissibleShaped_arrow_congr`), and `compositeExecution_cutAtom` mention no signature, and are
  used as they are. At N: `arrowLocation_natArrowTyping`, `caseArrow_natArrowTyping_iff`, and the
  target `natArrowTypingImmaterial_holds`.
- *The laws at the fixed typing*, from the five composition targets at N
  (`CaseTyped.Naturals.Composition`) at a typing of three or four atoms: composites exist with
  principal unifiers (`exists_composite_natTyping`), each is a case-defined arrow with relation
  `R_g ∘ R_f` (`composite_natTyping`, Lemma A), `≃_c` is a congruence
  (`composite_congr_natTyping`), the identity star is a case-defined arrow and a unit
  (`caseArrow_idArrow_natTyping`, `units_natTyping`), and composition is associative
  (`assoc_natTyping`). With them, Result S at the fixed typing (`equivC_iff_natArrowRel`) and the
  identity's relation, the diagonal of `V_A` (`natArrowRel_idArrow`).
- *The bundled category, under `HMGU`*: `≃_c` as a setoid on the representatives
  (`natArrowSetoid`), the quotient hom-types (`NatHom`, with `NatHom.ofRep`,
  `NatHom.ofRep_eq_ofRep_iff` and `NatHom.exists_rep`), the identity class (`NatArrowRep.id`,
  `NatHom.id`), composition on the classes (`NatHom.comp`), which takes `HMGU` and composes by a
  chosen execution of the wired cut (`NatArrowRep.comp`, `NatArrowRep.comp_spec`), every actual cut
  computing the same class (`NatHom.comp_ofRep`), the unit and associativity equations
  (`NatHom.id_comp`, `NatHom.comp_id`, `NatHom.comp_assoc`), and the category as
  `LocalisedStellar.CategoryData` (`natCaseArrowCategory`). It is a category of the case-defined
  arrows of `M_c^N` in the sense of the specification (`isNatArrowCategory_natCaseArrowCategory`),
  which gives the target `natArrowCategory_holds`.
- *The comparison with PM, for every such category* (`natArrowCategoryComparison_holds`): on
  objects (`sort_eq_of_values_eq`), on homs (K2's two clauses, `isPMFunction_of_caseArrow` and
  `exists_caseArrow_of_isPMFunction`, and Result S), on identities and on composition (Lemma A),
  the last given an execution.
- *The comparison on the bundled hom-types*: a class goes to its relation (`NatHom.rel`,
  `NatHom.rel_ofRep`), a function of PM (`NatHom.isPMFunction_rel`); the map is injective
  (`NatHom.rel_injective`), faithful, and onto PM (`NatHom.exists_rel_of_isPMFunction`); it sends
  the identity to the diagonal (`NatHom.rel_id`) and a composite to the relational composite
  (`NatHom.rel_comp`).

**Source contract.** IK report l. 76 and §1.5, l. 286 (K1: "M_c^N is a category, by A4.
M_c^N(A, B) = {exhaustive admissible arrows}/≃_c"); l. 78 and §1.5, ll. 299–304 (Theorem K2: "Φ :
M_c^N → Set, τ ↦ V_τ, [f] ↦ f̄, is: a functor, by A4; faithful, by S; injective on objects: V_τ
determines τ. Its image is PM"); §1.4, ll. 265–272 (A4). VIK report l. 18 and ll. 89–95. Read-only
in the Gate 0 notes (reports/IK-final-report.md, reports/VIK-final-report.md). The reviews of #524
(6157092229, items 5 and 7) and of #525 (6164060826, items 5 and 7); for the bundle's shape, the
reviews of #496 and #498 that `CaseTyped.ArrowCategory` follows at the generated types.

**What is not claimed.**
- *An embedding of the generated types' category*, a functor to or from it, or a comparison of
  `natCaseArrowCategory` with `CaseTyped.ArrowCategory`'s `caseArrowCategory`: none is stated
  here. The embedding is `CaseTyped.Naturals.GeneratedEmbedding`'s, a fully faithful transfer
  from that category to this one.
- *PM as a category*, or an isomorphism of categories as one object: here PM stays a predicate on
  relations, and the comparison is the map `NatHom.rel` with its properties. PM's own hom-types
  and category, and the comparison bundled as a fully faithful transfer, are P3's fifth proof
  wave's (`CaseTyped.Naturals.PMCategoryTargets`, `CaseTyped.Naturals.PMCategory`).
- *Universal properties in the category*: products, coproducts, the terminal object,
  distributivity, the isomorphism `[z, s]`, the absence of an initial object, exponentials. Their
  targets stay stated on representatives (`CaseTyped.Naturals.Targets`), but `noInitialObject`,
  which `CaseTyped.Naturals.NoInitialObject` proves, with its form on the hom-types `NatHom`.
- *A natural-number object, formation or recursion*, and anything unconditional or univalent: the
  category exists under `HMGU`.
- *That a category with the specification's data is unique*: with principal unifiers its
  identities and composites are determined on the classes, so it is, up to a unique isomorphism
  over the objects and the classes, by hand; no such statement is in Lean.

**Choices made here.**
- *The bundle is N's, built here*, as the brief of this wave asks: `CaseTyped.ArrowCategory` is not
  edited. A bundle over a sort signature, with a sort oracle, a code of its sorts and a value of
  each sort, came after this module: `CaseTyped.ArrowQuotient`'s owner has
  `CaseTyped.ArrowCategory`'s (`CaseArrowRep`, `CaseHom` and its operations and laws,
  `caseArrowCategory`, the five laws at the fixed typing) and this module's as its instances at
  `genSignature` and at `natSignature`, by `rfl` (`CaseTyped.ArrowQuotientGenerated`,
  `CaseTyped.Naturals.ArrowQuotient`). Neither module is defined from the owner; only the two
  comparisons, with FinSet there and with PM here, are particular. The typing lemmas over a
  signature are stated here, and the owner proves its own copies of them.
- *Composition is written `NatHom.comp hMGU f g`, `f` first*, as `CompositeExecution` reads its
  factors and as `CaseHom.comp` does; `natCaseArrowCategory`'s `comp g f` is `g ∘ f`.
- *The comparison's map goes to relations*, `Term → Term → Prop`, with `IsPMFunction` as a
  property, the form in which PM is stated; at the generated types `CaseHom.toFun` goes to
  functions between value types, which is not followed here: no value type of N is built.
- *A chosen composite*: `NatArrowRep.comp` chooses an execution by `Classical.choose`, its
  existence being a proposition; every actual cut stays apart from that choice
  (`NatHom.comp_ofRep`).

**Choice.** The typing lemmas over a signature, `arrowLocation_natArrowTyping`,
`caseArrow_natArrowTyping_iff`, `natArrowRel_idArrow`, `natArrowSetoid`, `NatHom`, `NatHom.ofRep`,
`NatHom.ofRep_eq_ofRep_iff` and `NatHom.exists_rep` use no choice. Every other declaration here
uses `Classical.choice`: through `CompositeExecution` (`SiteRelocation.relocate`, `freezeRay`),
through the composition targets at N, the identity's membership, Result S and K2's clauses (IC6,
D1-b, Lemma L's Ramsey step), and, in `NatArrowRep.comp`, through the choice of a composite.

**Ledger** (plan §4). Scope: naturals. Generated here: `natArrowTypingImmaterial_holds` (G3.PM,
given S0.* and S3.N); `exists_composite_natTyping`, `natArrowCategory_holds`,
`isNatArrowCategory_natCaseArrowCategory`, `NatHom.comp_ofRep`, `NatHom.id_comp`,
`NatHom.comp_id`, `NatHom.comp_assoc` and `NatHom.rel_comp` (G3.PM, given S0.*, S1.wire, L.hMGU
and S3.N); `composite_natTyping`, `composite_congr_natTyping`, `units_natTyping`,
`assoc_natTyping` and `natArrowCategoryComparison_holds` (G3.PM, given S0.*, S1.wire and S3.N);
`caseArrow_idArrow_natTyping`, `equivC_iff_natArrowRel`, `NatHom.isPMFunction_rel`,
`NatHom.rel_injective`, `NatHom.exists_rel_of_isPMFunction` and `NatHom.rel_id` (G3.PM, given S0.*
and S3.N).
Support, proved: the six typing lemmas over a signature, `arrowLocation_natArrowTyping`,
`caseArrow_natArrowTyping_iff` and `natArrowRel_idArrow` (S0.sequent), `NatHom.ofRep_eq_ofRep_iff`,
`NatHom.exists_rep`, `NatArrowRep.comp_spec` and `NatHom.rel_ofRep` (G3.PM). Support, data:
`natArrowSetoid`, `NatHom`, `NatHom.ofRep`, `NatArrowRep.id`, `NatHom.id`, `NatArrowRep.comp`,
`NatHom.comp`, `natCaseArrowCategory` and `NatHom.rel` (G3.PM). The three targets of
`CaseTyped.Naturals.CategoryTargets` (G3.PM) are proved here.

**Imports.** `CaseTyped.Naturals.CategoryTargets`, for the statements and the representatives;
`CaseTyped.Naturals.PM`, for K2's clauses (`sort_eq_of_values_eq`, `isPMFunction_of_caseArrow`,
`exists_caseArrow_of_isPMFunction`, `IsPMFunction.congr`); `CaseTyped.Naturals.Composition`, for
the five composition targets at N, and through it `CaseTyped.Naturals.Instances`
(`separationNat_holds`), `CaseTyped.Naturals.InternalCompletenessAt` (`isValue_natValue`) and
`CaseTyped.Composition` (`caseArrow_idArrow_at`, `arrowRel_idArrow_at`, `idArrow_eq_listStar`);
`CaseTyped.ArrowCategory`, for the typing lemmas that mention no signature
(`inputSite_arrow_congr`, `inputRayAt_arrow_congr`, `admissibleShaped_arrow_congr`,
`compositeExecution_cutAtom`). Core's `Quotient` and `Function.Injective`. No calibration module
is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The typing is immaterial, over a sort signature

The general forms of `CaseTyped.ArrowCategory`'s typing lemmas, which are stated at the generated
types: the location of `⊢ A^⊥, B` and its case-defined arrows read the assignment `κ` at the two
atoms only, through their sorts. The proofs are that module's, the signature being a parameter. -/

section Typing

variable {S : SortSignature} {κ κ' : Nat → Option (CaseSort S.Base)} {a b a' b' : Nat}

/-- **The location of `⊢ A^⊥, B` reads `κ` at its two atoms only, over a sort signature** (support;
ledger S0.sequent): the general form of `CaseTyped.arrowLocation_congr`. No choice. -/
theorem arrowLocation_congr_at (ha : κ a = κ' a') (hb : κ b = κ' b') :
    arrowLocation κ a b = arrowLocation κ' a' b' := by
  simp only [arrowLocation, placedLocation, arrowPlacement, rootPlacement, formulaLocation, ha, hb]

/-- **R_c-shape at `⊢ A^⊥, B` reads `κ` at its two atoms only, over a sort signature** (support;
ledger S0.sequent): the general form of `CaseTyped.rcShaped_arrow_congr`; its location through
`arrowLocation_congr_at`, and its placement through the sites, the input site and R00's admissible
shape, which mention no signature. No choice. -/
theorem rcShaped_arrow_congr_at (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcShaped κ (arrowPlacement a b) f ↔ RcShaped κ' (arrowPlacement a' b') f := by
  have hL : placedLocation κ (arrowPlacement a b) = placedLocation κ' (arrowPlacement a' b') :=
    arrowLocation_congr_at ha hb
  have hI := inputSite_arrow_congr (a := a) (b := b) (a' := a') (b' := b')
  have hR := inputRayAt_arrow_congr (a := a) (b := b) (a' := a') (b' := b')
  constructor
  · intro h
    refine ⟨h.support, hL ▸ h.typed, hL ▸ h.splits, ?_, fun k d hd => ?_, fun B hB => ?_⟩
    · unfold OneInputPerStar
      rw [← hR]
      exact h.oneInput
    · rw [← hI]
      exact h.splitsAtInputs k d (hL ▸ hd)
    · exact admissibleShaped_arrow_congr.mp (h.branches B (hL ▸ hB))
  · intro h
    refine ⟨h.support, hL ▸ h.typed, hL ▸ h.splits, ?_, fun k d hd => ?_, fun B hB => ?_⟩
    · unfold OneInputPerStar
      rw [hR]
      exact h.oneInput
    · rw [hI]
      exact h.splitsAtInputs k d (hL ▸ hd)
    · exact admissibleShaped_arrow_congr.mp (h.branches B (hL ▸ hB))

/-- **So does determinacy** (support; ledger S0.sequent): the general form of
`CaseTyped.determinate_arrow_congr`. No choice. -/
theorem determinate_arrow_congr_at (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) f ↔
      Determinate (arrowLocation κ' a' b') (arrowPlacement a' b') f := by
  unfold Determinate
  rw [arrowLocation_congr_at ha hb,
    inputSite_arrow_congr (a := a) (b := b) (a' := a') (b' := b')]

/-- **And R_c-admissibility** (support; ledger S0.sequent): the general form of
`CaseTyped.rcAdmissible_arrow_congr`. No choice. -/
theorem rcAdmissible_arrow_congr_at (ha : κ a = κ' a') (hb : κ b = κ' b')
    {f : RawConstellation signature} :
    RcAdmissible κ (arrowPlacement a b) f ↔ RcAdmissible κ' (arrowPlacement a' b') f :=
  ⟨fun h => ⟨(rcShaped_arrow_congr_at ha hb).mp h.toRcShaped,
      (determinate_arrow_congr_at ha hb).mp h.determinate⟩,
    fun h => ⟨(rcShaped_arrow_congr_at ha hb).mpr h.toRcShaped,
      (determinate_arrow_congr_at ha hb).mpr h.determinate⟩⟩

/-- **The members of `⊢ A^⊥, B` read `κ` at its two atoms only, through their sorts, over a sort
signature** (support; ledger S0.sequent): the general form of `CaseTyped.arrowSequent_congr`. At a
case-typed atom the two literals read the sort, not the atom's index. No choice. -/
theorem arrowSequent_congr_at {A B : CaseSort S.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B) :
    arrowSequent κ a b = arrowSequent κ' a' b' := by
  simp only [arrowSequent, sequentC, placedC, placedTestsC, testsC, interpC, posLiteral,
    negLiteral, formulaLocation, placedLocation, literalLocation, rootPlacement, ha, hb, ha', hb']

/-- **The case-defined arrows `A → B` do not depend on the typing, over a sort signature**
(support; ledger S0.sequent): the general form of `CaseTyped.caseArrow_congr`. At every `κ`, `a`
and `b` with `κ a = some A` and `κ b = some B` they are the same constellations. No choice. -/
theorem caseArrow_congr_at {A B : CaseSort S.Base} (ha : κ a = some A)
    (ha' : κ' a' = some A) (hb : κ b = some B) (hb' : κ' b' = some B)
    {f : RawConstellation signature} :
    CaseArrow κ a b f ↔ CaseArrow κ' a' b' f := by
  unfold CaseArrow
  rw [rcAdmissible_arrow_congr_at (ha.trans ha'.symm) (hb.trans hb'.symm),
    arrowSequent_congr_at ha ha' hb hb']

end Typing

/-! ## The laws at the fixed typing

The composition targets at N, stated at one assignment with the factors at distinct atoms, read at
the typing of three or four atoms `fun n => [A, B, C][n]?` and carried to the fixed typing
`natArrowTyping`, as `CaseTyped.ArrowCategory` does at the generated types. -/

section NatTyping

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}
  {A B C D : CaseSort natSignature.Base} {f g h E : RawConstellation signature}

/-- **The location of `⊢ A^⊥, B` is the fixed typing's** (support; ledger S0.sequent). No
choice. -/
theorem arrowLocation_natArrowTyping (ha : κ a = some A) (hb : κ b = some B) :
    arrowLocation κ a b = arrowLocation (natArrowTyping A B) 0 1 :=
  arrowLocation_congr_at ha hb

/-- **So are its case-defined arrows** (support; ledger S0.sequent). No choice. -/
theorem caseArrow_natArrowTyping_iff (ha : κ a = some A) (hb : κ b = some B) :
    CaseArrow κ a b f ↔ CaseArrow (natArrowTyping A B) 0 1 f :=
  caseArrow_congr_at ha rfl hb rfl

/-- **`natArrowTypingImmaterial`, proved** (generated; ledger G3.PM, given S0.* and S3.N; the
review of #496, for the base: "account for the fixed typing assignment/indexing"): the location and
the case-defined arrows are the fixed typing's (`arrowLocation_natArrowTyping`,
`caseArrow_natArrowTyping_iff`, the instances at N of the typing lemmas over a signature), and the
atom of a cut is immaterial by definition (`compositeExecution_cutAtom`). -/
theorem natArrowTypingImmaterial_holds : natArrowTypingImmaterial :=
  ⟨fun _ _ _ _ _ ha hb =>
      ⟨arrowLocation_natArrowTyping ha hb, fun _ => caseArrow_natArrowTyping_iff ha hb⟩,
    compositeExecution_cutAtom⟩

/-- **Composites exist, with principal unifiers** (generated; ledger G3.PM, given S0.*, S1.wire,
L.hMGU and S3.N; IK report §1.4, ll. 266–270): `compositionExecutionsNat_holds` at the typing
`[A, B, C]`. -/
theorem exists_composite_natTyping (hMGU : HMGU) (hf : CaseArrow (natArrowTyping A B) 0 1 f)
    (hg : CaseArrow (natArrowTyping B C) 0 1 g) : ∃ E, CompositeExecution 1 f g E := by
  let κ : Nat → Option (CaseSort natSignature.Base) := fun n => [A, B, C][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  obtain ⟨⟨ρ₀, ρ₁, hρ⟩, hex, -⟩ := compositionExecutionsNat_holds hMGU κ 0 1 2 A B C h0 h1 h2 f g
    ((caseArrow_natArrowTyping_iff h0 h1).mpr hf) ((caseArrow_natArrowTyping_iff h1 h2).mpr hg)
  obtain ⟨E, hE⟩ := hex ρ₀ ρ₁ hρ
  exact ⟨E, ρ₀, ρ₁, hρ, hE⟩

/-- **Lemma A at the fixed typing** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N; IK
report §1.4, ll. 266–270, A4: "the executed wired cut g∘f is an arrow … and it computes ḡ∘f̄"):
every composite of `f : A → B` and `g : B → C` is a case-defined arrow `A → C` with relation
`R_g ∘ R_f` (`compositionLemmaANat_holds` at the typing `[A, B, C]`). No global `HMGU` premise: a
supplied execution still contains its own principal solution. -/
theorem composite_natTyping (hf : CaseArrow (natArrowTyping A B) 0 1 f)
    (hg : CaseArrow (natArrowTyping B C) 0 1 g) (hE : CompositeExecution 1 f g E) :
    CaseArrow (natArrowTyping A C) 0 1 E ∧ ∀ x z,
      natArrowRel A C E x z ↔ ∃ y, natArrowRel A B f x y ∧ natArrowRel B C g y z := by
  let κ : Nat → Option (CaseSort natSignature.Base) := fun n => [A, B, C][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  obtain ⟨hE', hrel⟩ := (compositionLemmaANat_holds κ 0 1 2 A B C h0 h1 h2 f g
    ((caseArrow_natArrowTyping_iff h0 h1).mpr hf)
    ((caseArrow_natArrowTyping_iff h1 h2).mpr hg)).2 E hE
  refine ⟨(caseArrow_natArrowTyping_iff h0 h2).mp hE', ?_⟩
  unfold natArrowRel
  rw [← arrowLocation_natArrowTyping h0 h2, ← arrowLocation_natArrowTyping h0 h1,
    ← arrowLocation_natArrowTyping h1 h2]
  exact hrel

/-- **`≃_c` is a congruence for composition, at the fixed typing** (generated; ledger G3.PM, given
S0.*, S1.wire and S3.N; IK report l. 272): `compositionCongrNat_holds` at the typing
`[A, B, C]`. -/
theorem composite_congr_natTyping {f' g' E' : RawConstellation signature}
    (hf : CaseArrow (natArrowTyping A B) 0 1 f) (hf' : CaseArrow (natArrowTyping A B) 0 1 f')
    (hg : CaseArrow (natArrowTyping B C) 0 1 g) (hg' : CaseArrow (natArrowTyping B C) 0 1 g')
    (hff : EquivC (arrowLocation (natArrowTyping A B) 0 1) f f')
    (hgg : EquivC (arrowLocation (natArrowTyping B C) 0 1) g g')
    (hE : CompositeExecution 1 f g E) (hE' : CompositeExecution 1 f' g' E') :
    EquivC (arrowLocation (natArrowTyping A C) 0 1) E E' := by
  let κ : Nat → Option (CaseSort natSignature.Base) := fun n => [A, B, C][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  rw [← arrowLocation_natArrowTyping h0 h2]
  rw [← arrowLocation_natArrowTyping h0 h1] at hff
  rw [← arrowLocation_natArrowTyping h1 h2] at hgg
  exact compositionCongrNat_holds κ 0 1 2 A B C h0 h1 h2 f f' g g'
    ((caseArrow_natArrowTyping_iff h0 h1).mpr hf) ((caseArrow_natArrowTyping_iff h0 h1).mpr hf')
    ((caseArrow_natArrowTyping_iff h1 h2).mpr hg) ((caseArrow_natArrowTyping_iff h1 h2).mpr hg')
    hff hgg E E' hE hE'

/-- **The identity star is a case-defined arrow `A → A`, at the fixed typing** (generated; ledger
G3.PM, given S0.* and S3.N; IK report l. 271, "the single-star identity"): the base's
`caseArrow_idArrow_at` at N's values and at the atoms `(0, 0)`, moved to the atoms `(0, 1)`. -/
theorem caseArrow_idArrow_natTyping (A : CaseSort natSignature.Base) :
    CaseArrow (natArrowTyping A A) 0 1 CaseTyped.Fixtures.idArrow :=
  (caseArrow_congr_at (κ := natArrowTyping A A) (a := 0) (b := 0) rfl rfl rfl rfl).mp
    (caseArrow_idArrow_at isValue_natValue rfl)

/-- **The identity is a unit, at the fixed typing** (generated; ledger G3.PM, given S0.*, S1.wire
and S3.N; IK report l. 271): `compositionUnitsNat_holds` at the typing `[A, B]`, the cut of the
identity against `f` moved from the atom `1` to the atom `0`. -/
theorem units_natTyping (hf : CaseArrow (natArrowTyping A B) 0 1 f) :
    (∀ E, CompositeExecution 1 CaseTyped.Fixtures.idArrow f E →
        EquivC (arrowLocation (natArrowTyping A B) 0 1) E f) ∧
      ∀ E, CompositeExecution 1 f CaseTyped.Fixtures.idArrow E →
        EquivC (arrowLocation (natArrowTyping A B) 0 1) E f := by
  obtain ⟨hl, hr⟩ := (compositionUnitsNat_holds (natArrowTyping A B) 0 1 A B rfl rfl _
    idArrow_eq_listStar).2 f hf
  exact ⟨fun E hE => hl E ((compositeExecution_cutAtom 1 0 _ f E).mp hE), hr⟩

/-- **Composition is associative, at the fixed typing** (generated; ledger G3.PM, given S0.*,
S1.wire and S3.N; IK report l. 271): `compositionAssocNat_holds` at the typing `[A, B, C, D]`, two
cuts moved from the atom `1` to the atom `2`. -/
theorem assoc_natTyping {E₁ E₂ E₃ E₄ : RawConstellation signature}
    (hf : CaseArrow (natArrowTyping A B) 0 1 f) (hg : CaseArrow (natArrowTyping B C) 0 1 g)
    (hh : CaseArrow (natArrowTyping C D) 0 1 h) (h₁ : CompositeExecution 1 f g E₁)
    (h₂ : CompositeExecution 1 E₁ h E₂) (h₃ : CompositeExecution 1 g h E₃)
    (h₄ : CompositeExecution 1 f E₃ E₄) :
    EquivC (arrowLocation (natArrowTyping A D) 0 1) E₂ E₄ := by
  let κ : Nat → Option (CaseSort natSignature.Base) := fun n => [A, B, C, D][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  have h3 : κ 3 = some D := rfl
  rw [← arrowLocation_natArrowTyping h0 h3]
  exact compositionAssocNat_holds κ 0 1 2 3 A B C D h0 h1 h2 h3 f g h
    ((caseArrow_natArrowTyping_iff h0 h1).mpr hf) ((caseArrow_natArrowTyping_iff h1 h2).mpr hg)
    ((caseArrow_natArrowTyping_iff h2 h3).mpr hh) E₁ E₂ E₃ E₄ h₁
    ((compositeExecution_cutAtom 1 2 E₁ h E₂).mp h₂) ((compositeExecution_cutAtom 1 2 g h E₃).mp h₃)
    h₄

/-- **Result S at the fixed typing** (generated; ledger G3.PM, given S0.* and S3.N; IK report
§1.2, ll. 179–190): two case-defined arrows `A → B` are `≃_c` exactly when their relations are
equal (`separationNat_holds`). -/
theorem equivC_iff_natArrowRel (hf : CaseArrow (natArrowTyping A B) 0 1 f)
    (hg : CaseArrow (natArrowTyping A B) 0 1 g) :
    EquivC (arrowLocation (natArrowTyping A B) 0 1) f g ↔
      ∀ x y, natArrowRel A B f x y ↔ natArrowRel A B g x y :=
  separationNat_holds (natArrowTyping A B) 0 1 A B rfl rfl f g hf.1 hg.1

/-- **The identity's relation is the diagonal of `V_A`, at the fixed typing** (support; ledger
S0.sequent): the base's `arrowRel_idArrow_at` at the typing `natArrowTyping A A`, whose two atoms
have one sort. -/
theorem natArrowRel_idArrow (A : CaseSort natSignature.Base) (x y : Term signature) :
    natArrowRel A A CaseTyped.Fixtures.idArrow x y ↔ x = y ∧ IsValue natSignature A x := by
  unfold natArrowRel
  rw [arrowLocation_congr_at (κ := natArrowTyping A A) (a := 0) (b := 1)
    (κ' := natArrowTyping A A) (a' := 0) (b' := 0) rfl rfl]
  exact arrowRel_idArrow_at rfl

end NatTyping

/-! ## The bundled category, under `HMGU`

The quotient interface at N, as `CaseTyped.ArrowCategory` builds it at the generated types: `≃_c`
on the representatives (`natArrowSetoid`), the hom-type of their classes (`NatHom`), the identity
class and composition on the classes. Composition takes `HMGU` as an explicit argument and composes
by execution: it chooses an execution of the wired cut of two representatives, and it is well
defined because every execution of every pair of `≃_c` representatives lies in one class. The
chosen composite is the only choice made: every actual cut of any representatives computes the same
class (`NatHom.comp_ofRep`). -/

section Bundled

/-- **`≃_c` on the representatives** (support; ledger G3.PM): `EquivC` at the location of
`⊢ A^⊥, B`, an equivalence relation. No choice. -/
def natArrowSetoid (A B : CaseSort natSignature.Base) : Setoid (NatArrowRep A B) where
  r f g := EquivC (arrowLocation (natArrowTyping A B) 0 1) f.1 g.1
  iseqv := ⟨fun _ _ _ => Iff.rfl, EquivC.symm, EquivC.trans⟩

/-- **The hom-type `M_c^N(A, B)`** (support; ledger G3.PM; IK report l. 286, "M_c^N(A, B) =
{exhaustive admissible arrows}/≃_c"): the `≃_c`-classes of the case-defined arrows `A → B`. No
choice. -/
def NatHom (A B : CaseSort natSignature.Base) : Type :=
  Quotient (natArrowSetoid A B)

namespace NatArrowRep

variable {A B C : CaseSort natSignature.Base}

/-- **The identity `[+i(x), −o(x)]` at `A`, as a representative** (support; ledger G3.PM):
`Fixtures.idArrow`, a case-defined arrow `A → A` (`caseArrow_idArrow_natTyping`). -/
def id (A : CaseSort natSignature.Base) : NatArrowRep A A :=
  ⟨CaseTyped.Fixtures.idArrow, caseArrow_idArrow_natTyping A⟩

/-- **A composite by execution, chosen** (support; ledger G3.PM, given L.hMGU): with principal
unifiers the wired cut of `f` and `g` has an execution (`exists_composite_natTyping`); one is
chosen, by `Classical.choose`, and it is a case-defined arrow `A → C` (Lemma A,
`composite_natTyping`). -/
noncomputable def comp (hMGU : HMGU) (f : NatArrowRep A B) (g : NatArrowRep B C) :
    NatArrowRep A C :=
  ⟨Classical.choose (exists_composite_natTyping hMGU f.2 g.2),
    (composite_natTyping f.2 g.2
      (Classical.choose_spec (exists_composite_natTyping hMGU f.2 g.2))).1⟩

/-- **The chosen composite is an execution of the cut** (support; ledger G3.PM). -/
theorem comp_spec (hMGU : HMGU) (f : NatArrowRep A B) (g : NatArrowRep B C) :
    CompositeExecution 1 f.1 g.1 (comp hMGU f g).1 :=
  Classical.choose_spec (exists_composite_natTyping hMGU f.2 g.2)

end NatArrowRep

namespace NatHom

variable {A B C D : CaseSort natSignature.Base}

/-- **The class of a representative** (support; ledger G3.PM). No choice. -/
def ofRep (f : NatArrowRep A B) : NatHom A B :=
  Quotient.mk (natArrowSetoid A B) f

/-- **Two representatives have one class exactly when they are `≃_c`** (support; ledger G3.PM). No
choice. -/
theorem ofRep_eq_ofRep_iff {f g : NatArrowRep A B} :
    ofRep f = ofRep g ↔ EquivC (arrowLocation (natArrowTyping A B) 0 1) f.1 g.1 :=
  ⟨fun h => Quotient.exact (s := natArrowSetoid A B) h,
    fun h => Quotient.sound (s := natArrowSetoid A B) h⟩

/-- **Every class has a representative** (support; ledger G3.PM). No choice. -/
theorem exists_rep (p : NatHom A B) : ∃ f : NatArrowRep A B, ofRep f = p :=
  Quotient.inductionOn p fun f => ⟨f, rfl⟩

/-- **The identity class at `A`**, that of `[+i(x), −o(x)]` (support; ledger G3.PM). -/
def id (A : CaseSort natSignature.Base) : NatHom A A :=
  ofRep (NatArrowRep.id A)

/-- **Composition on the classes, by execution, with principal unifiers** (support; ledger G3.PM,
given S0.*, S1.wire, L.hMGU and S3.N): the class of the chosen execution of the wired cut of two
representatives (`NatArrowRep.comp`), the same for all representatives
(`composite_congr_natTyping`). `f` comes first, as in `CompositeExecution`: this is `g ∘ f`. -/
noncomputable def comp (hMGU : HMGU) : NatHom A B → NatHom B C → NatHom A C :=
  Quotient.lift₂ (fun f g => ofRep (NatArrowRep.comp hMGU f g)) fun f g f' g' hf hg =>
    Quotient.sound (composite_congr_natTyping f.2 f'.2 g.2 g'.2 hf hg
      (NatArrowRep.comp_spec hMGU f g) (NatArrowRep.comp_spec hMGU f' g'))

/-- **Every actual cut computes the composite class** (generated; ledger G3.PM, given S0.*,
S1.wire, L.hMGU and S3.N): for representatives `f` and `g`, every execution `E` of their wired cut
lies in the class `comp hMGU [f] [g]`, whichever execution `comp` chose
(`composite_congr_natTyping`). So composition on the classes is composition by execution, and the
choice of a representative composite is invisible. -/
theorem comp_ofRep (hMGU : HMGU) (f : NatArrowRep A B) (g : NatArrowRep B C)
    {E : RawConstellation signature} (hE : CompositeExecution 1 f.1 g.1 E) :
    comp hMGU (ofRep f) (ofRep g) = ofRep ⟨E, (composite_natTyping f.2 g.2 hE).1⟩ :=
  Quotient.sound (composite_congr_natTyping f.2 f.2 g.2 g.2 (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (NatArrowRep.comp_spec hMGU f g) hE)

/-- **The identity is a left unit, as an equation of classes** (generated; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N): `units_natTyping`. -/
theorem id_comp (hMGU : HMGU) (f : NatHom A B) : comp hMGU (id A) f = f :=
  Quotient.inductionOn f fun f => Quotient.sound
    ((units_natTyping f.2).1 _ (NatArrowRep.comp_spec hMGU (NatArrowRep.id A) f))

/-- **The identity is a right unit, as an equation of classes** (generated; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N): `units_natTyping`. -/
theorem comp_id (hMGU : HMGU) (f : NatHom A B) : comp hMGU f (id B) = f :=
  Quotient.inductionOn f fun f => Quotient.sound
    ((units_natTyping f.2).2 _ (NatArrowRep.comp_spec hMGU f (NatArrowRep.id B)))

/-- **Composition is associative, as an equation of classes** (generated; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N): `assoc_natTyping`, on the four chosen composites. -/
theorem comp_assoc (hMGU : HMGU) (f : NatHom A B) (g : NatHom B C) (h : NatHom C D) :
    comp hMGU (comp hMGU f g) h = comp hMGU f (comp hMGU g h) :=
  Quotient.inductionOn₃ f g h fun f g h => Quotient.sound
    (assoc_natTyping f.2 g.2 h.2 (NatArrowRep.comp_spec hMGU f g)
      (NatArrowRep.comp_spec hMGU (NatArrowRep.comp hMGU f g) h)
      (NatArrowRep.comp_spec hMGU g h)
      (NatArrowRep.comp_spec hMGU f (NatArrowRep.comp hMGU g h)))

end NatHom

/-- **The bundled category of case-defined arrows of `M_c^N`, as category data** (support; ledger
G3.PM, given S0.*, S1.wire, L.hMGU and S3.N; IK report l. 76, "K1: theorem. M_c^N is a category"):
the quotient interface (`NatHom`, `NatHom.id`, `NatHom.comp`, with its unit and associativity
equations) read as `LocalisedStellar.CategoryData`, whose `comp g f` is `g ∘ f`, so
`NatHom.comp hMGU f g`. Its objects are the types of `M_c^N`, its arrows the `≃_c`-classes of
case-defined arrows at the fixed typing. `HMGU` is its parameter, the existence of composites. The
analogue at N of `CaseTyped.ArrowCategory`'s `caseArrowCategory`; no functor between the two is
defined here. `CaseTyped.Naturals.GeneratedEmbedding`'s `arrowQuotientGeneratedTransfer` is a
fully faithful transfer from that category to this one. -/
noncomputable def natCaseArrowCategory (hMGU : HMGU) : LocalisedStellar.CategoryData where
  Obj := CaseSort natSignature.Base
  Hom := NatHom
  comp g f := NatHom.comp hMGU f g
  id := NatHom.id
  id_comp f := NatHom.comp_id hMGU f
  comp_id f := NatHom.id_comp hMGU f
  assoc h g f := (NatHom.comp_assoc hMGU f g h).symm

/-- **The bundled category is a category of the case-defined arrows of `M_c^N`, in the
specification's sense** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N): with the
types as its objects and `NatHom.ofRep` as its classes. Each class has a representative
(`NatHom.exists_rep`); two representatives have one class exactly when they are `≃_c`
(`NatHom.ofRep_eq_ofRep_iff`); the identity is the class of the identity star; and the composite of
two classes is the class of every execution of the wired cut of their representatives
(`NatHom.comp_ofRep`). -/
theorem isNatArrowCategory_natCaseArrowCategory (hMGU : HMGU) :
    IsNatArrowCategory (natCaseArrowCategory hMGU) (fun A => A) fun _ _ f => NatHom.ofRep f :=
  ⟨⟨fun _ _ h => h, fun A => ⟨A, rfl⟩⟩, fun _ _ p => NatHom.exists_rep p,
    fun _ _ _ _ => NatHom.ofRep_eq_ofRep_iff,
    fun _ _ hι => congrArg NatHom.ofRep (Subtype.ext hι.symm),
    fun _ _ _ f g _ hE => NatHom.comp_ofRep hMGU f g hE⟩

end Bundled

/-! ## The targets -/

/-- **`natArrowCategory`, proved** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N;
IK report l. 76 and §1.5, l. 286, K1; the review of #525, 6164060826, item 7): the identity star is
a case-defined arrow (`caseArrow_idArrow_natTyping`); every execution of two representatives is one
(`composite_natTyping`); with principal unifiers executions exist (`exists_composite_natTyping`),
and the bundled category `natCaseArrowCategory` is a category of the case-defined arrows of `M_c^N`
(`isNatArrowCategory_natCaseArrowCategory`). `HMGU` enters the last two clauses only. -/
theorem natArrowCategory_holds : natArrowCategory :=
  ⟨caseArrow_idArrow_natTyping, fun _ _ _ f g _ hE => (composite_natTyping f.2 g.2 hE).1,
    fun hMGU _ _ _ f g => exists_composite_natTyping hMGU f.2 g.2,
    fun hMGU => ⟨natCaseArrowCategory hMGU, fun A => A, fun _ _ f => NatHom.ofRep f,
      isNatArrowCategory_natCaseArrowCategory hMGU⟩⟩

/-- **`natArrowCategoryComparison`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and
S3.N; IK report l. 78 and §1.5, ll. 299–304, Theorem K2; VIK report l. 18; the review of #525,
6164060826, item 7), for every category of the case-defined arrows of `M_c^N`:
- *objects*: the object map is injective, and two types with the same values are equal
  (`sort_eq_of_values_eq`);
- *homs, into PM*: K2's `image ⊆ PM` (`isPMFunction_of_caseArrow`);
- *homs, well defined and faithful*: the classes are the `≃_c`-classes, and `≃_c` is equality of
  the relations (Result S, `equivC_iff_natArrowRel`);
- *homs, onto PM*: K2's `PM ⊆ image` (`exists_caseArrow_of_isPMFunction`);
- *identities*: a representative of the identity's class is `≃_c` to the identity star, whose
  relation is the diagonal (`natArrowRel_idArrow`);
- *composition*: given an execution `E` of the two representatives, the composite class is `E`'s,
  so a representative of it is `≃_c` to `E`, whose relation is the relational composite (Lemma A,
  `composite_natTyping`).
No global `HMGU` premise: the last clause takes the execution as its hypothesis. -/
theorem natArrowCategoryComparison_holds : natArrowCategoryComparison := by
  rintro 𝒞 o cls ⟨⟨hinj, -⟩, -, hcls, hid, hcomp⟩
  have hrel : ∀ A B (f g : NatArrowRep A B),
      cls A B f = cls A B g ↔ ∀ x y, natArrowRel A B f.1 x y ↔ natArrowRel A B g.1 x y :=
    fun A B f g => (hcls A B f g).trans (equivC_iff_natArrowRel f.2 g.2)
  refine ⟨fun A B => ⟨fun h v => by rw [hinj h], fun h => by rw [sort_eq_of_values_eq A B h]⟩,
    fun A B f => isPMFunction_of_caseArrow rfl rfl f.2, hrel, fun A B R hR => ?_,
    fun A ι hι x y => ?_, fun A B C f g h hh ⟨E, hE⟩ x z => ?_⟩
  · obtain ⟨f, hf, hfR⟩ := exists_caseArrow_of_isPMFunction (κ := natArrowTyping A B) (a := 0)
      (b := 1) rfl rfl hR
    exact ⟨⟨f, hf⟩, hfR⟩
  · rw [(hrel A A ι (NatArrowRep.id A)).mp (hι.trans (hid A (NatArrowRep.id A) rfl)) x y]
    exact natArrowRel_idArrow A x y
  · obtain ⟨hEc, hErel⟩ := composite_natTyping f.2 g.2 hE
    rw [(hrel A C h ⟨E, hEc⟩).mp (hh.trans (hcomp A B C f g ⟨E, hEc⟩ hE)) x z]
    exact hErel x z

/-! ## The comparison on the bundled hom-types

`[f] ↦ R_f`, as a map on the classes of the bundled category, into the relations: its values are
the functions of PM, it is injective, it sends the identity to the diagonal and a composite to the
relational composite. Relational composition enters as a theorem about the map
(`NatHom.rel_comp`, through Lemma A), never as the definition of composition. -/

namespace NatHom

variable {A B C : CaseSort natSignature.Base}

/-- **The comparison on the hom-types: a class goes to its relation** (support; ledger G3.PM; IK
report l. 299, `[f] ↦ f̄`): the relation of any representative, the same for `≃_c` representatives
by Result S (`equivC_iff_natArrowRel`). -/
def rel : NatHom A B → Term signature → Term signature → Prop :=
  Quotient.lift (fun f : NatArrowRep A B => natArrowRel A B f.1) fun f g hfg =>
    funext fun x => funext fun y => propext ((equivC_iff_natArrowRel f.2 g.2).mp hfg x y)

/-- **The relation of a representative's class is the representative's** (support; ledger
G3.PM). -/
theorem rel_ofRep (f : NatArrowRep A B) : rel (ofRep f) = natArrowRel A B f.1 :=
  rfl

/-- **The relation of a class is a function of PM** (generated; ledger G3.PM, given S0.* and S3.N;
IK report l. 304, "Image ⊆ PM is Lemma L"): K2's `image ⊆ PM` on the classes. -/
theorem isPMFunction_rel (p : NatHom A B) : IsPMFunction A B (rel p) :=
  Quotient.inductionOn p fun f => isPMFunction_of_caseArrow rfl rfl f.2

/-- **The comparison is faithful: injective on the hom-types** (generated; ledger G3.PM, given
S0.* and S3.N; IK report l. 301, "faithful, by S"): two classes with one relation are one, by
Result S. -/
theorem rel_injective : Function.Injective (rel : NatHom A B → _) := by
  intro p q
  refine Quotient.inductionOn₂ p q fun f g h => Quotient.sound ?_
  refine (equivC_iff_natArrowRel f.2 g.2).mpr fun x y => ?_
  have h' : natArrowRel A B f.1 = natArrowRel A B g.1 := h
  rw [h']

/-- **The comparison is onto PM** (generated; ledger G3.PM, given S0.* and S3.N; IK report l. 304,
"PM ⊆ image"): every function of `PM(A, B)` is the relation of a class, that of the split of a
presentation (`exists_caseArrow_of_isPMFunction`). -/
theorem exists_rel_of_isPMFunction {R : Term signature → Term signature → Prop}
    (hR : IsPMFunction A B R) : ∃ p : NatHom A B, ∀ x y, rel p x y ↔ R x y := by
  obtain ⟨f, hf, hfR⟩ := exists_caseArrow_of_isPMFunction (κ := natArrowTyping A B) (a := 0)
    (b := 1) rfl rfl hR
  exact ⟨ofRep ⟨f, hf⟩, hfR⟩

/-- **The comparison keeps identities** (generated; ledger G3.PM, given S0.* and S3.N): the
identity class's relation is the diagonal of `V_A` (`natArrowRel_idArrow`). -/
theorem rel_id (A : CaseSort natSignature.Base) (x y : Term signature) :
    rel (id A) x y ↔ x = y ∧ IsValue natSignature A x :=
  natArrowRel_idArrow A x y

/-- **The comparison keeps composition** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N; IK report l. 300, "a functor, by A4"): the relation of `comp hMGU p q` is the relational
composite of the relations of `p` and `q`, by Lemma A on the chosen execution
(`composite_natTyping`). Composition itself stays execution; this is a theorem about its
classes. -/
theorem rel_comp (hMGU : HMGU) (p : NatHom A B) (q : NatHom B C) (x z : Term signature) :
    rel (comp hMGU p q) x z ↔ ∃ y, rel p x y ∧ rel q y z :=
  Quotient.inductionOn₂ p q fun f g =>
    (composite_natTyping f.2 g.2 (NatArrowRep.comp_spec hMGU f g)).2 x z

end NatHom

end TranscendentalSyntax.MLL.CaseTyped.Naturals
