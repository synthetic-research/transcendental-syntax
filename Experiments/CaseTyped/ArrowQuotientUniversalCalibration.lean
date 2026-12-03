import Experiments.CaseTyped.ArrowQuotientUniversalInstances

/-!
# R_c⁺: fixtures for the universal properties at the quotient owner

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module calibrates `CaseTyped.ArrowQuotientUniversal`'s
statements on concrete objects, at a signature with base sorts and at the generated types. Nothing
imports it.

**What it proves.**
- *At B4's signature*, which has base sorts, one of them infinite (`N`, with `0` and `s`), and none
  of them a lift of a generated type:
  - `fixtureTerminalAtBaseN`: every class `N → 1` is the class of the arrow `N → 1`, at B4's sort
    oracle and values. A test object outside the image of the embedding of the generated types,
    with infinitely many closed values.
  - `fixtureCopairAtBase`: the written-out copairing of the constant arrows `E → B` at `â` and
    `U → B` at `b̂` (`calCopair`) is a case-defined arrow `E + U → B`, relating `inl x̂` to `â`
    alone and `inr û` to `b̂` alone. Copairing of base sorts, with distinct constants on the two
    branches.
- *At the generated types, through the owner's composition and with `HMGU`*:
  - `fixtureCopairInjections`: `[ι₁, ι₂] = 1_{1 + 1}` in #498's category, `CaseHom`'s copairing of
    its injections being the identity class: η's uniqueness at the identity
    (`eq_copair`, with the unit law).
  - `fixturePairProjections`: `⟨π₁, π₂⟩ = 1_{1 × 1}`, `CaseHom.pair hMGU` of the projections being
    the identity class (`eq_pair`, with the unit law).

**Source contract.** `CaseTyped.ArrowQuotientUniversal`'s targets (`terminalUnique`, `copairings`,
`copairLaws`, `pairLaws`); the review of #551 (6175459804), item 6, "against arbitrary S-sorted
objects, not just lifted finite ones". B4's signature and values are `CaseTyped.Sorts`' and
`CaseTyped.Grounding`'s (`b4Signature`, `b4BaseValue`, `SortOracle.b4`).

**What is not claimed.** That these fixtures exhaust the statements; a fixture of products at B4,
which has no code of its sorts here (`SortCode`), on which the pairing's closure rests; anything
beyond the statements calibrated.

**Choices made here.** *B4's closed values* are `caseValue b4BaseValue`, one per sort. *The
constants* `â` and `x̂`, `û` are B4's base values; `b̂` (`calHatB`) is written out.

**Choice.** `Classical.choice` enters through IC6, D1-b and, at the generated types, the owner's
composition and pairing. Every fixture uses it; `calB4Values`, `calHatB` and `calCopair` do not.

**Ledger** (plan §4). Scope: base. Calibration: `calB4Values`, `calHatB` and `calCopair`
(G1.comp, data);
`fixtureTerminalAtBaseN` and `fixtureCopairAtBase` (G1.comp, given S0.* and S1.syntax);
`fixtureCopairInjections` and `fixturePairProjections` (G1.comp, given S0.*, S1.syntax, S1.wire
and L.hMGU).

**Imports.** `CaseTyped.ArrowQuotientUniversalInstances`, for `generated_holds`, and through it the
owner's universal properties (`eq_toUnit`, `copairOf_caseArrow`, `eq_copair`, `eq_pair`,
`injections_at`, `projections_at`, `copairings_at`, `copairCongr_at`, `pairingClosure_at`,
`pairings_at`, `pairingClasses_of_pairings`), the owner's laws (`ArrowQuotientHom.comp_id`,
`ArrowQuotientHom.id_comp`, and the statements' proofs at the fixed typing), the constant arrows
(`CoproductContexts.caseArrow_constArrow_at`, `CoproductContexts.arrowRel_constArrow_at`) and B4's
signature and sort oracle. No module of an extension.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ArrowQuotientUniversal

/-! ## At a signature with base sorts: B4's -/

/-- **A closed value of each sort of B4's signature** (calibration; ledger G1.comp):
`caseValue b4BaseValue`, from a value of each base sort (`isValue_caseValue`). No choice. -/
theorem calB4Values : ∀ τ, IsValue b4Signature τ (caseValue b4BaseValue τ) :=
  isValue_caseValue (S := b4Signature) isValue_b4BaseValue

/-- **`b̂`, the second closed value of B4's base sort `B`** (calibration; ledger G1.comp): the
constructor `b` with no argument. No choice. -/
def calHatB : Term signature :=
  baseTerm b4Signature B4Ctor.b fun i => i.elim0

/-- **The copairing of the constant arrows `E → B` at `â` and `U → B` at `b̂`** (calibration; ledger
G1.comp): written out (`copairing`), the stars of the two constant arrows with their guards under
`inl` and under `inr`. No choice. -/
def calCopair : RawConstellation signature :=
  copairing (rootSite 0) (CoproductContexts.constArrow (b4BaseValue .B))
    (CoproductContexts.constArrow calHatB)

/-- **The terminal object against a base sort with infinitely many values** (calibration; ledger
G1.comp, given S0.* and S1.syntax): at B4's signature, its sort oracle and the values
`caseValue b4BaseValue`, every class `N → 1` is the class of the arrow `N → 1` (`eq_toUnit`). `N`
is a base sort, no lift of a generated type. -/
theorem fixtureTerminalAtBaseN (t : ArrowQuotientHom (S := b4Signature) (.base B4Sort.N) .one) :
    t = toUnit (caseArrow_toUnitArrow calB4Values) (.base B4Sort.N) :=
  eq_toUnit SortOracle.b4 calB4Values _ t

/-- **A copairing of base sorts, with distinct constants on its two branches** (calibration;
ledger G1.comp, given S0.* and S1.syntax): at B4's signature, `calCopair` is a case-defined arrow
`E + U → B` (`copairOf_caseArrow`), relating `inl x̂` to `â` and nothing else, and `inr û` to `b̂`
and nothing else (`copairOf_caseArrow`'s relation, `CoproductContexts.arrowRel_constArrow_at`). -/
theorem fixtureCopairAtBase :
    CaseArrow (arrowQuotientTyping (S := b4Signature) (.sum (.base B4Sort.E) (.base B4Sort.U))
        (.base B4Sort.B)) 0 1 calCopair ∧
      (∀ y, arrowQuotientRel (S := b4Signature) (.sum (.base B4Sort.E) (.base B4Sort.U))
        (.base B4Sort.B) calCopair (inlTerm (b4BaseValue .E)) y ↔ y = b4BaseValue .B) ∧
      ∀ y, arrowQuotientRel (S := b4Signature) (.sum (.base B4Sort.E) (.base B4Sort.U))
        (.base B4Sort.B) calCopair (inrTerm (b4BaseValue .U)) y ↔ y = calHatB := by
  have hd := calB4Values
  have hb : IsValue b4Signature (.base B4Sort.B) calHatB :=
    InTWith.base (S := b4Signature) (c := B4Ctor.b) fun i => i.elim0
  have hf : CaseArrow (arrowQuotientTyping (S := b4Signature) (.base B4Sort.E) (.base B4Sort.B))
      0 1 (CoproductContexts.constArrow (b4BaseValue .B)) :=
    CoproductContexts.caseArrow_constArrow_at hd rfl rfl (isValue_b4BaseValue .B)
  have hg : CaseArrow (arrowQuotientTyping (S := b4Signature) (.base B4Sort.U) (.base B4Sort.B))
      0 1 (CoproductContexts.constArrow calHatB) :=
    CoproductContexts.caseArrow_constArrow_at hd rfl rfl hb
  obtain ⟨hc, hrel⟩ := copairOf_caseArrow hd hf hg (copairOf_copairing (rootSite 0) _ _)
  refine ⟨hc, fun y => (hrel _ y).trans ⟨?_, ?_⟩, fun y => (hrel _ y).trans ⟨?_, ?_⟩⟩
  · rintro (⟨u, -, h⟩ | ⟨u, hu, -⟩)
    · exact ((CoproductContexts.arrowRel_constArrow_at ⟨_, hd _⟩ rfl rfl
        (isValue_b4BaseValue .B) u y).mp h).2
    · exact absurd hu inlTerm_ne_inrTerm
  · rintro rfl
    exact .inl ⟨_, rfl, (CoproductContexts.arrowRel_constArrow_at ⟨_, hd _⟩ rfl rfl
      (isValue_b4BaseValue .B) _ _).mpr ⟨isValue_b4BaseValue .E, rfl⟩⟩
  · rintro (⟨u, hu, -⟩ | ⟨u, -, h⟩)
    · exact absurd hu.symm inlTerm_ne_inrTerm
    · exact ((CoproductContexts.arrowRel_constArrow_at ⟨_, hd _⟩ rfl rfl hb u y).mp h).2
  · rintro rfl
    exact .inr ⟨_, rfl, (CoproductContexts.arrowRel_constArrow_at ⟨_, hd _⟩ rfl rfl hb _ _).mpr
      ⟨isValue_b4BaseValue .U, rfl⟩⟩

/-! ## At the generated types, through the owner's composition -/

/-- **`[ι₁, ι₂] = 1_{1 + 1}`** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU): in #498's category, `CaseHom`'s copairing of its two injections into `2 = 1 + 1` is the
identity class: the identity is a class `h` with `h ∘ ι₁ = ι₁` and `h ∘ ι₂ = ι₂` (the unit law,
`ArrowQuotientHom.comp_id`), so it is their copairing (`eq_copair`), which is `CaseHom.copair`
(`generated_holds`). η's uniqueness, at the identity, through actual composition. -/
theorem fixtureCopairInjections (hMGU : HMGU) :
    CaseHom.copair (CaseHom.inl .one .one) (CaseHom.inr .one .one) =
      CaseHom.id (.sum .one .one : CaseSort genSignature.Base) := by
  have hd := isValue_genValue
  have hj := injections_at hd
  have hk := copairings_at hd
  have hkc := copairCongr_at SortOracle.gen hd
  have hι := arrowQuotientIdentity_at hd
  have hex := arrowQuotientExecutions_at (S := genSignature) hMGU
  have hA := arrowQuotientLemmaA_at SortOracle.gen SortCode.gen hd
  have hc := arrowQuotientCongr_at SortOracle.gen SortCode.gen hd
  have hu := arrowQuotientUnits_at SortOracle.gen SortCode.gen hd
  have e := eq_copair hj hk hkc hex hA hc SortOracle.gen hd
    (h := ArrowQuotientHom.id hι (.sum .one .one))
    (ArrowQuotientHom.comp_id hι hex hA hc hu (inl hj .one .one))
    (ArrowQuotientHom.comp_id hι hex hA hc hu (inr hj .one .one))
  exact ((generated_holds.2.2.1 hk hkc _ _ _ _ _).symm.trans e.symm)

/-- **`⟨π₁, π₂⟩ = 1_{1 × 1}`** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU): in #498's category, `CaseHom.pair hMGU` of the two projections of `1 × 1` is the identity
class: the identity is a class `h` with `π₁ ∘ h = π₁` and `π₂ ∘ h = π₂` (the unit law,
`ArrowQuotientHom.id_comp`), so it is their pairing (`eq_pair`), the owner's pairing being
`CaseHom.pair hMGU` (`generated_holds`). -/
theorem fixturePairProjections (hMGU : HMGU) :
    CaseHom.pair hMGU (CaseHom.fst .one .one) (CaseHom.snd .one .one) =
      CaseHom.id (.prod .one .one : CaseSort genSignature.Base) := by
  have hd := isValue_genValue
  have hπ := projections_at hd
  have hpc := pairingClasses_of_pairings (pairings_at hMGU SortOracle.gen SortCode.gen hd)
  have hpk := pairingClosure_at SortOracle.gen SortCode.gen hd
  have hι := arrowQuotientIdentity_at hd
  have hex := arrowQuotientExecutions_at (S := genSignature) hMGU
  have hA := arrowQuotientLemmaA_at SortOracle.gen SortCode.gen hd
  have hc := arrowQuotientCongr_at SortOracle.gen SortCode.gen hd
  have hu := arrowQuotientUnits_at SortOracle.gen SortCode.gen hd
  have e := eq_pair hπ hpc hpk hex hA hc SortOracle.gen SortCode.gen hd
    (h := ArrowQuotientHom.id hι (.prod .one .one))
    (ArrowQuotientHom.id_comp hι hex hA hc hu (fst hπ .one .one))
    (ArrowQuotientHom.id_comp hι hex hA hc hu (snd hπ .one .one))
  exact ((generated_holds.2.2.2.2 hMGU hpc hpk _ _ _ _ _).symm.trans e.symm)

end ArrowQuotientUniversal

end TranscendentalSyntax.MLL.CaseTyped
