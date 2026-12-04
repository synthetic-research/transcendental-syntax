import Experiments.CaseTyped.FibreComprehensionProofs

/-!
# R_c⁺: fixtures for the empty-fibre obstruction and TS's family

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module calibrates `CaseTyped.FibreComprehension`'s
statements on concrete objects: TS's family in `M_c^gen` itself, its fibre sizes, and, for the
review of #559's "Adding an empty sort alone is not sufficient proof" (6178183346, item 4), what
the owner's premises say at a signature with an uninhabited sort. Nothing imports it.

**What it proves.**
- `fixtureFibreSizes`: at every signature with a closed value of each sort, the fibre of `p` over
  `a` is exactly `{inl(inl ⋆), inl(inr ⋆)}`, two distinct values, and over `b` exactly `{inr ⋆}`:
  TS's invariant, the fibre sizes `(2, 1)`.
- `fixturePullbacksGen`: in `M_c^gen` itself, #498's `caseArrowCategory hMGU` (the owner's category
  at the generated types), `p` has a pullback along the identity of `B`, the two points and itself,
  relative to every generated type: `pullbacksHMGU` at `genSignature`.
- `fixtureD1TestGen`: in `M_c^gen`, `ι₁ : 1 → 2` is not carrable, and has no pullback along `ι₂`:
  `d1Test` at `genSignature`. TS's `M_c^gen ≃ FinSet_{≠∅}` has no empty object, and here the
  missing pullback is that empty set.
- *At an uninhabited sort, the owner's premises fail* (the review's "revisit closed-value
  premises"), at `emptyBaseSignature`, whose base sort has no constructor:
  - `fixtureEmptyNoClosedValues`: no choice of a closed value of each sort exists, so none of the
    statements of `CaseTyped.FibreComprehension`, which all take one, applies there;
  - `fixtureEmptyNoIdentity`: the identity star `[+i(x), −o(x)]` is no case-defined arrow at the
    empty sort, since its guard `x` would need an inhabited sort (Z2); so the owner's statement
    `arrowQuotientIdentityAt` fails there, and with it the owner's category, whose identities read
    it.

**Source contract.** `CaseTyped.FibreComprehension`'s targets (`displayFibres`, `pullbacksHMGU`,
`d1Test`) and the review of #559 (6178183346), item 4. TS's record (7229504670), §1, "The invariant
is the fibre sizes, (2, 1)", and §3, "M_c^gen ≃ FinSet_{≠∅} … there is no empty object". The
generated types' oracle, code and values (`SortOracle.gen`, `SortCode.gen`, `isValue_genValue`)
and `caseArrowCategory` (`CaseTyped.ArrowCategory`); `emptyBaseSignature` (`CaseTyped.Sorts`).
#500's `CaseTyped.EmptyTypeCalibration` states the H-track's empty-type results
(`Fixtures.noCaseArrowEmptySource`, `Fixtures.emptyBlankArrowMembersDistinct`,
`Fixtures.arrowSequentEmptyInputEqUniverse`, `Fixtures.emptySourceIdentityCutOutput`); this module
does not import it, as no module imports a calibration module, and its identity fixture is the
owner's statement read at the identity, proved from the base's typing lemmas.

**What is not claimed.** That these fixtures exhaust the statements; anything at a signature with an
empty sort beyond the failure of the owner's two premises; an empty object, an initial object or an
empty fibre in any category here.

**Choices made here.** *The uninhabited sort* is `emptyBaseSignature`'s base sort, which has no
constructor, so no value. *`M_c^gen`* is `caseArrowCategory hMGU`, which is the owner's
`arrowQuotientCategory` at the generated types by definition.

**Choice.** `fixtureEmptyNoClosedValues` and `fixtureEmptyNoIdentity` are choice-free (by the axiom
probe); the other three use `Classical.choice`, through IC6, D1-b and the owner's composition.

**Ledger** (plan §4). Scope: base. Calibration: `fixtureFibreSizes` (G1.comp, given S0.* and
S1.syntax); `fixturePullbacksGen` and `fixtureD1TestGen` (G1.comp, given S0.*, S1.syntax, S1.wire
and L.hMGU); `fixtureEmptyNoClosedValues` and `fixtureEmptyNoIdentity` (G1.comp, given S0.*).

**Imports.** `CaseTyped.FibreComprehensionProofs`, for the targets' proofs, and through it the
owner's statements' proofs (`arrowQuotientSeparation_at`, `arrowQuotientIdentity_at`,
`arrowQuotientExecutions_at`, `arrowQuotientLemmaA_at`, `arrowQuotientCongr_at`,
`arrowQuotientClassLaws_at`), #555's `injections_at`, the generated types' category
(`caseArrowCategory`), the identity's star (`idArrow_eq_listStar`, `twoRayStar_rayRef_zero`) and
the typing lemmas (`inT_input_of_typed_arrow`, `sortInhabited_of_inTWith`, `isValue_base_inv`). No
module of an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace FibreComprehension

/-- **The fibre sizes `(2, 1)`** (calibration; ledger G1.comp, given S0.* and S1.syntax; TS record
7229504670, §1, "The invariant is the fibre sizes, (2, 1)"): at every signature with a closed value
of each sort where Result S holds, `p` relates to `a` exactly `inl(inl ⋆)` and `inl(inr ⋆)`, which
are distinct, and to `b` exactly `inr ⋆` (`rel_display_a`, `rel_display_b`; the closed values of
`1 + 1` are `inl ⋆` and `inr ⋆`). -/
theorem fixtureFibreSizes {S : SortSignature} {d : CaseSort S.Base → Term signature}
    (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S) (hp : DisplayAt S) :
    (∀ e, ArrowQuotientHom.rel hs (display hp) e (inlTerm unitTerm) ↔
        e = inlTerm (inlTerm unitTerm) ∨ e = inlTerm (inrTerm unitTerm)) ∧
      inlTerm (inlTerm unitTerm) ≠ (inlTerm (inrTerm unitTerm) : Term signature) ∧
      ∀ e, ArrowQuotientHom.rel hs (display hp) e (inrTerm unitTerm) ↔ e = inrTerm unitTerm := by
  refine ⟨fun e => ?_, fun h => inlTerm_ne_inrTerm (inlTerm_inj h), rel_display_b hd hs hp⟩
  rw [rel_display_a hd hs hp]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases isValue_sum_inv hu with ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩
    · rw [eq_unitTerm_of_isValue_one hv]
      exact .inl rfl
    · rw [eq_unitTerm_of_isValue_one hv]
      exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, .inl .unit, rfl⟩
    · exact ⟨_, .inr .unit, rfl⟩

/-- **TS's family has its four pullbacks in `M_c^gen`** (calibration; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU; TS record 7229504670, §1, Theorem 3, "Along id_B, P is E itself";
"TS covers all the listed cases, the kernel pair of p"): in #498's `caseArrowCategory hMGU`, the
owner's category at the generated types, `p` has a pullback along the identity of `B`, along the
points `a` and `b` and along itself, relative to every generated type: `pullbacksHMGU_holds` at
the generated types' oracle, code and values. -/
theorem fixturePullbacksGen (hMGU : HMGU) (hp : DisplayAt genSignature)
    (ha : ConstAt genSignature .one (twoSort genSignature) (inlTerm unitTerm))
    (hb : ConstAt genSignature .one (twoSort genSignature) (inrTerm unitTerm)) :
    (caseArrowCategory hMGU).HasPullback (fun _ => True) (display hp)
        ((caseArrowCategory hMGU).id (twoSort genSignature)) ∧
      (caseArrowCategory hMGU).HasPullback (fun _ => True) (display hp) (const ha) ∧
      (caseArrowCategory hMGU).HasPullback (fun _ => True) (display hp) (const hb) ∧
      (caseArrowCategory hMGU).HasPullback (fun _ => True) (display hp) (display hp) := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩⟩ := pullbacksHMGU_holds genSignature
    SortOracle.gen SortCode.gen genValue isValue_genValue hMGU hp ha hb
  exact ⟨⟨_, trivial, c₁, h₁⟩, ⟨_, trivial, c₂, h₂⟩, ⟨_, trivial, c₃, h₃⟩, ⟨_, trivial, c₄, h₄⟩⟩

/-- **The D1 test in `M_c^gen`** (calibration; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU; TS record 7229504670, §3, "there is no empty object"): in `caseArrowCategory hMGU`,
`ι₁ : 1 → 2` is not carrable, and has no pullback along `ι₂`: `d1Test_holds` at the generated
types, at the owner's proofs. -/
theorem fixtureD1TestGen (hMGU : HMGU) :
    ¬ (caseArrowCategory hMGU).Carrable (fun _ => True)
        (ArrowQuotientUniversal.inl (ArrowQuotientUniversal.injections_at isValue_genValue)
          .one .one) ∧
      ¬ (caseArrowCategory hMGU).HasPullback (fun _ => True)
        (ArrowQuotientUniversal.inl (ArrowQuotientUniversal.injections_at isValue_genValue)
          .one .one)
        (ArrowQuotientUniversal.inr (ArrowQuotientUniversal.injections_at isValue_genValue)
          .one .one) := by
  obtain ⟨-, -, -, h₁, -, h₂, -⟩ := d1Test_holds genSignature genValue isValue_genValue
    (arrowQuotientSeparation_at SortOracle.gen)
    (ArrowQuotientUniversal.injections_at isValue_genValue)
    (arrowQuotientIdentity_at isValue_genValue) (arrowQuotientExecutions_at hMGU)
    (arrowQuotientLemmaA_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientCongr_at SortOracle.gen SortCode.gen isValue_genValue)
    (arrowQuotientClassLaws_at _ _ _ _
      (arrowQuotientUnits_at SortOracle.gen SortCode.gen isValue_genValue)
      (arrowQuotientAssoc_at SortOracle.gen SortCode.gen isValue_genValue))
  exact ⟨h₁, h₂⟩

/-- **At an uninhabited sort, no closed value of each sort exists** (calibration; ledger G1.comp,
given S0.*; the review of #559, 6178183346, item 4, "revisit closed-value premises"): at
`emptyBaseSignature` the base sort has no constructor, so no value (`isValue_base_inv`); the
owner's hypothesis `∀ s, IsValue S s (d s)`, which every statement of
`CaseTyped.FibreComprehension` takes, has no witness. -/
theorem fixtureEmptyNoClosedValues :
    ¬ ∃ d : CaseSort emptyBaseSignature.Base → Term signature,
      ∀ s, IsValue emptyBaseSignature s (d s) :=
  fun ⟨_, hd⟩ => (isValue_base_inv (hd (.base ()))).elim fun c _ => nomatch (c : Empty)

/-- **At an uninhabited sort, the identity star is no case-defined arrow** (calibration; ledger
G1.comp, given S0.*; the review of #559, 6178183346, item 4): at `emptyBaseSignature`, the guard `x`
of `[+i(x), −o(x)]` at the empty base sort would be a term of an uninhabited sort, which Z2 excludes
(`inT_input_of_typed_arrow`, `sortInhabited_of_inTWith`); so the owner's statement
`arrowQuotientIdentityAt` fails there, and the owner's category, whose identities read it, is not
defined. #500's `Fixtures.noCaseArrowEmptySource` says more: no case-defined arrow has an empty
source. -/
theorem fixtureEmptyNoIdentity : ¬ arrowQuotientIdentityAt emptyBaseSignature := by
  intro h
  have hray : Fixtures.idArrow.rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) X) := by
    rw [idArrow_eq_listStar]
    exact twoRayStar_rayRef_zero
  obtain ⟨Γ, hΓ⟩ := inT_input_of_typed_arrow
    (κ := arrowQuotientTyping (S := emptyBaseSignature) (.base ()) (.base ())) (a := 0) (b := 1)
    rfl (h (.base ())).1.toRcShaped.typed hray
  obtain ⟨v, hv⟩ := sortInhabited_of_inTWith (fun _ _ hx => hx.2) hΓ
  exact (isValue_base_inv hv).elim fun c _ => nomatch (c : Empty)

end FibreComprehension

end TranscendentalSyntax.MLL.CaseTyped
