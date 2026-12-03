import Experiments.CaseTyped.ConstantArrowsAt
import Experiments.CaseTyped.CoproductContexts

/-!
# R_c⁺: no generated type is initial

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three statements of
`CaseTyped.CoproductContexts` that answer item 9 of the review of #529: "Separately prove no
initial object among inhabited generated case-defined sorts (two distinct constant maps to 2 from
any inhabited source); coordinate with #528's external empty-carrier initial object." No statement
of that module is changed here.

**What it proves.**
- *Constant arrows* (`caseArrow_constArrow`, `arrowRel_constArrow`, `constArrow_not_equivC`): for
  a closed value `v` of `B`, the constant arrow `constArrow v = [+(0)(x), −(1)(v)]` is a
  case-defined arrow `A → B` at every generated type `A`, a one-star arrow whose guard is a
  variable and whose output has none; its relation relates every closed value of `A` to `v`, and
  nothing else; and the constant arrows at two distinct values are not `≃_c`, `A` having a closed
  value and `≃_c` being equality of the relations (D1-b).
- *`constArrowsApart_holds`*: the two constant arrows `A → 2`, at `inl ⋆` and at `inr ⋆`, are
  case-defined and not `≃_c`.
- *`noInitialGeneratedType_holds`*: no generated type `I` has, at every typing and into every
  generated type, a case-defined arrow to which every case-defined arrow is `≃_c`: at `2`, both
  constant arrows would be `≃_c` to it. P3's target `Naturals.noInitialObject`, read at the
  generated types.

  These five are `CaseTyped.ConstantArrowsAt`'s theorems over any sort signature
  (`caseArrow_constArrow_at`, `arrowRel_constArrow_at`, `constArrow_not_equivC_at`,
  `constArrowsApart_at`, `noInitialType_at`) at the generated types, their sort oracle
  (`SortOracle.gen`) and their values (`isValue_genValue`), a line each since the helpers'
  consolidation (the review of #548, 6173764333, item 6); their statements are unchanged.
- *`noInitialCaseHom_holds`*: in #498's bundled category of case-defined arrows up to `≃_c`, every
  object has two distinct arrows into `2`, the classes of the two constant arrows; so no object
  has exactly one arrow into every object. It is the quotient owner's `arrowQuotientNoInitial_holds`
  (`CaseTyped.ArrowQuotientProofs`) at the generated types, since the helpers' consolidation:
  `CaseHom` is the owner's hom-type there, by definition (`CaseTyped.ArrowQuotientGenerated`).

**Source contract.**
- The review of #529 (6164738061), item 9, quoted above.
- IK's report, l. 335: "No initial object. Every type has a closed value, and const a ≄_c const b
  : I → 2"; l. 90: "Obstruction: there is no initial object". VIK's report, l. 185: "No initial
  object: const a ≠ const b out of any inhabited I". Both at N; here at the generated types.
- P3's target `Naturals.noInitialObject`, with `Naturals.IsInitialType`
  (`CaseTyped.Naturals.Targets`): "from `I` to every type, at every assignment of atoms, there is
  a case-defined arrow, and it is unique up to `≃_c`". `noInitialGeneratedType` writes the same
  property out at `genSignature`. The target at the naturals' signature is proved in
  `CaseTyped.Naturals.NoInitialObject`, from the forms over any signature of
  `CaseTyped.ConstantArrowsAt`.
- TFb's record 7230026267, §3, l. 103: "uniqueness, terminality and M_c^gen ≃ FinSet_{≠∅}, by
  separation, with FinSet as an oracle only": the category of nonempty finite sets has no initial
  object either. That comparison is not used here.

**What is not claimed.**
- An initial object, an internal empty type or a type formation. Every generated type has a
  closed value (`isValue_genValue`), and the statements are about those types only.
- Anything about a category with other objects. #528's finite tables between explicit carriers
  (not in this library yet) have an initial object, the empty carrier, which is supplied data and
  no generated type: the two results do not contradict each other, and nothing is claimed about
  that category.
- An `IsInitial` in `LocalisedStellar.CategoryData`: none is added. The bundled form is the dual
  of `IsTerminal`, written out on the hom-types `CaseHom`.
- Anything about `ContextEquiv`: the two constant arrows are already apart for `≃_c`, the coarser
  relation.
- The naturals' `Naturals.noInitialObject`, which is about another signature.

**Choices made here.**
- *The constant arrow is one generic star*, as IK's `const a`, not the ground split of the
  constant function (`caseArrow_groundSplit_values`), which has one star for each value of `A`.
  The two are `≃_c`, having one relation.
- *The first two lemmas are for any closed value of any generated type*; the statements read them
  at `inl ⋆` and `inr ⋆`.
- *By instance.* No proof over a signature is restated here: each theorem on the constant arrows
  is the form over any sort signature at `genSignature`, and the typing is the fixed one,
  `arrowTyping A B`.
- *`noInitialCaseHom` needs no `HMGU`*: the hom-types do not depend on it, and no composite
  enters.
- *Namespace.* Every declaration here is in `CoproductContexts`, with its statements.

**Choice.** `caseArrow_constArrow`, `constArrow_not_equivC` and the three statement theorems use
`Classical.choice`, through IC6 (`arrowSequent_iff_exhaustiveAt_at`) and D1-b
(`equivC_iff_arrowRel`), which the forms over a signature read. `arrowRel_constArrow` uses
`propext` and `Quot.sound` only.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved (G1.comp, given
S0.*): `caseArrow_constArrow`, `constArrow_not_equivC`, `constArrowsApart_holds`,
`noInitialGeneratedType_holds` and `noInitialCaseHom_holds`. Support, proved:
`arrowRel_constArrow` (S0.sequent).

**Imports.** `CaseTyped.ConstantArrowsAt`, for the forms over any sort signature
(`caseArrow_constArrow_at`, `arrowRel_constArrow_at`, `constArrow_not_equivC_at`,
`constArrowsApart_at`, `noInitialType_at`) and `constArrow`; through it `CaseTyped.Grounding`
(`SortOracle.gen`), `CaseTyped.Sorts` (`sortInhabited_gen`) and `CaseTyped.CoPoints`
(`isValue_genValue`). `CaseTyped.CoproductContexts`, for the statements; through it
`CaseTyped.ArrowCategory` (`arrowTyping`, `CaseHom`) and `CaseTyped.ArrowQuotientProofs` (the
owner's `arrowQuotientNoInitial_holds`). No proof or calibration module of this step.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace CoproductContexts

/-! ## Constant arrows -/

section ConstantArrows

variable {A B : CaseSort genSignature.Base} {v w : Term signature}

/-- **The constant arrow at a closed value is a case-defined arrow** (generated; ledger G1.comp,
given S0.*): for a closed value `v` of `B`, `constArrow v = [+(0)(x), −(1)(v)]` is a case-defined
arrow `A → B` at every generated type `A`. `caseArrow_constArrow_at`
(`CaseTyped.ConstantArrowsAt`) at the generated types, their values (`isValue_genValue`) and the
fixed typing. -/
theorem caseArrow_constArrow (hv : IsValue genSignature B v) :
    CaseArrow (arrowTyping A B) 0 1 (constArrow v) :=
  caseArrow_constArrow_at isValue_genValue rfl rfl hv

/-- **The relation of a constant arrow** (support; ledger S0.sequent): `constArrow v` relates every
closed value of `A` to `v`, and nothing else. An equality of relations. `arrowRel_constArrow_at`
(`CaseTyped.ConstantArrowsAt`) at the generated types and the fixed typing. No choice. -/
theorem arrowRel_constArrow (hv : IsValue genSignature B v) (x y : Term signature) :
    ArrowRel genSignature (arrowLocation (arrowTyping A B) 0 1) (rootSite 0) (rootSite 1)
        (constArrow v) x y ↔ IsValue genSignature A x ∧ y = v :=
  arrowRel_constArrow_at (sortInhabited_gen A) rfl rfl hv x y

/-- **The constant arrows at two distinct values are not `≃_c`** (generated; ledger G1.comp, given
S0.*; IK report l. 335: "Every type has a closed value, and const a ≄_c const b"): for distinct
closed values `v` and `w` of `B`, `constArrow v` and `constArrow w` are not `≃_c` at `⊢ A^⊥, B`.
`constArrow_not_equivC_at` (`CaseTyped.ConstantArrowsAt`) at the generated types, their sort
oracle (`SortOracle.gen`), their values and the fixed typing: `≃_c` is equality of the relations
(D1-b), and the closed value `genValue A` of `A` is related to `v` by one and to `w` by the
other. -/
theorem constArrow_not_equivC (hv : IsValue genSignature B v) (hw : IsValue genSignature B w)
    (hne : v ≠ w) :
    ¬ EquivC (arrowLocation (arrowTyping A B) 0 1) (constArrow v) (constArrow w) :=
  constArrow_not_equivC_at SortOracle.gen isValue_genValue rfl rfl hv hw hne

end ConstantArrows

/-! ## No initial object -/

/-- **The two constant arrows into `2` are case-defined and not `≃_c`, proved** (generated; ledger
G1.comp, given S0.*; the statement `constArrowsApart`): `constArrowsApart_at`
(`CaseTyped.ConstantArrowsAt`) at the generated types, their sort oracle, their values and the
fixed typing of `⊢ A^⊥, 2`: the two values `inl ⋆` and `inr ⋆` of `2` are distinct. -/
theorem constArrowsApart_holds : constArrowsApart := fun _ =>
  constArrowsApart_at SortOracle.gen isValue_genValue rfl rfl

/-- **No generated type is initial, proved** (generated; ledger G1.comp, given S0.*; the statement
`noInitialGeneratedType`; IK report l. 335, "No initial object"): `noInitialType_at`
(`CaseTyped.ConstantArrowsAt`) at the generated types, their sort oracle and their values. If `I`
were initial, the two constant arrows `I → 2` would be `≃_c` to one arrow, hence to each other. -/
theorem noInitialGeneratedType_holds : noInitialGeneratedType := fun I =>
  noInitialType_at SortOracle.gen isValue_genValue I

/-- **No object of the bundled category is initial, proved** (generated; ledger G1.comp, given
S0.*; the statement `noInitialCaseHom`): the quotient owner's `arrowQuotientNoInitial_holds`
(`CaseTyped.ArrowQuotientProofs`) at the generated types, their sort oracle and their values,
`CaseHom` being the owner's hom-type and `Fixtures.two` the sort `1 + 1` by definition: the classes
of the two constant arrows `A → 2` are distinct, so an object with exactly one arrow into every
object does not exist. No `HMGU`: the hom-types do not depend on it. -/
theorem noInitialCaseHom_holds : noInitialCaseHom :=
  arrowQuotientNoInitial_holds genSignature SortOracle.gen genValue isValue_genValue

end CoproductContexts

end TranscendentalSyntax.MLL.CaseTyped
