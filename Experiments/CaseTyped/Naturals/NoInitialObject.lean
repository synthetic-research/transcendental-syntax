import Experiments.CaseTyped.ConstantArrowsAt
import Experiments.CaseTyped.Naturals.Category

/-!
# R_c⁺ with N: `M_c^N` has no initial object

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves P3's target `noInitialObject`
(`CaseTyped.Naturals.Targets`), G3.noinit's first result, the initial *object* (IK's K3), in P3's
fifth proof wave (the review of #531, 6165264900, item 8: "P1 no-initial-object theorem via two
distinct constants to 2 from any inhabited source"). It is the instance at N's signature of the
base's form over any sort signature (`CaseTyped.ConstantArrowsAt`): no proof of the base is
restated here.

**What it proves.**
- *The two constant arrows into `2` at N* (`natConstArrowsApart`): at every type `A` of `M_c^N`,
  `constArrow (inl ⋆)` and `constArrow (inr ⋆)` are case-defined arrows `A → 2` at the fixed
  typing, and they are not `≃_c`: `CoproductContexts.constArrowsApart_at` at N's sort oracle
  (`natOracle`) and N's values (`natValue`).
- *The target* (`noInitialObject_holds`, the target `noInitialObject`): no type of `M_c^N` is
  initial, `CoproductContexts.noInitialType_at` at the same data. Every type of N's signature has
  a closed value, `N` having `z`.
- *In the bundled category* (`NatHom.exists_ne_two`, `NatHom.no_initial`): every hom-type
  `NatHom A 2` has two distinct classes, those of the two constant arrows; so no type has exactly
  one class into every type. The hom-types do not depend on `HMGU`, and no composite enters. Both
  are the quotient owner's theorems at N (`ArrowQuotientHom.exists_ne_two`,
  `ArrowQuotientHom.no_initial`, in `CaseTyped.ArrowQuotientProofs`) since the helpers'
  consolidation (the review of #548, 6173764333, item 6): `NatHom` is the owner's hom-type at N.

**Source contract.** IK report l. 90 ("Obstruction: there is no initial object") and §1.6, l. 335
("No initial object. Every type has a closed value, and const a ≄_c const b : I → 2"); VIK report
l. 185 ("No initial object: const a ≠ const b out of any inhabited I"); the synthesis's §4,
7240184179 l. 74 ("the absence of an initial object"). Read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/VIK-final-report.md). The review of #531 (6165264900),
item 8, quoted above. The target's statement, with `IsInitialType`, is
`CaseTyped.Naturals.Targets`'.

**What is not claimed.**
- *The initial algebra.* That `[z, s] : 1 + N → N` is no initial algebra, the mediating map to
  `(2, a, not)` being parity, is G3.noinit's second result, K5's, `parityNoMember`, proved in
  `CaseTyped.Naturals.Parity`: another statement, about an algebra and its mediating maps, which
  this one neither uses nor gives. Nothing here is about recursion, a natural-number object or
  formation.
- *An empty type*: every type of `M_c^N` is inhabited, and no type is formed. #528's finite
  tables between explicit carriers have an initial object, the empty carrier, which is supplied
  data and no type of N's signature; the two results do not contradict each other.
- *An `IsInitial` in `LocalisedStellar.CategoryData`*: none is added; the bundled form is written
  out on the hom-types `NatHom`, as the base's `noInitialCaseHom` is on `CaseHom`.
- *The same for lists over 2*: `CoproductContexts.noInitialType_at` applies to every signature
  with a sort oracle and a value of each sort; only N's instance is taken, the target being N's.

**Choices made here.**
- *By instance.* The proof is the base's general form at `natSignature`, `natOracle` and
  `isValue_natValue`; the carrier of `N` is not enumerated, and no numeral is listed: the source's
  closed value is `natValue I`.
- *The bundled corollary is on #531's `NatHom`*, at the fixed typing `natArrowTyping`: the
  owner's, at N's sort oracle and values.

**Choice.** All four theorems use `Classical.choice`, through the base's IC6
(`arrowSequent_iff_exhaustiveAt_at`) and D1-b (`equivC_iff_arrowRel`), which the forms over a
signature read.

**Ledger** (plan §4). Scope: naturals. Generated here: `natConstArrowsApart`,
`noInitialObject_holds`, `NatHom.exists_ne_two` and `NatHom.no_initial` (G3.noinit, given S0.* and
S3.N). The target `noInitialObject` (G3.noinit, the initial object, IK's K3) is proved here.
Supplied here: nothing.

**Imports.** `CaseTyped.ConstantArrowsAt`, for the general forms
(`CoproductContexts.constArrowsApart_at`, `CoproductContexts.noInitialType_at`) and the constant
arrow `CoproductContexts.constArrow`; `CaseTyped.Naturals.Category`, for the hom-types (`NatHom`,
`natArrowTyping`), and through it `CaseTyped.ArrowQuotientProofs` (the owner's
`ArrowQuotientHom.exists_ne_two` and `ArrowQuotientHom.no_initial`),
`CaseTyped.Naturals.Instances` (`natOracle`), `CaseTyped.Naturals.InternalCompletenessAt`
(`isValue_natValue`) and `CaseTyped.Naturals.Targets` (the target, `IsInitialType`). No
calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-- **The two constant arrows into `2` are case-defined and not `≃_c`, at every type of `M_c^N`**
(generated; ledger G3.noinit, given S0.* and S3.N; IK report l. 335: "Every type has a closed
value, and const a ≄_c const b : I → 2"): at the fixed typing of `⊢ A^⊥, 2`,
`constArrow (inl ⋆)` and `constArrow (inr ⋆)` are case-defined arrows `A → 2`, and they are not
`≃_c`. The instance at N's sort oracle and values of the base's
`CoproductContexts.constArrowsApart_at`. -/
theorem natConstArrowsApart (A : CaseSort natSignature.Base) :
    CaseArrow (natArrowTyping A sortTwo) 0 1
        (CoproductContexts.constArrow (inlTerm unitTerm)) ∧
      CaseArrow (natArrowTyping A sortTwo) 0 1
        (CoproductContexts.constArrow (inrTerm unitTerm)) ∧
      ¬ EquivC (arrowLocation (natArrowTyping A sortTwo) 0 1)
        (CoproductContexts.constArrow (inlTerm unitTerm))
        (CoproductContexts.constArrow (inrTerm unitTerm)) :=
  CoproductContexts.constArrowsApart_at natOracle isValue_natValue rfl rfl

/-- **`noInitialObject`, proved: `M_c^N` has no initial object** (generated; ledger G3.noinit, its
first result, the initial *object*, IK's K3, given S0.* and S3.N; IK report l. 90 and l. 335; VIK
report l. 185; the review of #531, 6165264900, item 8): no type `I` of N's signature has, at
every assignment of atoms and into every type, a case-defined arrow to which every case-defined
arrow is `≃_c`. The instance at N's sort oracle (`natOracle`) and values (`isValue_natValue`) of
the base's `CoproductContexts.noInitialType_at`: into `2`, the two constant arrows are not `≃_c`,
`I` having a closed value. Not the initial algebra: that `[z, s]` is none is `parityNoMember`,
which this proof does not use. -/
theorem noInitialObject_holds : noInitialObject :=
  fun I => CoproductContexts.noInitialType_at natOracle isValue_natValue I

namespace NatHom

/-- **Every type of `M_c^N` has two distinct arrows into `2`, in the bundled category**
(generated; ledger G3.noinit, given S0.* and S3.N): the classes of the two constant arrows, which
are not `≃_c`. The quotient owner's `ArrowQuotientHom.exists_ne_two`
(`CaseTyped.ArrowQuotientProofs`) at N's sort oracle and values, `NatHom` being the owner's
hom-type and `sortTwo` the sort `1 + 1`, by definition. No `HMGU`: the hom-types do not depend on
it. -/
theorem exists_ne_two (A : CaseSort natSignature.Base) : ∃ f g : NatHom A sortTwo, f ≠ g :=
  ArrowQuotientHom.exists_ne_two natOracle isValue_natValue A

/-- **No object of the bundled category of `M_c^N` is initial** (generated; ledger G3.noinit,
given S0.* and S3.N; IK report l. 90, "there is no initial object"): no type `I` has exactly one
class of case-defined arrows into every type. The quotient owner's `ArrowQuotientHom.no_initial`
(`CaseTyped.ArrowQuotientProofs`) at N's sort oracle and values. The dual of
`LocalisedStellar.CategoryData`'s `IsTerminal`, relative to every object, written out on the
hom-types `NatHom`, as the base's `noInitialCaseHom` is on `CaseHom`. No `HMGU`, and no
composite. -/
theorem no_initial (I : CaseSort natSignature.Base) :
    ¬ ∀ Z : CaseSort natSignature.Base, ∃ f : NatHom I Z, ∀ f' : NatHom I Z, f' = f :=
  ArrowQuotientHom.no_initial natOracle isValue_natValue I

end NatHom

end TranscendentalSyntax.MLL.CaseTyped.Naturals
