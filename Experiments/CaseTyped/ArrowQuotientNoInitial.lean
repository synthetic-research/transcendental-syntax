import Experiments.CaseTyped.ArrowQuotientProofs
import Experiments.CaseTyped.ConstantArrowsAt

/-!
# R_c⁺: no sort is initial among the classes of case-defined arrows, over any sort signature

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the sixth target of
`CaseTyped.ArrowQuotient`, `arrowQuotientNoInitial`: the absence of an initial object, at the
quotient owner that the review of #531 asks (6165264900, items 7 and 8: "P1 no-initial-object
theorem via two distinct constants to 2 from any inhabited source"). It is the form on the owner's
hom-types of the base's `CoproductContexts.noInitialType_at` and
`CoproductContexts.constArrowsApart_at` (`CaseTyped.ConstantArrowsAt`, #538), which are over any
sort signature already. #534's `CoproductContexts.noInitialCaseHom_holds`, at the generated types,
and #538's `Naturals.NatHom.exists_ne_two` and `Naturals.NatHom.no_initial`, at N, are its
instances (`CaseTyped.ArrowQuotientGenerated`, `CaseTyped.Naturals.ArrowQuotient`).

**What it proves**, over a sort signature `S` with a sort oracle and a closed value of each sort.
- *Two distinct classes into `2`* (`ArrowQuotientHom.exists_ne_two`): at every sort `A`, the
  classes of the two constant arrows `A → 1 + 1`, at `inl ⋆` and at `inr ⋆`, which are
  case-defined and not `≃_c` at the fixed typing (`CoproductContexts.constArrowsApart_at`).
- *No initial object* (`ArrowQuotientHom.no_initial`): no sort `I` has exactly one class into
  every sort. Such a sort would be initial on representatives, at every typing, which
  `CoproductContexts.noInitialType_at` refutes: the one class into `B` has a representative, to
  which every case-defined arrow `I → B` is `≃_c`, the typing being immaterial.
- *The target* (`arrowQuotientNoInitial_holds`).

**Its hypotheses, said.** A sort oracle `O : SortOracle S`, for D1-b, and a closed value `d s` of
each sort: those of the base's two theorems. No `HMGU`: the hom-types do not depend on it, and no
composite enters. No sort code. No finiteness of a sort, and no enumeration of its values.

**Source contract.** IK's report, l. 90 ("Obstruction: there is no initial object") and l. 335
("No initial object. Every type has a closed value, and const a ≄_c const b : I → 2"); VIK's
report, l. 185 ("No initial object: const a ≠ const b out of any inhabited I"). Read-only in the
Gate 0 notes (reports/IK-final-report.md, reports/VIK-final-report.md). The review of #531
(6165264900), item 8, quoted above. The statement is `CaseTyped.ArrowQuotient`'s.

**What is not claimed.**
- *The initial algebra*: that `[z, s] : 1 + N → N` is no initial algebra is
  `Naturals.parityNoMember`'s, another result. Nothing here is about recursion or a natural-number
  object.
- *Anything at a signature with an uninhabited sort*: the hypothesis `d` excludes it.
- *An `IsInitial` in `LocalisedStellar.CategoryData`*: the statement is written out on the
  hom-types, as the base's and N's are.
- *A terminal object, products or coproducts over `S`*: the next step, on the owner.

**Choices made here.**
- *A module of its own.* Until the helpers' consolidation `CaseTyped.ConstantArrowsAt` rested on
  `CaseTyped.CoproductContexts`, for `constArrow`, and through it on `CaseTyped.ArrowCategory`, so
  this proof could not be in `CaseTyped.ArrowQuotientProofs`, which `CaseTyped.ArrowCategory`
  imports. `CaseTyped.ConstantArrowsAt` now owns `constArrow` and rests on neither.
- *`no_initial` is derived from `noInitialType_at`*, the statement on representatives, to show
  that the two forms agree; it also follows from `exists_ne_two` at once.

**Choice.** All three theorems use `Classical.choice`, through the base's IC6
(`arrowSequent_iff_exhaustiveAt_at`) and D1-b (`equivC_iff_arrowRel`).

**Ledger** (plan §4). Scope: base. Generated here: `ArrowQuotientHom.exists_ne_two`,
`ArrowQuotientHom.no_initial` and `arrowQuotientNoInitial_holds` (G1.comp, given S0.*). The target
`arrowQuotientNoInitial` of `CaseTyped.ArrowQuotient` is proved here. Supplied here: nothing.

**Imports.** `CaseTyped.ArrowQuotientProofs`, for the classes (`ArrowQuotientHom.exists_rep`,
`ArrowQuotientHom.ofRep_eq_ofRep_iff`) and the typing lemmas (`arrowQuotientLocation_typing`,
`arrowQuotientCaseArrow_typing_iff`), and through it `CaseTyped.ArrowQuotient` (the statement and
the hom-types). `CaseTyped.ConstantArrowsAt`, for `CoproductContexts.constArrowsApart_at` and
`CoproductContexts.noInitialType_at`. No module of an extension, and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ArrowQuotientHom

variable {S : SortSignature} (O : SortOracle S) {d : CaseSort S.Base → Term signature}
  (hd : ∀ s, IsValue S s (d s))
include O hd

/-- **Every sort has two distinct classes into `2`, over a sort signature with a sort oracle and a
closed value of each sort** (generated; ledger G1.comp, given S0.*; IK report l. 335: "Every type
has a closed value, and const a ≄_c const b : I → 2"): the classes of the two constant arrows
`A → 1 + 1`, which are case-defined and not `≃_c` at the fixed typing
(`CoproductContexts.constArrowsApart_at`, `ArrowQuotientHom.ofRep_eq_ofRep_iff`). An inequality of
classes. No `HMGU`: the hom-types do not depend on it. The form over a sort signature of
`Naturals.NatHom.exists_ne_two`. -/
theorem exists_ne_two (A : CaseSort S.Base) :
    ∃ f g : ArrowQuotientHom A (.sum .one .one), f ≠ g :=
  let ⟨hl, hr, hne⟩ := CoproductContexts.constArrowsApart_at O hd
    (κ := arrowQuotientTyping A (.sum .one .one)) (a := 0) (b := 1) rfl rfl
  ⟨ofRep ⟨_, hl⟩, ofRep ⟨_, hr⟩, fun e => hne (ofRep_eq_ofRep_iff.mp e)⟩

/-- **No sort is initial among the classes, over such a signature** (generated; ledger G1.comp,
given S0.*; IK report l. 90, "there is no initial object"): no sort `I` has exactly one class of
case-defined arrows into every sort. If it had, then at every assignment of `I` and `B` to two
atoms a representative of the one class `I → B` would be a case-defined arrow to which every
case-defined arrow is `≃_c`, the typing being immaterial (`arrowQuotientCaseArrow_typing_iff`,
`arrowQuotientLocation_typing`): `I` would be initial on representatives, against
`CoproductContexts.noInitialType_at`. The dual of `LocalisedStellar.CategoryData`'s `IsTerminal`,
relative to every object, written out on the hom-types. No `HMGU`, and no composite. The form over
a sort signature of `Naturals.NatHom.no_initial`. -/
theorem no_initial (I : CaseSort S.Base) :
    ¬ ∀ Z : CaseSort S.Base, ∃ f : ArrowQuotientHom I Z, ∀ f' : ArrowQuotientHom I Z, f' = f := by
  intro h
  refine CoproductContexts.noInitialType_at O hd I fun κ i b B hi hb => ?_
  obtain ⟨p, hp⟩ := h B
  obtain ⟨f, rfl⟩ := exists_rep p
  refine ⟨f.1, (arrowQuotientCaseArrow_typing_iff hi hb).mpr f.2, fun g hg => ?_⟩
  rw [arrowQuotientLocation_typing hi hb]
  exact ofRep_eq_ofRep_iff.mp (hp (ofRep ⟨g, (arrowQuotientCaseArrow_typing_iff hi hb).mp hg⟩))

end ArrowQuotientHom

/-- **`arrowQuotientNoInitial`, proved** (generated; ledger G1.comp, given S0.*; IK report l. 90
and l. 335; VIK report l. 185; the review of #531, 6165264900, item 8): over every sort signature
with a sort oracle and a closed value of each sort, every sort has two distinct classes into `2`
(`ArrowQuotientHom.exists_ne_two`), and no sort has exactly one class into every sort
(`ArrowQuotientHom.no_initial`). The initial *object* only. -/
theorem arrowQuotientNoInitial_holds : arrowQuotientNoInitial :=
  fun _ O _ hd => ⟨ArrowQuotientHom.exists_ne_two O hd, ArrowQuotientHom.no_initial O hd⟩

end TranscendentalSyntax.MLL.CaseTyped
