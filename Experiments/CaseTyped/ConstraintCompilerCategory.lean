import Experiments.CaseTyped.ConstraintCompiler
import Experiments.CaseTyped.ArrowCategory

/-!
# R_c⁺: the constraint compiler and the arrow category: composition on admitted inputs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds what the finite local constraint compiler
(`CaseTyped.ConstraintCompiler`, #530) states about #498's category of case-defined arrows
(`CaseTyped.ArrowCategory`). It is a statement-first specification: each result is a
`def … : Prop`, proved by its `_holds` theorem in `CaseTyped.ConstraintCompilerCategoryProofs`.

**Why it is a module of its own.** The review of #530 decides it (review 6164795280, item 8): "I
recommend moving the composition target and proof to a separate
RestrictedArrows/ConstraintCompilerCategory module, with compatibility names preserved, before
adding the rest of H8-15c. The compiler specification, arithmetic, proof of admission, and
classification should not depend on ArrowCategory just for this single theorem." So
`constraintCompiler_composition` is here, moved from `CaseTyped.ConstraintCompiler` with its name
and its statement, and `CaseTyped.ConstraintCompiler` no longer imports `CaseTyped.ArrowCategory`.

**What it states.**
- `constraintCompiler_composition` (H8-15c, l. 31; **proved**,
  `constraintCompiler_composition_holds`): operational composition on admitted inputs. For classes
  of case-defined arrows between the sorts of three shapes that keep the admitted values, equality
  on the admitted inputs is a congruence for composition by execution, under `HMGU`.

**Source contract.** The #58 records, by comment id, with the lines of the comment body.
- H8-15 (7342327667), §c, l. 31: "For admitted subsets and ambient CaseHom, restrict to
  subset-preserving maps then quotient by equality on admitted inputs; toFun_comp gives congruence
  (HMGU)".
- H8-14 (7341973333), §d, l. 38: "f∼_S g iff ∀ x∈S, toFun f x=toFun g x".
- The review of #520, its item 5: "then operational composition on admitted inputs"; the review of
  #530 (review 6164795280), its item 8, quoted above.

**What is not claimed.**
- Any proof in this module.
- A restricted category as a bundled structure, the realisation of every map of admitted values,
  a native empty arrow, or a compiler from guards to case-defined arrows:
  `constraintCompiler_composition` is the congruence alone, in #498's bundled category.
- Anything of H8-15b, or about dependent or higher types.

**Choices made here.**
- *Operational composition* is read as H8-15c's quotient "by equality on admitted inputs" of #498's
  `CaseHom`, whose composition is by an execution of the wired cut.
- *`HMGU`* is a hypothesis of the existence of composites only, as it is an argument of
  `CaseHom.comp`.

**Choice.** `constraintCompiler_composition` uses `Classical.choice`, through #498's `CaseHom.comp`
and `CaseHom.toFun`.

**Ledger** (plan §4). Scope: base. Generated here, stated here and proved in
`CaseTyped.ConstraintCompilerCategoryProofs` (lean proved): `constraintCompiler_composition`
(G1.comp, given S0.*, S1.wire, L.hMGU and L.encoding). Supplied here: nothing.

**Imports.** `CaseTyped.ConstraintCompiler`, for the shapes, the constraints and the compiled
guards; `CaseTyped.ArrowCategory`, for `CaseHom`, `CaseHom.comp`, `CaseHom.toFun`, `ValueSet`, and
`HMGU` through `CaseTyped.Execution`. No proof module and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Operational composition on admitted inputs (H8-15c, l. 31) -/

/-- **Operational composition on admitted inputs** (generated, proved in
`CaseTyped.ConstraintCompilerCategoryProofs`: `constraintCompiler_composition_holds`; ledger
G1.comp, given S0.*, S1.wire, L.hMGU and L.encoding; #58 record 7342327667, H8-15c, l. 31: "For
admitted subsets and ambient CaseHom, restrict to subset-preserving maps then quotient by equality
on admitted inputs; toFun_comp gives congruence (HMGU)"; record 7341973333, H8-14d, l. 38: "f∼_S g
iff ∀ x∈S, toFun f x=toFun g x"; the review of #520, item 5): under `HMGU`, for three shapes with a
system each, and classes of case-defined arrows `f, f'` from the first sort to the second and
`g, g'` from the second to the third in #498's bundled category, whose composition is by an
execution of the wired cut: if `f` and `g` send admitted values to admitted values, `f` and `f'`
agree on the admitted values of the first system and `g` and `g'` on those of the second, then the
composite of `f` and `g` sends admitted values to admitted values, and the two composites agree on
the admitted values of the first system. So equality on the admitted inputs is a congruence for
operational composition, among the classes that keep the admitted values.

This is an external restriction of the ambient category, as H8-15c says: no native empty arrow,
no arrow defined on the admitted values alone, and no compiler from guards to arrows.

It is the twelfth statement of #530's specification, moved here from `CaseTyped.ConstraintCompiler`
with its name and its statement unchanged (the review of #530, item 8). -/
def constraintCompiler_composition : Prop :=
  ∀ (hMGU : HMGU) (S T U : RecordShape) (cs ds es : List LocalConstraint)
    (f f' : CaseHom S.sort T.sort) (g g' : CaseHom T.sort U.sort),
    (∀ x : ValueSet S.sort, GuardAdmitted S.sort (S.guards cs) x.1 →
      GuardAdmitted T.sort (T.guards ds) (f.toFun x).1) →
    (∀ y : ValueSet T.sort, GuardAdmitted T.sort (T.guards ds) y.1 →
      GuardAdmitted U.sort (U.guards es) (g.toFun y).1) →
    (∀ x : ValueSet S.sort, GuardAdmitted S.sort (S.guards cs) x.1 → f.toFun x = f'.toFun x) →
    (∀ y : ValueSet T.sort, GuardAdmitted T.sort (T.guards ds) y.1 → g.toFun y = g'.toFun y) →
    ∀ x : ValueSet S.sort, GuardAdmitted S.sort (S.guards cs) x.1 →
      GuardAdmitted U.sort (U.guards es) ((CaseHom.comp hMGU f g).toFun x).1 ∧
      (CaseHom.comp hMGU f g).toFun x = (CaseHom.comp hMGU f' g').toFun x

end TranscendentalSyntax.MLL.CaseTyped
