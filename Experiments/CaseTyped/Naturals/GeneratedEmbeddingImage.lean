import Experiments.CaseTyped.Naturals.GeneratedEmbeddingImageTargets
import Experiments.CaseTyped.Naturals.PMCategory

/-!
# R_c⁺ with N: the image of the embedding of the generated types' category, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the five targets of
`CaseTyped.Naturals.GeneratedEmbeddingImageTargets`, each in full, as the review of #542 asks
(6171532939, item 6: "Formalize this short nonessential-surjectivity theorem (finite values for
lifted sorts, injective numerals into N) rather than leave it implicit"; item 8 (iii): "bundle the
nonessential-surjectivity proof"): the embedding of the generated types' category of case-defined
arrows up to `≃_c` in the category at N is not essentially surjective, `N` being isomorphic to no
lifted generated type; and, at N, the sorts with finitely many closed values are the lifts of the
generated types.

**What it proves.**
- *On sorts and closed values, with no arrow* (`generatedEmbeddingFiniteSorts_holds`):
  - a lifted generated type has finitely many closed values, in every sort signature: `genValues`
    lists them (`generatedEmbeddingFiniteSort_liftGenSort`);
  - a sort is the lift of `A` exactly when `unliftGenSort` reads `A` back from it, in every sort
    signature (`generatedEmbeddingLiftGenSort_eq_iff`);
  - a sort of N's signature in which a base sort occurs has an injective sequence of closed
    values (`generatedEmbeddingInjectiveValues`): the numerals at `N`, their injections at a sum,
    and their pairs with a closed value of the other factor at a product;
  - the pigeonhole step, on relations between terms, in every sort signature
    (`generatedEmbeddingPigeonhole`): no relation sends an injective sequence of terms into the
    closed values of a sort that has finitely many, when another relation takes its outputs back.
- *On relations, with no `HMGU`* (`generatedEmbeddingNoInverseRelations_holds`, and the first
  clause of `generatedEmbeddingBaseSortsNotIsomorphic_holds`): for a sort `τ` with an injective
  sequence of closed values and a generated type `A`, no two classes `τ → liftGenSort natSignature
  A` and back have relations that compose to the two diagonals
  (`generatedEmbeddingRelations_not_inverse`); at `N` the sequence is the numerals.
- *In the category at N, under `HMGU`* (`generatedEmbeddingNatNotIsomorphic_holds`, and the second
  clause of `generatedEmbeddingBaseSortsNotIsomorphic_holds`): an isomorphism of
  `natCaseArrowCategory hMGU` has an inverse class, and the relations of the two compose to the
  two diagonals (`generatedEmbeddingRelations_of_isIso`, by `NatHom.rel_comp` and
  `NatHom.rel_id`); so `N`, and every sort in which a base sort occurs, is isomorphic to no
  lifted generated type.
- *For the bundled transfer, under `HMGU`* (`generatedEmbeddingNotEssentiallySurjective_holds`):
  `sortNat` is isomorphic to no object `b x` of `arrowQuotientGeneratedTransfer hMGU`, so the
  transfer is not essentially surjective.

**How the Lean proof follows the hand argument.** It is the argument of
`CaseTyped.Naturals.GeneratedEmbeddingImageTargets`' header, step for step. A class's relation is
a function of PM (`NatHom.isPMFunction_rel`), so total on the closed values of its source
(`IsPMFunction.total`) with closed values of its target as outputs (`IsPMFunction.isValue`). The
first class's relation then sends the numerals into the closed values of the lifted sort, which
`genValues` lists; were two numerals sent to one value, the second class's relation would take
that value to both, by the diagonal at `N`, so the two are equal (`numeral_injective`). The
pigeonhole principle is the main library's, for `Fin` (`no_injection_fin_succ`), after a finite
choice of the images' positions in the list (`exists_fin_family`): no classical step there. The
proof reads the diagonal at the sort with the injective sequence only; the statements keep both
diagonals, as the targets do.

**Source contract.** `CaseTyped.Naturals.GeneratedEmbeddingImageTargets`', whose statements these
are the proofs of: the review of #542 (6171532939), items 6 and 8 (iii); IK's report, l. 26 ("V_τ
is the set of closed values. It is countably infinite iff τ contains N"), l. 120 and §1.9, l. 445
(reports/IK-final-report.md, read-only in the Gate 0 notes).

**What is not claimed.**
- *An equivalence of categories, or an inverse functor*: none is stated.
- *Anything about arrows from or to `N`* beyond the targets: in particular not that `N` is no
  retract of a lifted sort, though the proof reads one diagonal only; and nothing about two sorts
  in which a base sort occurs.
- *Products, a terminal object or coproducts*, at N or at the owner, and no universal property
  against every object.
- *A natural-number object, recursion*, or anything about dependent or higher types, identity
  types or univalence.
- *That composites exist with no `HMGU`*: the statements in the category take it, as the
  category's composition does; the statements on relations and on sorts take none.

**Choices made here.**
- *Through the public lemmas of the category at N.* The proofs read `NatHom` through
  `NatHom.isPMFunction_rel`, `NatHom.rel_comp` and `NatHom.rel_id`, and `IsPMFunction` through
  `IsPMFunction.total` and `IsPMFunction.isValue`; `NatHom`, its operations and `IsPMFunction`
  are not unfolded. Two steps read a record by definition, as `natPMTransfer` and
  `arrowQuotientGeneratedTransfer` do: that an isomorphism of `natCaseArrowCategory hMGU` is two
  equations of `NatHom.comp hMGU` against `NatHom.id`, the record's fields being those
  (`generatedEmbeddingRelations_of_isIso`); and that the indices of
  `arrowQuotientGeneratedTransfer hMGU` are the generated types, with `liftGenSort natSignature`
  as its `b` (`generatedEmbeddingNotEssentiallySurjective_holds`).
- *The relational step is stated at a sort with an injective sequence of closed values*, so that
  it serves `N` and every sort in which a base sort occurs.
- *The pigeonhole step is stated on relations.* `CaseTyped.Naturals.Exactness`'
  `not_finiteSort_nat` is the same argument at the numerals and the identity relation. To use it
  as it is, a list of the numerals would have to be built from a list of the lifted sort's
  values, by choosing a preimage of each; on relations no list is built, and nothing is chosen.
- *"Infinitely many" is proved positively*: the sequence is built by recursion on the sort, and
  the direction "finitely many closed values, so a lift" of target 4 is the pigeonhole step at
  the identity relation. `CaseTyped.Naturals.ExactSorts`' `natFiniteSort_sum_inv` and
  `natFiniteSort_prod_inv` with `CaseTyped.Naturals.Exactness`' `not_finiteSort_nat` would give
  that direction too, without the sequence.

**Choice.** No `Classical.choice`: `generatedEmbeddingFiniteSort_liftGenSort`,
`generatedEmbeddingLiftGenSort_eq_iff`, `generatedEmbeddingInjectiveValues`,
`generatedEmbeddingPigeonhole` and `generatedEmbeddingFiniteSorts_holds`. The others,
`generatedEmbeddingRelations_not_inverse`, `generatedEmbeddingRelations_of_isIso`,
`generatedEmbeddingNoInverseRelations_holds`, `generatedEmbeddingNatNotIsomorphic_holds`,
`generatedEmbeddingNotEssentiallySurjective_holds` and
`generatedEmbeddingBaseSortsNotIsomorphic_holds`, use it through the category at N:
`NatHom.rel` and `NatHom.isPMFunction_rel` (Result S, Lemma L's Ramsey step, IC6), and the chosen
composite of `NatHom.comp`.

**Ledger** (plan §4). Scope: naturals. Generated here: `generatedEmbeddingInjectiveValues`,
`generatedEmbeddingRelations_not_inverse`, `generatedEmbeddingNoInverseRelations_holds` and
`generatedEmbeddingFiniteSorts_holds` (G3.PM, given S0.* and S3.N);
`generatedEmbeddingRelations_of_isIso`, `generatedEmbeddingNatNotIsomorphic_holds`,
`generatedEmbeddingNotEssentiallySurjective_holds` and
`generatedEmbeddingBaseSortsNotIsomorphic_holds` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N).
Support, proved: `generatedEmbeddingFiniteSort_liftGenSort` and
`generatedEmbeddingLiftGenSort_eq_iff` (G3.IC), `generatedEmbeddingPigeonhole` (S0.pres). The five
targets of `CaseTyped.Naturals.GeneratedEmbeddingImageTargets` are proved here. Supplied here:
nothing.

**Imports.** `CaseTyped.Naturals.GeneratedEmbeddingImageTargets`, for the statements, and through
it `CaseTyped.Naturals.GeneratedEmbedding` (`arrowQuotientGeneratedTransfer`),
`CaseTyped.Naturals.Category` (`NatHom`, `NatHom.rel` and its lemmas, `natCaseArrowCategory`),
`CaseTyped.Naturals.Conservativity` (`unliftGenSort` and its two lemmas,
`isValue_liftGenSort_iff`, all wrappers of the base's since the helpers' consolidation; so
`generatedEmbeddingInjectiveValues` rewrites with `unliftGenSort`'s equation before it unfolds the
base's `CaseTyped.unliftGenSort`, of `CaseTyped.GeneratedLiftProofs`),
`CaseTyped.Naturals.InternalCompletenessAt` (`natValue`,
`isValue_natValue`) and `CaseTyped.Naturals.Constructors` (`numeral_injective`,
`isValue_numeral`). `CaseTyped.Naturals.PMCategory`, for `IsPMFunction.total` and
`IsPMFunction.isValue`. Through them `CaseTyped.PointBiorthogonals` (`genValues`,
`mem_genValues_iff`, `pairTerm_inj`), `CaseTyped.Exactness` (`inlTerm_inj`, `inrTerm_inj`),
`CaseTyped.Patterns` (`FiniteSort`), `CaseTyped.Sorts` (`exists_fin_family`) and the main
library's `no_injection_fin_succ`. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Finitely many closed values, and infinitely many -/

/-- **A lifted generated type has finitely many closed values, in every sort signature** (support;
ledger G3.IC): they are the generated type's (`isValue_liftGenSort_iff`), which `genValues` lists
(`mem_genValues_iff`). "Finitely many" is the base's `FiniteSort`: a list that has every closed
value. The lifted sorts are the finite sorts in the syntactic reading; this is one half of the
semantic one. No choice. -/
theorem generatedEmbeddingFiniteSort_liftGenSort (S : SortSignature)
    (A : CaseSort genSignature.Base) : FiniteSort S (liftGenSort S A) :=
  ⟨genValues A, fun _ hv => mem_genValues_iff.mpr (isValue_liftGenSort_iff.mp hv)⟩

/-- **A sort is the lift of `A` exactly when `unliftGenSort` reads `A` back from it, in every sort
signature** (support; ledger G3.IC): `unliftGenSort_liftGenSort` and
`liftGenSort_of_unliftGenSort`, as one iff. The syntactic reading of "finite": the lifts are the
sorts in which no base sort occurs. An equality of sorts against an equality of
`unliftGenSort`'s values. No choice. -/
theorem generatedEmbeddingLiftGenSort_eq_iff {S : SortSignature} {τ : CaseSort S.Base}
    {A : CaseSort genSignature.Base} : liftGenSort S A = τ ↔ unliftGenSort S τ = some A :=
  ⟨fun h => h ▸ unliftGenSort_liftGenSort A, liftGenSort_of_unliftGenSort⟩

/-- **A sort of N's signature in which a base sort occurs has an injective sequence of closed
values** (generated; ledger G3.PM, given S0.* and S3.N; IK report l. 26: "It is countably infinite
iff τ contains N"; the review of #542, 6171532939, item 6: "structural inhabitation and
infinite-position injection"), by recursion on the sort:
- at `N`, the one base sort of the signature, the numerals (`isValue_numeral`,
  `numeral_injective`);
- at a sum, the injections of the sequence of a summand in which a base sort occurs
  (`inlTerm_inj`, `inrTerm_inj`);
- at a product, the pairs of the sequence of a factor in which a base sort occurs with a closed
  value of the other factor (`natValue`, `pairTerm_inj`), every sort of N's signature having one;
- `1` is the lift of a generated type.

"Infinitely many", stated positively. Equality of terms along the sequence. No choice. -/
theorem generatedEmbeddingInjectiveValues :
    ∀ τ : CaseSort natSignature.Base, unliftGenSort natSignature τ = none →
      ∃ e : Nat → Term signature, (∀ n, IsValue natSignature τ (e n)) ∧
        ∀ m n, e m = e n → m = n
  | .one, h => by cases h
  | .base .nat, _ => ⟨numeral, isValue_numeral, fun _ _ h => numeral_injective h⟩
  | .sum a b, h => by
      cases ha : unliftGenSort natSignature a with
      | none =>
          obtain ⟨e, he, hinj⟩ := generatedEmbeddingInjectiveValues a ha
          exact ⟨fun n => inlTerm (e n), fun n => InTWith.inl (he n),
            fun m n hmn => hinj m n (inlTerm_inj hmn)⟩
      | some a' =>
          cases hb : unliftGenSort natSignature b with
          | none =>
              obtain ⟨e, he, hinj⟩ := generatedEmbeddingInjectiveValues b hb
              exact ⟨fun n => inrTerm (e n), fun n => InTWith.inr (he n),
                fun m n hmn => hinj m n (inrTerm_inj hmn)⟩
          | some b' =>
              rw [unliftGenSort] at h ha hb
              simp [CaseTyped.unliftGenSort, ha, hb] at h
  | .prod a b, h => by
      cases ha : unliftGenSort natSignature a with
      | none =>
          obtain ⟨e, he, hinj⟩ := generatedEmbeddingInjectiveValues a ha
          exact ⟨fun n => pairTerm (e n) (natValue b),
            fun n => InTWith.pair (he n) (isValue_natValue b),
            fun m n hmn => hinj m n (pairTerm_inj hmn).1⟩
      | some a' =>
          cases hb : unliftGenSort natSignature b with
          | none =>
              obtain ⟨e, he, hinj⟩ := generatedEmbeddingInjectiveValues b hb
              exact ⟨fun n => pairTerm (natValue a) (e n),
                fun n => InTWith.pair (isValue_natValue a) (he n),
                fun m n hmn => hinj m n (pairTerm_inj hmn).2⟩
          | some b' =>
              rw [unliftGenSort] at h ha hb
              simp [CaseTyped.unliftGenSort, ha, hb] at h

/-- **The pigeonhole step: no relation sends an injective sequence of terms into the closed values
of a sort that has finitely many, when another relation takes its outputs back** (support; ledger
S0.pres), in every sort signature: let `T` have a list of all its closed values, let `R` relate
each `e n` to a closed value of `T`, let `R'` be total on the closed values of `T`, and let `R'`
take `R`'s outputs back (`R x y` and `R' y z` give `x = z`). Then `e` is not injective. Each of
the first `|l| + 1` terms of the sequence has an image at a position of the list (a finite choice,
`exists_fin_family`); two with one position have one image, which `R'` takes to both, so they are
equal; and no map `Fin (|l| + 1) → Fin |l|` is injective (the main library's
`no_injection_fin_succ`). About relations between terms: no arrow and no class. No choice. -/
theorem generatedEmbeddingPigeonhole {S : SortSignature} {T : CaseSort S.Base}
    {R R' : Term signature → Term signature → Prop} {e : Nat → Term signature}
    (hfin : FiniteSort S T) (hR : ∀ n, ∃ y, R (e n) y ∧ IsValue S T y)
    (hR' : ∀ y, IsValue S T y → ∃ z, R' y z) (hback : ∀ x y z, R x y → R' y z → x = z)
    (hinj : ∀ m n, e m = e n → m = n) : False := by
  obtain ⟨l, hl⟩ := hfin
  have hidx : ∀ i : Fin (l.length + 1), ∃ j : Fin l.length,
      R (e i.val) l[j.val] ∧ IsValue S T l[j.val] := fun i => by
    obtain ⟨y, hy, hv⟩ := hR i.val
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hl y hv)
    exact ⟨⟨j, hj⟩, hy, hv⟩
  obtain ⟨φ, hφ⟩ := exists_fin_family hidx
  refine no_injection_fin_succ l.length φ fun i j hij => Fin.ext (hinj _ _ ?_)
  have hi := (hφ i).1
  rw [hij] at hi
  obtain ⟨z, hz⟩ := hR' _ (hφ j).2
  exact (hback _ _ _ hi hz).trans (hback _ _ _ (hφ j).1 hz).symm

/-- **`generatedEmbeddingFiniteSorts`, proved** (generated; ledger G3.PM, given S0.* and S3.N; IK
report l. 26; the review of #542, 6171532939, item 6), for every sort `τ` of N's signature:
1. if some list has every closed value of `τ`, then `unliftGenSort` reads a generated type back
   from `τ`, whose lift `τ` is (`liftGenSort_of_unliftGenSort`): otherwise `τ` has an injective
   sequence of closed values (`generatedEmbeddingInjectiveValues`), against the pigeonhole step at
   the identity relation (`generatedEmbeddingPigeonhole`); conversely a lift has the list
   `genValues` (`generatedEmbeddingFiniteSort_liftGenSort`);
2. `generatedEmbeddingLiftGenSort_eq_iff`;
3. `generatedEmbeddingInjectiveValues`.

The semantic reading of "finite" against the syntactic one. No choice, and no arrow. -/
theorem generatedEmbeddingFiniteSorts_holds : generatedEmbeddingFiniteSorts := by
  intro τ
  refine ⟨⟨fun hfin => ?_, ?_⟩, fun _ => generatedEmbeddingLiftGenSort_eq_iff,
    generatedEmbeddingInjectiveValues τ⟩
  · cases hτ : unliftGenSort natSignature τ with
    | some A => exact ⟨A, liftGenSort_of_unliftGenSort hτ⟩
    | none =>
        obtain ⟨e, he, hinj⟩ := generatedEmbeddingInjectiveValues τ hτ
        exact (generatedEmbeddingPigeonhole (R := fun x y => x = y) (R' := fun y z => y = z) hfin
          (fun n => ⟨e n, rfl, he n⟩) (fun y _ => ⟨y, rfl⟩) (fun _ _ _ h h' => h.trans h')
          hinj).elim
  · rintro ⟨A, rfl⟩
    exact generatedEmbeddingFiniteSort_liftGenSort natSignature A

/-! ## On relations, with no `HMGU` -/

/-- **No two classes between a sort with an injective sequence of closed values and a lifted
generated type have relations that compose to the two diagonals** (generated; ledger G3.PM, given
S0.* and S3.N; the review of #542, 6171532939, item 6: "an isomorphism of these categories induces
inverse typed total functions on values, by rel_id/rel_comp and the case-arrow relation theorem"):
let `e` be an injective sequence of closed values of a sort `τ` of N's signature, `A` a generated
type, `f` a class `τ → liftGenSort natSignature A` and `g` a class back. The relation of a class
is a function of PM (`NatHom.isPMFunction_rel`): `f`'s is total on the closed values of `τ`, with
closed values of the lifted sort as outputs, and `g`'s is total on those
(`IsPMFunction.total`, `IsPMFunction.isValue`). Were the composite of the two the diagonal of the
closed values of `τ`, `g`'s relation would take `f`'s outputs back, against the pigeonhole step
(`generatedEmbeddingPigeonhole`), the lifted sort having finitely many closed values
(`generatedEmbeddingFiniteSort_liftGenSort`). Equalities of relations between closed terms. The
proof reads the first diagonal only; the statement keeps both, as the targets do. No `HMGU`: no
composite of classes is formed. -/
theorem generatedEmbeddingRelations_not_inverse {τ : CaseSort natSignature.Base}
    {e : Nat → Term signature} (he : ∀ n, IsValue natSignature τ (e n))
    (hinj : ∀ m n, e m = e n → m = n) (A : CaseSort genSignature.Base)
    (f : NatHom τ (liftGenSort natSignature A)) (g : NatHom (liftGenSort natSignature A) τ) :
    ¬ ((∀ x z, (∃ y, NatHom.rel f x y ∧ NatHom.rel g y z) ↔
          x = z ∧ IsValue natSignature τ x) ∧
        ∀ y w, (∃ x, NatHom.rel g y x ∧ NatHom.rel f x w) ↔
          y = w ∧ IsValue natSignature (liftGenSort natSignature A) y) := by
  rintro ⟨h, -⟩
  have hf := NatHom.isPMFunction_rel f
  have hg := NatHom.isPMFunction_rel g
  refine generatedEmbeddingPigeonhole (generatedEmbeddingFiniteSort_liftGenSort natSignature A)
    (fun n => ?_) (fun y hy => hg.total hy)
    (fun x y z hxy hyz => ((h x z).mp ⟨y, hxy, hyz⟩).1) hinj
  obtain ⟨y, hy⟩ := hf.total (he n)
  exact ⟨y, hy, (hf.isValue hy).2⟩

/-- **`generatedEmbeddingNoInverseRelations`, proved** (generated; ledger G3.PM, given S0.* and
S3.N; the review of #542, 6171532939, item 6: "finite values for lifted sorts, injective numerals
into N"): `generatedEmbeddingRelations_not_inverse` at `N`, whose numerals are closed values
(`isValue_numeral`), pairwise distinct (`numeral_injective`). Equalities of relations between
closed terms; no `HMGU`. -/
theorem generatedEmbeddingNoInverseRelations_holds : generatedEmbeddingNoInverseRelations :=
  fun A f g => generatedEmbeddingRelations_not_inverse isValue_numeral
    (fun _ _ h => numeral_injective h) A f g

/-! ## In the category at N, under `HMGU` -/

/-- **An isomorphism of the category at N has an inverse class, and the relations of the two
compose to the two diagonals** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N; the
review of #542, 6171532939, item 6: "by rel_id/rel_comp"): an isomorphism `θ : X → Y` of
`natCaseArrowCategory hMGU` has a class `g : Y → X` with `NatHom.comp hMGU θ g = NatHom.id X` and
`NatHom.comp hMGU g θ = NatHom.id Y`, the category's composition and identities being those by
definition; the relation of a composite is the relational composite (`NatHom.rel_comp`), and the
identity's is the diagonal of the closed values (`NatHom.rel_id`). From two equalities of
`≃_c`-classes to two equalities of relations between closed terms. `HMGU` is the existence of the
composites of the classes, which `IsIso` mentions. -/
theorem generatedEmbeddingRelations_of_isIso (hMGU : HMGU) {X Y : CaseSort natSignature.Base}
    {θ : NatHom X Y} (hθ : (natCaseArrowCategory hMGU).IsIso θ) :
    ∃ g : NatHom Y X,
      (∀ x z, (∃ y, NatHom.rel θ x y ∧ NatHom.rel g y z) ↔
        x = z ∧ IsValue natSignature X x) ∧
      ∀ y w, (∃ x, NatHom.rel g y x ∧ NatHom.rel θ x w) ↔ y = w ∧ IsValue natSignature Y y := by
  obtain ⟨g, h₁, h₂⟩ := hθ
  have h₁' : NatHom.comp hMGU g θ = NatHom.id Y := h₁
  have h₂' : NatHom.comp hMGU θ g = NatHom.id X := h₂
  refine ⟨g, fun x z => ?_, fun y w => ?_⟩
  · rw [← NatHom.rel_comp hMGU θ g x z, h₂']
    exact NatHom.rel_id X x z
  · rw [← NatHom.rel_comp hMGU g θ y w, h₁']
    exact NatHom.rel_id Y y w

/-- **`generatedEmbeddingBaseSortsNotIsomorphic`, proved** (generated; ledger G3.PM, given S0.*,
S1.wire, L.hMGU and S3.N; the review of #542, 6171532939, item 6), for a sort `τ` of N's signature
in which a base sort occurs and a generated type `A`: `τ` has an injective sequence of closed
values (`generatedEmbeddingInjectiveValues`), so
1. no two classes between `τ` and `liftGenSort natSignature A` have relations that compose to the
   two diagonals (`generatedEmbeddingRelations_not_inverse`), with no `HMGU`;
2. under `HMGU`, an isomorphism between the two, either way, would give two such classes
   (`generatedEmbeddingRelations_of_isIso`).

Clause 1 is on relations between closed terms, clause 2 on `≃_c`-classes. `HMGU` enters clause 2
only. -/
theorem generatedEmbeddingBaseSortsNotIsomorphic_holds :
    generatedEmbeddingBaseSortsNotIsomorphic := by
  intro τ hτ A
  obtain ⟨e, he, hinj⟩ := generatedEmbeddingInjectiveValues τ hτ
  refine ⟨fun f g => generatedEmbeddingRelations_not_inverse he hinj A f g,
    fun hMGU => ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩⟩
  · obtain ⟨g, h⟩ := generatedEmbeddingRelations_of_isIso hMGU hθ
    exact generatedEmbeddingRelations_not_inverse he hinj A θ g h
  · obtain ⟨g, h₁, h₂⟩ := generatedEmbeddingRelations_of_isIso hMGU hθ
    exact generatedEmbeddingRelations_not_inverse he hinj A g θ ⟨h₂, h₁⟩

/-- **`generatedEmbeddingNatNotIsomorphic`, proved** (generated; ledger G3.PM, given S0.*, S1.wire,
L.hMGU and S3.N; the review of #542, 6171532939, item 6: "Formalize this short
nonessential-surjectivity theorem"): the second clause of
`generatedEmbeddingBaseSortsNotIsomorphic_holds` at `N`, a base sort
(`unliftGenSort natSignature sortNat = none`, by definition). On `≃_c`-classes, under `HMGU`. -/
theorem generatedEmbeddingNatNotIsomorphic_holds : generatedEmbeddingNatNotIsomorphic :=
  fun hMGU A => (generatedEmbeddingBaseSortsNotIsomorphic_holds sortNat rfl A).2 hMGU

/-- **`generatedEmbeddingNotEssentiallySurjective`, proved** (generated; ledger G3.PM, given S0.*,
S1.wire, L.hMGU and S3.N; the review of #542, 6171532939, item 8 (iii): "bundle the
nonessential-surjectivity proof"): the object is `sortNat`. The indices of
`arrowQuotientGeneratedTransfer hMGU` are the generated types and its `b x` is
`liftGenSort natSignature x`, by definition, so `sortNat` is isomorphic to no `b x`
(`generatedEmbeddingNatNotIsomorphic_holds`); and were every object to receive an isomorphism from
some `b x`, `sortNat` would. On `≃_c`-classes, under `HMGU`, which the transfer's two categories
take. No equivalence of categories is stated. -/
theorem generatedEmbeddingNotEssentiallySurjective_holds :
    generatedEmbeddingNotEssentiallySurjective := by
  intro hMGU
  have h := generatedEmbeddingNatNotIsomorphic_holds hMGU
  refine ⟨⟨sortNat, fun x => ⟨(h x).2, (h x).1⟩⟩, fun hes => ?_⟩
  obtain ⟨x, θ, hθ⟩ := hes sortNat
  exact (h x).2 θ hθ

end TranscendentalSyntax.MLL.CaseTyped.Naturals
