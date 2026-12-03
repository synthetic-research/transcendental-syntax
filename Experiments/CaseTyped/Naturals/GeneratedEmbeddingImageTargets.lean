import Experiments.CaseTyped.Naturals.Conservativity
import Experiments.CaseTyped.Naturals.GeneratedEmbedding

/-!
# R_c⁺ with N: the image of the embedding of the generated types' category, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, what the
review of #542 asks of the embedding of the generated types' category of case-defined arrows up to
`≃_c` in the category at N (`CaseTyped.Naturals.GeneratedEmbedding`'s `arrowQuotientLift`, bundled
as `arrowQuotientGeneratedTransfer hMGU`), review 6171532939, item 6: "The hand argument using
cardinality is valid at N, since an isomorphism of these categories induces inverse typed total
functions on values, by rel_id/rel_comp and the case-arrow relation theorem. Formalize this short
nonessential-surjectivity theorem (finite values for lifted sorts, injective numerals into N)
rather than leave it implicit … Also distinguish 'finite types' as syntactic N-free sorts from the
assertion that all semantically finite objects have that form; at N the latter follows by
structural inhabitation and infinite-position injection"; and item 8 (iii): "bundle the
nonessential-surjectivity proof". Statement first: this module holds every target as a
`def … : Prop`, **with no proof**, and nothing here is a hypothesis of a definition of an existing
module. The statements were committed before any proof; the five targets are now proved, each in
full, in `CaseTyped.Naturals.GeneratedEmbeddingImage`.

**What it states.** Each is a target, proved in `CaseTyped.Naturals.GeneratedEmbeddingImage` as
`X_holds`.
1. `generatedEmbeddingNoInverseRelations`, on relations, with no `HMGU`: for every generated type
   `A` there are no two classes of case-defined arrows at N, one `N → liftGenSort natSignature A`
   and one back, whose relations compose to the diagonal of the closed values on each side.
2. `generatedEmbeddingNatNotIsomorphic`, in the category at N, under `HMGU`: `N` is isomorphic to
   no lifted generated type. No arrow between `sortNat` and a `liftGenSort natSignature A`, either
   way, is an isomorphism of `natCaseArrowCategory hMGU`.
3. `generatedEmbeddingNotEssentiallySurjective`, for the bundled transfer, under `HMGU`: some
   object of the category at N is isomorphic to no object `b x` of
   `arrowQuotientGeneratedTransfer hMGU`; so not every object of the category at N receives an
   isomorphism from some `b x`, which is what "essentially surjective" says, written out.
4. `generatedEmbeddingFiniteSorts`, on the sorts of N's signature and their closed values, with no
   arrow and no `HMGU`: a sort has finitely many closed values, that is, some list has every one
   of them, exactly when it is the lift of a generated type; the lifts are the sorts in which no
   base sort occurs (`unliftGenSort`); and a sort in which a base sort occurs has an injective
   sequence of closed values.
5. `generatedEmbeddingBaseSortsNotIsomorphic`, targets 1 and 2 at every sort in which a base sort
   occurs, in place of `N`: on relations with no `HMGU`, and in the category under `HMGU`.

**The two readings of "finite".** #542 reads "the finite types" of IK's sentence *syntactically*:
the sorts in which no base sort occurs, which are the lifts of the generated types
(`unliftGenSort`, in `CaseTyped.Naturals.Conservativity`). The *semantic* reading is: the sorts
with finitely many closed values, where "finitely many" is stated as a list that has every closed
value (the base's `FiniteSort`, by definition); P3's targets that speak of a finite type take it
as their hypothesis (`exactNaturalSorts`, `isomorphicNatSums`, `pmExponentials` and
`Fixtures.fixtureTFixFinite`, in `CaseTyped.Naturals.Targets`). Target 4 says that at N the two
readings give the same sorts. Wherever a statement or a comment of this module says "finite", it
says which reading. Targets 1, 2, 3 and 5 are about the syntactic one: the lifted sorts.

**The hand argument, the review's, which the proofs follow.** Suppose classes `f : N → T` and
`g : T → N` at N, `T` the lift of a generated type, whose relations compose to the two diagonals.
A class's relation is a function of PM (`NatHom.isPMFunction_rel`), so it is total on the closed
values of its source and its outputs are closed values of its target. Then `f`'s relation sends
the numerals to closed values of `T`, and injectively, since `g`'s relation takes them back. But
the numerals are pairwise distinct closed values of `N` (`numeral_injective`, `isValue_numeral`),
and `T` has finitely many: they are the generated type's (`isValue_liftGenSort_iff`), which
`genValues` lists. For target 4, by induction on the sort: `N` has the numerals, a sum has the
injections of a summand's values, and a product the pairs of a factor's values with a value of
the other factor, every sort of N's signature having a closed value.

**Which equality each clause states.**
- *Targets 1 and 5, on relations*: equalities of relations between closed terms, each written as
  an iff at every pair of terms. The diagonal of the closed values of a sort is written as
  `NatHom.rel_id` has it, `x = z ∧ IsValue natSignature τ x`, and a composite as
  `NatHom.rel_comp` has it, through a middle term.
- *Targets 2, 3 and 5, in the category*: `LocalisedStellar.CategoryData.IsIso`, two equalities of
  arrows of `natCaseArrowCategory hMGU`, which are equalities of `≃_c`-classes. `≃_c` is the
  equality of the classes; it is not the finer contextual equality of the contexts with pairing.
- *Target 4*: membership of terms in a list, an equality of sorts, an equality of
  `unliftGenSort`'s values, and equality of terms along a sequence.

**Where `HMGU` is.** It is a hypothesis of the existence of composites, so of the composition of
the category at N, and of nothing else. Targets 2 and 3, and the second clause of target 5, are
about that category, and take it. Target 1, target 4 and the first clause of target 5 take none:
they mention no composite.

**Source contract.**
- The review of #542 (6171532939), items 6 and 8 (iii), quoted above.
- `CaseTyped.Naturals.GeneratedEmbeddingTargets`' header, "What is not claimed": "no statement says
  whether the embedding is essentially surjective. By hand it is not: an isomorphism of the
  category at N gives, through the relations of its two classes, a bijection of the closed values,
  and `N` has infinitely many where a lifted sort has finitely many. That argument is not in
  Lean"; and its reading choice: "This reads "finite" syntactically. That every sort with finitely
  many closed values has that form is another assertion".
- IK's report, l. 26: "V_τ is the set of closed values. It is countably infinite iff τ contains
  N"; l. 120: "every type of M_c^N is inhabited"; §1.9, l. 445: "M_c^gen is the full subcategory
  of M_c^N on the finite types, with the same hom-sets, ≃_c and composition". Read-only in the
  Gate 0 notes (reports/IK-final-report.md).
- `CaseTyped.Naturals.Category`, for the classes at N and their relations (`NatHom.rel`,
  `NatHom.rel_id`, `NatHom.rel_comp`, `NatHom.isPMFunction_rel`), and
  `CaseTyped.Naturals.GeneratedEmbedding`, for the bundled transfer.

**Reading choices, where the sources leave room.**
- *"Isomorphic" is stated both ways.* An isomorphism `X → Y` has an inverse, an isomorphism
  `Y → X`, so one direction gives the other; targets 2, 3 and 5 state both, so that no reader has
  to turn an arrow around.
- *"Essentially surjective" is written out*, `LocalisedStellar.FullyFaithfulTransfer` having no
  such field: every object `Y` of the target receives an isomorphism from an object `b x`. Target
  3 states its negation, and beside it the stronger form with an object that is isomorphic to no
  `b x`.
- *"Finitely many" is a list that has every closed value*, as the base's `FiniteSort` is defined;
  the statement writes the list out. "Infinitely many" is stated positively, as a sequence of
  closed values that is injective, not as the negation of the first.
- *"A base sort occurs in `τ`" is `unliftGenSort natSignature τ = none`*, and "no base sort occurs"
  is `unliftGenSort natSignature τ = some A`, #542's reading; target 4's second clause says that
  the latter is `liftGenSort natSignature A = τ`.
- *N's signature has one base sort*, `N` (`NatBase`): target 4 is stated for every sort of the
  signature, and leaves none out.
- *Target 1 states both diagonals*, the two equations of an isomorphism read on relations. The
  hand argument reads the diagonal at `N` only; the statement with that diagonal alone is
  stronger, and is not stated: nothing is claimed here of the arrows from or to `N` beyond these
  targets.

**What is not claimed.**
- *An equivalence of categories, or an inverse functor*: none is stated. Target 3 says that the
  embedding is not essentially surjective; it does not compare the category at N with any other.
- *Anything about arrows from or to `N`* beyond targets 1, 2 and 5: no arrow is classified, and
  no statement is made of the sorts in which a base sort occurs among themselves. IK's
  `1 + N ≅ N`, `N × 2 ≅ N + N`, `N + N ≇ N` and `N × N ≇ N` are `foldIsIso`,
  `isomorphicNatSums` and `notIsomorphicNat` of `CaseTyped.Naturals.Targets`, on representatives
  (`IsoArrows`); they stay stated, and nothing here proves or restates them.
- *Products, a terminal object or coproducts*, at N or at the owner, and no universal property:
  `LocalisedStellar.FullyFaithfulTransfer`'s theorems on pullbacks and products take the indexed
  objects as their only test objects, and nothing here is about them.
- *A natural-number object, recursion*, or anything about dependent or higher types, identity
  types or univalence.
- *That composites exist with no `HMGU`.*
- *Any change* to Gate 0, a target, `EquivC`, `CaseArrow`, `CompositeExecution` or the statement
  of an existing theorem: every declaration here is new.

**Choice.** `generatedEmbeddingFiniteSorts` uses no `Classical.choice`. The other four statements
mention `NatHom.rel`, or `natCaseArrowCategory` and `arrowQuotientGeneratedTransfer`, which use
it: the relation of a class through Result S (D1-b), and the category through the chosen composite
of its composition.

**Ledger** (plan §4). Scope: naturals. Targets (kind generated, lean proved: each is proved in
`CaseTyped.Naturals.GeneratedEmbeddingImage`):
`generatedEmbeddingNoInverseRelations` and `generatedEmbeddingFiniteSorts` (G3.PM, given S0.* and
S3.N); `generatedEmbeddingNatNotIsomorphic`, `generatedEmbeddingNotEssentiallySurjective` and
`generatedEmbeddingBaseSortsNotIsomorphic` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N). Supplied
here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Naturals.GeneratedEmbedding`, for the bundled transfer
`arrowQuotientGeneratedTransfer`, which target 3 is about; it is a proof module, imported for that
definition. Through it `CaseTyped.Naturals.Category` (`NatHom`, `NatHom.rel`,
`natCaseArrowCategory`), `CaseTyped.Naturals.Targets` (`liftGenSort`) and
`CaseTyped.Naturals.Sorts` (N's signature, `sortNat`). `CaseTyped.Naturals.Conservativity`, for
`unliftGenSort`, which came through `CaseTyped.Naturals.GeneratedEmbedding` until the helpers'
consolidation. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## On relations, with no `HMGU` -/

/-- **The statement: no two classes between `N` and a lifted generated type have relations that
compose to the two diagonals** (target, proved in
`CaseTyped.Naturals.GeneratedEmbeddingImage`: `generatedEmbeddingNoInverseRelations_holds`;
ledger G3.PM, given S0.* and S3.N; the review of #542, 6171532939, item 6: "an isomorphism of
these categories induces inverse typed total functions on values, by rel_id/rel_comp and the
case-arrow relation theorem … finite values for lifted sorts, injective numerals into N"): for
every generated type `A`, every class `f` of case-defined arrows `N → liftGenSort natSignature A`
and every class `g` back, it is not the case that
- the relational composite of `f`'s relation with `g`'s is the diagonal of the closed values of
  `N`, and
- the relational composite of `g`'s relation with `f`'s is the diagonal of the closed values of
  `liftGenSort natSignature A`.

Equalities of relations between closed terms, the diagonals as `NatHom.rel_id` has them. No
`HMGU`: no composite of classes is formed, and no execution is mentioned. The lifted sorts are
the finite sorts in the syntactic reading. -/
def generatedEmbeddingNoInverseRelations : Prop :=
  ∀ (A : CaseSort genSignature.Base) (f : NatHom sortNat (liftGenSort natSignature A))
    (g : NatHom (liftGenSort natSignature A) sortNat),
    ¬ ((∀ x z, (∃ y, NatHom.rel f x y ∧ NatHom.rel g y z) ↔
          x = z ∧ IsValue natSignature sortNat x) ∧
        ∀ y w, (∃ x, NatHom.rel g y x ∧ NatHom.rel f x w) ↔
          y = w ∧ IsValue natSignature (liftGenSort natSignature A) y)

/-! ## In the category at N, under `HMGU` -/

/-- **The statement: `N` is isomorphic to no lifted generated type, in the category at N**
(target, proved in `CaseTyped.Naturals.GeneratedEmbeddingImage`:
`generatedEmbeddingNatNotIsomorphic_holds`; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N;
the review of #542, 6171532939, item 6: "Formalize this short nonessential-surjectivity theorem"):
with principal unifiers, which the composition of `natCaseArrowCategory hMGU` takes, and for every
generated type `A`,
- no arrow `sortNat → liftGenSort natSignature A` is an isomorphism, and
- no arrow `liftGenSort natSignature A → sortNat` is.

`LocalisedStellar.CategoryData.IsIso` is a two-sided inverse: two equalities of arrows of the
category, that is, of `≃_c`-classes. `HMGU` is the existence of the composites that those
equalities mention. -/
def generatedEmbeddingNatNotIsomorphic : Prop :=
  ∀ (hMGU : HMGU) (A : CaseSort genSignature.Base),
    (∀ θ : (natCaseArrowCategory hMGU).Hom sortNat (liftGenSort natSignature A),
      ¬ (natCaseArrowCategory hMGU).IsIso θ) ∧
    ∀ θ : (natCaseArrowCategory hMGU).Hom (liftGenSort natSignature A) sortNat,
      ¬ (natCaseArrowCategory hMGU).IsIso θ

/-- **The statement: the embedding of the generated types' category in the category at N is not
essentially surjective** (target, proved in `CaseTyped.Naturals.GeneratedEmbeddingImage`:
`generatedEmbeddingNotEssentiallySurjective_holds`; ledger G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N; the review of #542, 6171532939, item 8 (iii): "bundle the nonessential-surjectivity proof"),
for the bundled transfer `arrowQuotientGeneratedTransfer hMGU`, whose indices are the generated
types and whose objects in the category at N are the `b x`:
1. *an object outside the essential image*: some object `Y` of `natCaseArrowCategory hMGU` is
   isomorphic to no `b x`: no arrow `b x → Y` is an isomorphism, and no arrow `Y → b x` is;
2. *not essentially surjective*: it is not the case that every object `Y` of
   `natCaseArrowCategory hMGU` receives an isomorphism from some `b x`. That is "essentially
   surjective", written out: `LocalisedStellar.FullyFaithfulTransfer` has no such field.

So the transfer, full and faithful on the generated types, is no equivalence onto the category at
N; no equivalence of categories is stated anywhere, and no inverse functor. -/
def generatedEmbeddingNotEssentiallySurjective : Prop :=
  ∀ hMGU : HMGU,
    (∃ Y : (natCaseArrowCategory hMGU).Obj,
      ∀ x : (arrowQuotientGeneratedTransfer hMGU).I,
        (∀ θ : (natCaseArrowCategory hMGU).Hom ((arrowQuotientGeneratedTransfer hMGU).b x) Y,
          ¬ (natCaseArrowCategory hMGU).IsIso θ) ∧
        ∀ θ : (natCaseArrowCategory hMGU).Hom Y ((arrowQuotientGeneratedTransfer hMGU).b x),
          ¬ (natCaseArrowCategory hMGU).IsIso θ) ∧
    ¬ ∀ Y : (natCaseArrowCategory hMGU).Obj,
      ∃ (x : (arrowQuotientGeneratedTransfer hMGU).I)
        (θ : (natCaseArrowCategory hMGU).Hom ((arrowQuotientGeneratedTransfer hMGU).b x) Y),
        (natCaseArrowCategory hMGU).IsIso θ

/-! ## "Finite", semantically, at N -/

/-- **The statement: at N, the sorts with finitely many closed values are the lifts of the
generated types** (target, proved in `CaseTyped.Naturals.GeneratedEmbeddingImage`:
`generatedEmbeddingFiniteSorts_holds`; ledger G3.PM, given S0.* and S3.N; IK report l. 26: "V_τ is
the set of closed values. It is countably infinite iff τ contains N"; the review of #542,
6171532939, item 6: "distinguish 'finite types' as syntactic N-free sorts from the assertion that
all semantically finite objects have that form; at N the latter follows by structural inhabitation
and infinite-position injection"), for every sort `τ` of N's signature, whose one base sort is
`N`:
1. *the semantic reading is the syntactic one*: some list has every closed value of `τ` exactly
   when `τ` is the lift of a generated type;
2. *the syntactic reading*: `τ` is the lift of `A` exactly when `unliftGenSort` reads `A` back
   from it, which it does when no base sort occurs in `τ`;
3. *infinitely many, otherwise*: if a base sort occurs in `τ`, some sequence of closed values of
   `τ` is injective.

"Finitely many" is the list of clause 1, the base's `FiniteSort natSignature τ` written out;
"infinitely many" is the sequence of clause 3. About sorts and closed terms only: no arrow, no
class, no execution and no `HMGU`. -/
def generatedEmbeddingFiniteSorts : Prop :=
  ∀ τ : CaseSort natSignature.Base,
    ((∃ l : List (Term signature), ∀ v, IsValue natSignature τ v → v ∈ l) ↔
        ∃ A : CaseSort genSignature.Base, liftGenSort natSignature A = τ) ∧
      (∀ A : CaseSort genSignature.Base,
        liftGenSort natSignature A = τ ↔ unliftGenSort natSignature τ = some A) ∧
      (unliftGenSort natSignature τ = none →
        ∃ e : Nat → Term signature, (∀ n, IsValue natSignature τ (e n)) ∧
          ∀ m n, e m = e n → m = n)

/-! ## At every sort in which a base sort occurs -/

/-- **The statement: a sort in which a base sort occurs is isomorphic to no lifted generated
type** (target, proved in `CaseTyped.Naturals.GeneratedEmbeddingImage`:
`generatedEmbeddingBaseSortsNotIsomorphic_holds`; ledger G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N; the review of #542, 6171532939, item 6), `generatedEmbeddingNoInverseRelations` and
`generatedEmbeddingNatNotIsomorphic` with any such sort in place of `N`: for every sort `τ` of N's
signature in which a base sort occurs (`unliftGenSort natSignature τ = none`) and every generated
type `A`,
1. *on relations, with no `HMGU`*: no two classes, `τ → liftGenSort natSignature A` and back,
   have relations that compose to the diagonal of the closed values on each side;
2. *in the category, under `HMGU`*: no arrow of `natCaseArrowCategory hMGU` between `τ` and
   `liftGenSort natSignature A`, either way, is an isomorphism.

So an object of the category at N that is isomorphic to a lifted generated type is one: the
lifted sorts, the finite sorts in the syntactic reading, are closed under isomorphism there.
Clause 1 is an equality of relations between closed terms, clause 2 of `≃_c`-classes. Nothing is
said of two sorts in which a base sort occurs. -/
def generatedEmbeddingBaseSortsNotIsomorphic : Prop :=
  ∀ τ : CaseSort natSignature.Base, unliftGenSort natSignature τ = none →
    ∀ A : CaseSort genSignature.Base,
      (∀ (f : NatHom τ (liftGenSort natSignature A)) (g : NatHom (liftGenSort natSignature A) τ),
        ¬ ((∀ x z, (∃ y, NatHom.rel f x y ∧ NatHom.rel g y z) ↔
              x = z ∧ IsValue natSignature τ x) ∧
            ∀ y w, (∃ x, NatHom.rel g y x ∧ NatHom.rel f x w) ↔
              y = w ∧ IsValue natSignature (liftGenSort natSignature A) y)) ∧
      ∀ hMGU : HMGU,
        (∀ θ : (natCaseArrowCategory hMGU).Hom τ (liftGenSort natSignature A),
          ¬ (natCaseArrowCategory hMGU).IsIso θ) ∧
        ∀ θ : (natCaseArrowCategory hMGU).Hom (liftGenSort natSignature A) τ,
          ¬ (natCaseArrowCategory hMGU).IsIso θ

end TranscendentalSyntax.MLL.CaseTyped.Naturals
