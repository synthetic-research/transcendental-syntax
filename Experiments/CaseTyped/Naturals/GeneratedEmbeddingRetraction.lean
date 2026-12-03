import Experiments.CaseTyped.Naturals.Conservativity
import Experiments.CaseTyped.Naturals.GeneratedEmbedding

/-!
# R_c⁺ with N: no arrow from `N` into the embedding's image has a retraction, stated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module states, for review before any proof, what the
review of #547 asks of the embedding of the generated types' category in the category at N
(review 6173651145, item 2: "The proof uses only the first diagonal, so expose the stronger
no-retraction lemma and categorical corollary later (nonblocking)"). Statement first: this module
holds every target as a `def … : Prop`, **with no proof**, and nothing here is a hypothesis of a
definition of an existing module. The statements were committed before any proof; the three
targets are now proved, each in full, in `CaseTyped.Naturals.GeneratedEmbeddingRetractionProofs`.

**What it states.** Each is a target, proved there as `X_holds`. Every name is in the namespace
`PMCuts`, as the brief of this wave asks of every new name.
1. `PMCuts.generatedEmbeddingNoRetractionRelations`, on relations, with no `HMGU`: for every sort
   `τ` of N's signature in which a base sort occurs (`N` among them) and every generated type `A`,
   no class `f : τ → liftGenSort natSignature A` has a class `g` back whose relation, composed
   after `f`'s, is the diagonal of the closed values of `τ`. The first diagonal alone: nothing is
   asked of the composite the other way round.
2. `PMCuts.generatedEmbeddingNoRetraction`, in the category at N, under `HMGU`: for the same `τ`
   and `A`, no arrow `τ → liftGenSort natSignature A` of `natCaseArrowCategory hMGU` has a
   retraction, an arrow `r` back with `r ∘ θ = 1_τ`.
3. `PMCuts.generatedEmbeddingNotRetract`, the categorical corollary, for the bundled transfer,
   under `HMGU`: `N` is a retract of no object `b x` of `arrowQuotientGeneratedTransfer hMGU`, and
   of no object isomorphic to one.

**Why these are stronger than #547's.** #547's `generatedEmbeddingNoInverseRelations` asks both
diagonals, and `generatedEmbeddingNatNotIsomorphic` an isomorphism; its proof reads the diagonal at
the sort with the injective sequence only (`generatedEmbeddingRelations_not_inverse`, which
discards the second). An isomorphism `θ` has a retraction, its inverse, and an isomorphism the
other way round has one as its inverse's; so targets 1 and 2 give #547's targets, and target 3
gives that `N` is outside the embedding's essential image. The converse fails in general
categories, and nothing here says whether some arrow from a lifted sort to `N` has a section.

**Which category and which equality.**
- *Target 1, on relations*: an equality of relations between closed terms, written as an iff at
  every pair of terms, the composite as `NatHom.rel_comp` has it, through a middle term, and the
  diagonal as `NatHom.rel_id` has it, `x = z ∧ IsValue natSignature τ x`. It mentions no composite
  of classes and no execution, so no `HMGU`.
- *Targets 2 and 3, in the category at N*: `natCaseArrowCategory hMGU`, the owner's category at
  N's sort oracle, code and values (`CaseTyped.Naturals.Category`), whose arrows are the
  `≃_c`-classes of the case-defined arrows at the fixed typing and whose composition is by actual
  cuts, chosen through the existence that `HMGU` gives. `r ∘ θ = 1_τ` is an equality of
  `≃_c`-classes; `≃_c` is not the finer contextual equality of the contexts with pairing.
  `LocalisedStellar.CategoryData`'s `comp r θ` is `r ∘ θ`, which is `NatHom.comp hMGU θ r`.

**Where `HMGU` is.** It is a hypothesis of the existence of composites, so of the composition of
the category at N, and of nothing else: targets 2 and 3 take it, as that category does; target 1
takes none.

**Source contract.**
- The review of #547 (6173651145), item 2, quoted above; its item 6 and the review of #542
  (6171532939), items 6 and 8 (iii), for the targets that these strengthen.
- `CaseTyped.Naturals.GeneratedEmbeddingImageTargets`, ll. 113–116: "Target 1 states both
  diagonals … The hand argument reads the diagonal at `N` only; the statement with that diagonal
  alone is stronger, and is not stated"; and `CaseTyped.Naturals.GeneratedEmbeddingImage`,
  ll. 64–65 ("in particular not that `N` is no retract of a lifted sort, though the proof reads
  one diagonal only") and l. 285, where `generatedEmbeddingRelations_not_inverse` discards the
  second diagonal (`rintro ⟨h, -⟩`).
- IK's report, l. 26: "V_τ is the set of closed values. It is countably infinite iff τ contains
  N". Read-only in the Gate 0 notes (reports/IK-final-report.md).

**Reading choices, where the sources leave room.**
- *"A retraction of `θ : X → Y`" is an arrow `r : Y → X` with `r ∘ θ = 1_X`*, and "`X` is a
  retract of `Y`" is that some arrow `X → Y` has one. The usual readings; `CategoryData` has no
  such field, so they are written out.
- *"An object in the embedding's image" is an object `b x` of the bundled transfer*, a lifted
  generated type. Target 3 adds the objects isomorphic to one, the essential image, since #547's
  statement was about it.
- *Target 1 and 2 are stated at every sort in which a base sort occurs*, as #547's
  `generatedEmbeddingBaseSortsNotIsomorphic` is, `N` being one (`unliftGenSort` reads no
  generated type from it); target 3 at `N`, as #547's `generatedEmbeddingNotEssentiallySurjective`
  is.

**What is not claimed.**
- *Anything about arrows from a lifted sort to `N`*: whether one has a section, or `N` a section
  into a lifted sort, is not asked; nor anything about two sorts in which a base sort occurs.
- *An equivalence of categories, or an inverse functor*: none is stated.
- *Products, a terminal object or coproducts*, and no universal property; full faithfulness gives
  no universality against new objects, and nothing here relies on it.
- *A natural-number object, recursion, an internal empty type*, or anything about dependent or
  higher types, identity types or univalence; and no closure of C3 or B1.5.
- *That composites exist with no `HMGU`*: that is `CaseTyped.Naturals.PMCutsTargets`' question.
- *Any change* to Gate 0, a target, `EquivC`, `CaseArrow`, `CompositeExecution` or the statement
  of an existing theorem: every declaration here is new.

**Choice.** The three statements mention `NatHom.rel`, or `natCaseArrowCategory` and
`arrowQuotientGeneratedTransfer`, which use `Classical.choice`: the relation of a class through
Result S (D1-b), and the category through the chosen composite of its composition.

**Ledger** (plan §4). Scope: naturals. Targets (kind generated, lean proved: each is proved in
`CaseTyped.Naturals.GeneratedEmbeddingRetractionProofs`):
`PMCuts.generatedEmbeddingNoRetractionRelations` (G3.PM, given S0.* and S3.N);
`PMCuts.generatedEmbeddingNoRetraction` and `PMCuts.generatedEmbeddingNotRetract` (G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N). Supplied here: nothing. Generated here: nothing.

**Imports.** The two modules that #547's specification imports, whose declarations these
statements use: `CaseTyped.Naturals.GeneratedEmbedding`, for the bundled transfer
`arrowQuotientGeneratedTransfer`, and through it `CaseTyped.Naturals.Category` (`NatHom`,
`NatHom.rel`, `natCaseArrowCategory`), `CaseTyped.Naturals.Targets` (`liftGenSort`) and
`CaseTyped.Naturals.Sorts` (`sortNat`); `CaseTyped.Naturals.Conservativity`, for `unliftGenSort`.
#547's statements, which these strengthen, are in
`CaseTyped.Naturals.GeneratedEmbeddingImageTargets`, which the proofs import through
`CaseTyped.Naturals.GeneratedEmbeddingImage`; this module uses none of its declarations, so it
does not import it. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace PMCuts

/-! ## On relations, with no `HMGU` -/

/-- **The statement: no class from a sort with a base sort into a lifted generated type has a
class back whose relation composes with its own to the diagonal** (target, proved in
`CaseTyped.Naturals.GeneratedEmbeddingRetractionProofs`:
`PMCuts.generatedEmbeddingNoRetractionRelations_holds`; ledger G3.PM, given S0.* and S3.N; the
review of #547, 6173651145, item 2: "expose the stronger no-retraction lemma"): for every sort `τ`
of N's signature in which a base sort occurs (`unliftGenSort natSignature τ = none`; `N` is one),
every generated type `A`, every class `f : τ → liftGenSort natSignature A` and every class `g`
back, the relational composite of `f`'s relation then `g`'s is not the diagonal of the closed
values of `τ`.

An equality of relations between closed terms, refuted: the first diagonal alone, where #547's
`generatedEmbeddingNoInverseRelations` asks both. No `HMGU`: no composite of classes is formed. -/
def generatedEmbeddingNoRetractionRelations : Prop :=
  ∀ τ : CaseSort natSignature.Base, unliftGenSort natSignature τ = none →
    ∀ (A : CaseSort genSignature.Base) (f : NatHom τ (liftGenSort natSignature A))
      (g : NatHom (liftGenSort natSignature A) τ),
      ¬ ∀ x z, (∃ y, NatHom.rel f x y ∧ NatHom.rel g y z) ↔ x = z ∧ IsValue natSignature τ x

/-! ## In the category at N, under `HMGU` -/

/-- **The statement: no arrow from a sort with a base sort into a lifted generated type has a
retraction, in the category at N** (target, proved in
`CaseTyped.Naturals.GeneratedEmbeddingRetractionProofs`:
`PMCuts.generatedEmbeddingNoRetraction_holds`; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N;
the review of #547, 6173651145, item 2): with principal unifiers, which the composition of
`natCaseArrowCategory hMGU` takes, for every sort `τ` of N's signature in which a base sort occurs,
every generated type `A` and every arrow `θ : τ → liftGenSort natSignature A`, no arrow `r` back
has `r ∘ θ = 1_τ`.

An equality of `≃_c`-classes, refuted. `HMGU` is the existence of the composite `r ∘ θ`; nothing
else of it is used. -/
def generatedEmbeddingNoRetraction : Prop :=
  ∀ (hMGU : HMGU) (τ : CaseSort natSignature.Base), unliftGenSort natSignature τ = none →
    ∀ (A : CaseSort genSignature.Base)
      (θ : (natCaseArrowCategory hMGU).Hom τ (liftGenSort natSignature A)),
      ¬ ∃ r : (natCaseArrowCategory hMGU).Hom (liftGenSort natSignature A) τ,
        (natCaseArrowCategory hMGU).comp r θ = (natCaseArrowCategory hMGU).id τ

/-- **The statement: `N` is a retract of no object of the embedding's image, and of no object
isomorphic to one** (target, proved in `CaseTyped.Naturals.GeneratedEmbeddingRetractionProofs`:
`PMCuts.generatedEmbeddingNotRetract_holds`; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N;
the review of #547, 6173651145, item 2: "and categorical corollary"), for the bundled transfer
`arrowQuotientGeneratedTransfer hMGU`, whose indices are the generated types and whose objects in
the category at N are the `b x`:
1. *the image*: for every index `x`, no arrows `s : N → b x` and `r : b x → N` have
   `r ∘ s = 1_N`;
2. *the essential image*: for every object `Y` isomorphic to some `b x`, no arrows `s : N → Y` and
   `r : Y → N` have `r ∘ s = 1_N`.

Equalities of `≃_c`-classes, refuted. Since an isomorphism is a retraction, `N` is then
isomorphic to no `b x`, which is #547's `generatedEmbeddingNotEssentiallySurjective`'s first
clause. No equivalence of categories is stated anywhere, and no inverse functor. -/
def generatedEmbeddingNotRetract : Prop :=
  ∀ hMGU : HMGU,
    (∀ (x : (arrowQuotientGeneratedTransfer hMGU).I)
        (s : (natCaseArrowCategory hMGU).Hom sortNat ((arrowQuotientGeneratedTransfer hMGU).b x))
        (r : (natCaseArrowCategory hMGU).Hom ((arrowQuotientGeneratedTransfer hMGU).b x) sortNat),
        (natCaseArrowCategory hMGU).comp r s ≠ (natCaseArrowCategory hMGU).id sortNat) ∧
      ∀ (Y : (natCaseArrowCategory hMGU).Obj) (x : (arrowQuotientGeneratedTransfer hMGU).I)
        (θ : (natCaseArrowCategory hMGU).Hom ((arrowQuotientGeneratedTransfer hMGU).b x) Y),
        (natCaseArrowCategory hMGU).IsIso θ →
        ∀ (s : (natCaseArrowCategory hMGU).Hom sortNat Y)
          (r : (natCaseArrowCategory hMGU).Hom Y sortNat),
          (natCaseArrowCategory hMGU).comp r s ≠ (natCaseArrowCategory hMGU).id sortNat

end PMCuts

end TranscendentalSyntax.MLL.CaseTyped.Naturals
