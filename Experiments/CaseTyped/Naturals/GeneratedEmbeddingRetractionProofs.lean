import Experiments.CaseTyped.Naturals.GeneratedEmbeddingRetraction
import Experiments.CaseTyped.Naturals.GeneratedEmbeddingImage

/-!
# R_c⁺ with N: no arrow from `N` into the embedding's image has a retraction, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the three targets of
`CaseTyped.Naturals.GeneratedEmbeddingRetraction`, each in full, as the review of #547 asks
(6173651145, item 2: "The proof uses only the first diagonal, so expose the stronger no-retraction
lemma and categorical corollary later (nonblocking)").

**What it proves.**
- *The relational step, with the first diagonal alone* (`PMCuts.generatedEmbeddingRelations_no_
  retraction`): for a sort `τ` with an injective sequence of closed values and a generated type
  `A`, no class `f : τ → liftGenSort natSignature A` has a class `g` back whose relation composes
  after `f`'s to the diagonal of the closed values of `τ`. It is #547's pigeonhole step, read on
  that diagonal only.
- *On relations, with no `HMGU`* (`PMCuts.generatedEmbeddingNoRetractionRelations_holds`): at every
  sort in which a base sort occurs, which has such a sequence (#547's
  `generatedEmbeddingInjectiveValues`).
- *In the category at N, under `HMGU`* (`PMCuts.generatedEmbeddingNoRetraction_holds`): a
  retraction `r ∘ θ = 1_τ` of `natCaseArrowCategory hMGU` gives that diagonal on relations
  (`PMCuts.generatedEmbeddingRelations_of_retraction`, by `NatHom.rel_comp` and `NatHom.rel_id`).
- *The categorical corollary, under `HMGU`* (`PMCuts.generatedEmbeddingNotRetract_holds`): `N` is
  a retract of no object `b x` of the bundled transfer, and of no object isomorphic to one, a
  retraction through an isomorphism being one onto `b x` (`PMCuts.retraction_through_iso`, in any
  `LocalisedStellar.CategoryData`).
- *#547's statement follows* (`PMCuts.generatedEmbeddingNatNotIsomorphic_of_noRetraction`): the
  no-retraction target gives #547's `generatedEmbeddingNatNotIsomorphic`, an isomorphism, or the
  inverse of one, having a retraction. So the new statement is the stronger one, as the review
  says, and #547's proof is kept as it is.

**How the Lean proof follows the hand argument.** The relation of a class is a function of PM
(`NatHom.isPMFunction_rel`): `f`'s is total on the closed values of `τ`, with closed values of the
lifted sort as outputs, and `g`'s is total on those (`IsPMFunction.total`,
`IsPMFunction.isValue`). If the composite of the two is the diagonal of `τ`, then `g`'s relation
takes `f`'s outputs back to their inputs, and #547's pigeonhole step
(`generatedEmbeddingPigeonhole`) refutes it, the lifted sort having finitely many closed values
(`generatedEmbeddingFiniteSort_liftGenSort`) and `τ` an injective sequence of them. That is the
proof of `generatedEmbeddingRelations_not_inverse`, which never read the second diagonal.

**Source contract.** `CaseTyped.Naturals.GeneratedEmbeddingRetraction`'s: the review of #547
(6173651145), item 2; `CaseTyped.Naturals.GeneratedEmbeddingImage`, l. 285 (the first diagonal
read alone); IK report l. 26 (reports/IK-final-report.md, read-only in the Gate 0 notes).

**What is not claimed.** What the specification does not claim: nothing about arrows from a
lifted sort to `N` or sections, no equivalence of categories, no universal property, no
natural-number object, recursion or internal empty type, nothing about dependent or higher types,
identity types or univalence, no closure of C3 or B1.5, and not that composites exist with no
`HMGU`.

**Choices made here.**
- *Through the public lemmas of the category at N*, as #547's proofs read it: `NatHom` through
  `NatHom.isPMFunction_rel`, `NatHom.rel_comp` and `NatHom.rel_id`; one step reads the record
  `natCaseArrowCategory hMGU` by definition, that its `comp r θ` is `NatHom.comp hMGU θ r` and its
  `id` is `NatHom.id`, as #547's `generatedEmbeddingRelations_of_isIso` does.
- *The essential image through the category's laws*: a retraction onto `Y ≅ b x` gives one onto
  `b x` by `assoc`, `id_comp` and the isomorphism's equation, in `LocalisedStellar.CategoryData`,
  with nothing of the category at N but its record.

**Choice.** Every declaration here but `PMCuts.retraction_through_iso` uses `Classical.choice`,
through the category at N: `NatHom.rel` and `NatHom.isPMFunction_rel` (Result S, Lemma L's Ramsey
step, IC6), and the chosen composite of `NatHom.comp`. #547's pigeonhole step itself uses none,
and neither does `PMCuts.retraction_through_iso`, a lemma on category data.

**Ledger** (plan §4). Scope: naturals. Generated here: `PMCuts.generatedEmbeddingRelations_no_
retraction` and `PMCuts.generatedEmbeddingNoRetractionRelations_holds` (G3.PM, given S0.* and
S3.N); `PMCuts.generatedEmbeddingRelations_of_retraction`,
`PMCuts.generatedEmbeddingNoRetraction_holds`, `PMCuts.generatedEmbeddingNotRetract_holds` and
`PMCuts.generatedEmbeddingNatNotIsomorphic_of_noRetraction` (G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N). Support, proved: `PMCuts.retraction_through_iso` (no item: a lemma on
`LocalisedStellar.CategoryData`; a candidate to move there). The three targets of
`CaseTyped.Naturals.GeneratedEmbeddingRetraction` are proved here. Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.GeneratedEmbeddingRetraction`, for the statements;
`CaseTyped.Naturals.GeneratedEmbeddingImage`, for #547's pigeonhole step
(`generatedEmbeddingPigeonhole`), the lifted sorts' list of values
(`generatedEmbeddingFiniteSort_liftGenSort`) and the injective sequences
(`generatedEmbeddingInjectiveValues`), and through it `CaseTyped.Naturals.PMCategory`
(`IsPMFunction.total`, `IsPMFunction.isValue`) and `CaseTyped.Naturals.Category` (`NatHom.rel` and
its lemmas). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace PMCuts

/-! ## On relations, with no `HMGU` -/

/-- **No class from a sort with an injective sequence of closed values into a lifted generated
type has a class back whose relation composes after its own to the diagonal** (generated; ledger
G3.PM, given S0.* and S3.N; the review of #547, 6173651145, item 2: "The proof uses only the first
diagonal"): let `e` be an injective sequence of closed values of a sort `τ` of N's signature, `A`
a generated type, `f` a class `τ → liftGenSort natSignature A` and `g` a class back. Were the
composite of `f`'s relation then `g`'s the diagonal of the closed values of `τ`, `g`'s relation,
total on the closed values of the lifted sort (`IsPMFunction.total`), would take `f`'s outputs,
closed values of it (`IsPMFunction.isValue`), back to their inputs, against #547's pigeonhole step
(`generatedEmbeddingPigeonhole`): the lifted sort has finitely many closed values
(`generatedEmbeddingFiniteSort_liftGenSort`). An equality of relations between closed terms,
refuted; no `HMGU`. -/
theorem generatedEmbeddingRelations_no_retraction {τ : CaseSort natSignature.Base}
    {e : Nat → Term signature} (he : ∀ n, IsValue natSignature τ (e n))
    (hinj : ∀ m n, e m = e n → m = n) (A : CaseSort genSignature.Base)
    (f : NatHom τ (liftGenSort natSignature A)) (g : NatHom (liftGenSort natSignature A) τ) :
    ¬ ∀ x z, (∃ y, NatHom.rel f x y ∧ NatHom.rel g y z) ↔ x = z ∧ IsValue natSignature τ x := by
  intro h
  have hf := NatHom.isPMFunction_rel f
  have hg := NatHom.isPMFunction_rel g
  refine generatedEmbeddingPigeonhole (generatedEmbeddingFiniteSort_liftGenSort natSignature A)
    (fun n => ?_) (fun y hy => hg.total hy)
    (fun x y z hxy hyz => ((h x z).mp ⟨y, hxy, hyz⟩).1) hinj
  obtain ⟨y, hy⟩ := hf.total (he n)
  exact ⟨y, hy, (hf.isValue hy).2⟩

/-- **`PMCuts.generatedEmbeddingNoRetractionRelations`, proved** (generated; ledger G3.PM, given
S0.* and S3.N; the review of #547, 6173651145, item 2): a sort in which a base sort occurs has an
injective sequence of closed values (#547's `generatedEmbeddingInjectiveValues`), so
`PMCuts.generatedEmbeddingRelations_no_retraction` applies. On relations between closed terms; no
`HMGU`. -/
theorem generatedEmbeddingNoRetractionRelations_holds :
    generatedEmbeddingNoRetractionRelations := fun τ hτ A f g => by
  obtain ⟨e, he, hinj⟩ := generatedEmbeddingInjectiveValues τ hτ
  exact generatedEmbeddingRelations_no_retraction he hinj A f g

/-! ## In the category at N, under `HMGU` -/

/-- **A retraction in the category at N, read on relations** (generated; ledger G3.PM, given
S0.*, S1.wire, L.hMGU and S3.N; the review of #542, 6171532939, item 6: "by rel_id/rel_comp"): if
`r ∘ θ = 1_X` in `natCaseArrowCategory hMGU`, the composite of `θ`'s relation then `r`'s is the
diagonal of the closed values of `X`. The record's `comp r θ` is `NatHom.comp hMGU θ r` and its
`id X` is `NatHom.id X`, by definition; the relation of a composite is the relational composite
(`NatHom.rel_comp`), and the identity's is the diagonal (`NatHom.rel_id`). From an equality of
`≃_c`-classes to an equality of relations between closed terms. -/
theorem generatedEmbeddingRelations_of_retraction (hMGU : HMGU) {X Y : CaseSort natSignature.Base}
    {θ : NatHom X Y} {r : NatHom Y X}
    (h : (natCaseArrowCategory hMGU).comp (X := X) (Y := Y) (Z := X) r θ =
      (natCaseArrowCategory hMGU).id X) :
    ∀ x z, (∃ y, NatHom.rel θ x y ∧ NatHom.rel r y z) ↔ x = z ∧ IsValue natSignature X x := by
  have h' : NatHom.comp hMGU θ r = NatHom.id X := h
  intro x z
  rw [← NatHom.rel_comp hMGU θ r x z, h']
  exact NatHom.rel_id X x z

/-- **`PMCuts.generatedEmbeddingNoRetraction`, proved** (generated; ledger G3.PM, given S0.*,
S1.wire, L.hMGU and S3.N; the review of #547, 6173651145, item 2): a retraction of `θ` would give
the diagonal of `τ` on relations (`PMCuts.generatedEmbeddingRelations_of_retraction`), which
`PMCuts.generatedEmbeddingNoRetractionRelations_holds` refutes. On `≃_c`-classes, under `HMGU`. -/
theorem generatedEmbeddingNoRetraction_holds : generatedEmbeddingNoRetraction :=
  fun hMGU τ hτ A θ ⟨r, hr⟩ => generatedEmbeddingNoRetractionRelations_holds τ hτ A θ r
    (generatedEmbeddingRelations_of_retraction hMGU hr)

/-- **A retraction onto an object isomorphic to `B` is one onto `B`, in any category data**
(support; no ledger item): for `θ : B → Y` with `θ ∘ θ' = 1_Y`, and `r ∘ s = 1_X` through
`Y`, `(r ∘ θ) ∘ (θ' ∘ s) = 1_X`, by associativity and the left unit law. An equality of arrows of
`LocalisedStellar.CategoryData`, with nothing of the category at N. No choice. -/
theorem retraction_through_iso (𝒞 : LocalisedStellar.CategoryData) {X B Y : 𝒞.Obj}
    {θ : 𝒞.Hom B Y} {θ' : 𝒞.Hom Y B} (hθ : 𝒞.comp θ θ' = 𝒞.id Y) {s : 𝒞.Hom X Y}
    {r : 𝒞.Hom Y X} (hrs : 𝒞.comp r s = 𝒞.id X) :
    𝒞.comp (𝒞.comp r θ) (𝒞.comp θ' s) = 𝒞.id X := by
  rw [𝒞.assoc, ← 𝒞.assoc θ θ' s, hθ, 𝒞.id_comp, hrs]

/-- **`PMCuts.generatedEmbeddingNotRetract`, proved** (generated; ledger G3.PM, given S0.*,
S1.wire, L.hMGU and S3.N; the review of #547, 6173651145, item 2: "and categorical corollary"):
1. the indices of `arrowQuotientGeneratedTransfer hMGU` are the generated types and its `b x` is
   `liftGenSort natSignature x`, by definition, so `r ∘ s = 1_N` would be a retraction of `s`,
   against `PMCuts.generatedEmbeddingNoRetraction_holds` at `N`, a base sort;
2. for `θ : b x → Y` an isomorphism with inverse `θ'`, `r ∘ s = 1_N` gives
   `(r ∘ θ) ∘ (θ' ∘ s) = r ∘ (θ ∘ θ') ∘ s = r ∘ s = 1_N`, a retraction onto `b x`, against the
   first clause; by the record's associativity and unit law.
On `≃_c`-classes, under `HMGU`. -/
theorem generatedEmbeddingNotRetract_holds : generatedEmbeddingNotRetract := by
  intro hMGU
  have h₁ : ∀ (x : (arrowQuotientGeneratedTransfer hMGU).I)
      (s : (natCaseArrowCategory hMGU).Hom sortNat ((arrowQuotientGeneratedTransfer hMGU).b x))
      (r : (natCaseArrowCategory hMGU).Hom ((arrowQuotientGeneratedTransfer hMGU).b x) sortNat),
      (natCaseArrowCategory hMGU).comp r s ≠ (natCaseArrowCategory hMGU).id sortNat :=
    fun x s r hrs => generatedEmbeddingNoRetraction_holds hMGU sortNat rfl x s ⟨r, hrs⟩
  exact ⟨h₁, fun Y x θ ⟨θ', hθθ', _⟩ s r hrs =>
    h₁ x _ _ (retraction_through_iso (natCaseArrowCategory hMGU) hθθ' hrs)⟩

/-- **The no-retraction target gives #547's** (generated; ledger G3.PM, given S0.*, S1.wire,
L.hMGU and S3.N; the review of #547, 6173651145, item 2: "the stronger no-retraction lemma"):
`PMCuts.generatedEmbeddingNoRetraction` implies #547's `generatedEmbeddingNatNotIsomorphic`. An
isomorphism `θ : N → liftGenSort natSignature A` with inverse `θ'` has the retraction `θ'`; and
for an isomorphism `θ : liftGenSort natSignature A → N`, its inverse `θ'` has the retraction `θ`.
So the new statement is the stronger one; #547's theorems and proofs are not changed. -/
theorem generatedEmbeddingNatNotIsomorphic_of_noRetraction
    (h : generatedEmbeddingNoRetraction) : generatedEmbeddingNatNotIsomorphic := by
  intro hMGU A
  refine ⟨fun θ ⟨θ', _, h₂⟩ => h hMGU sortNat rfl A θ ⟨θ', h₂⟩, fun θ ⟨θ', h₁, _⟩ => ?_⟩
  exact h hMGU sortNat rfl A θ' ⟨θ, h₁⟩

end PMCuts

end TranscendentalSyntax.MLL.CaseTyped.Naturals
