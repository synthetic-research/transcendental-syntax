import Experiments.CaseTyped.Naturals.PMCategoryTargets
import Experiments.CaseTyped.Naturals.PMUnification

/-!
# R_c⁺ with N: the category of PM, and `NatHom` against `PMHom`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the five targets of
`CaseTyped.Naturals.PMCategoryTargets`, each in full, the first step of P3's fifth proof wave (the
review of #531, 6165264900, items 6 and 8): PM is a category on its own homs, with no hypothesis,
and #531's comparison of `M_c^N` with PM is a fully faithful functor to it that is the identity on
objects.

**What it proves.**
- *The functions of PM relate closed values, and are total* (`IsPMFunction.isValue`,
  `IsPMFunction.total`): read on a presentation.
- *The identity* (`pmIdentity_holds`): equality on the values of `A` is the function of PM
  presented by the one cell `x ↦ x`, `x` a variable of sort `A`.
- *The direct closure* (`pmComposition_holds`): the relational composite of two functions of PM is
  one. Its presentation is the composite of the two presentations
  (`CaseTyped.Naturals.PMUnification`'s `pmCompPresentation`): linear guards, pairwise
  non-unifiable, with the composite relation, so exhaustive, both functions being total. **No
  `HMGU`, no cut, no execution and no choice.**
- *The closure through actual cuts* (`pmCompositionByCuts_holds`): with `HMGU`, two functions of
  PM are the relations of two classes of case-defined arrows (#531's
  `NatHom.exists_rel_of_isPMFunction`), the composite of the two classes by execution has the
  relational composite as its relation (`NatHom.rel_comp`, Lemma A), and that relation is a
  function of PM (`NatHom.isPMFunction_rel`).
- *The laws* (`pmLaws_holds`): the two unit laws on the functions of PM and associativity, as
  equalities of relations.
- *The category of PM* (`pmCategory`): `pmCategoryOf` at the three proofs, a
  `LocalisedStellar.CategoryData` with the types of N's signature as objects; **its composition
  takes no hypothesis.** The category that the closure through cuts gives under `HMGU` is the same
  one (`pmCategoryOf_byCuts`): a hom is a relation with a proof.
- *`NatHom` against `PMHom`* (`natHomPMComparison_holds`): the map `NatHom.toPMHom` is injective
  (`NatHom.toPMHom_injective`, Result S) and surjective (`NatHom.toPMHom_surjective`, K2's
  `PM ⊆ image`); it sends the identity class to the identity of PM (`NatHom.toPMHom_id`) and,
  with `HMGU`, the composite of two classes to the composite in PM (`NatHom.toPMHom_comp`).
- *#531's lemma, as an iff* (`NatHom.exists_rel_iff`): some class of case-defined arrows `A → B`
  has the relation `R` exactly when `R` is a function of `PM(A, B)`.
- *The comparison, bundled* (`natPMTransfer`): a `LocalisedStellar.FullyFaithfulTransfer` from
  #531's `natCaseArrowCategory hMGU` to `pmCategory`, with the types as its indices and the
  identity on objects.

**What the direct closure needs**, said exactly (the brief of this wave asks it): a most general
unifier of a typed term, the output of a cell of the first function, with a linear typed pattern,
a guard of the second, the two sharing no variable; it is proved in
`CaseTyped.Naturals.PMUnification` by recursion on the pattern (`pmUnified_of_linear`), with the
invariant that it keeps linear tuples linear, so that the composite's guards are linear. It needs
neither the split lemma, nor Lemma L, nor #531's linearisation, nor excluded middle: the
composite's guards are linear by construction, and no repeated variable has to be expanded.

**Source contract.** The review of #531 (6165264900), item 6 ("define PMHom A B as the subtype of
relations satisfying IsPMFunction, give identity and relational composition with closure (under
HMGU via actual cuts, or separately via finite pattern composition), and bundle NatHom ≃ PMHom
with identity/composition … Do not call the comparison full into Set: the addition obstruction
proves precisely the contrary") and item 8 ("P0 bundle PM comparison and explicitly prove
closure"). IK report l. 1 ("PM, the category of maps definable by finite pattern matching"),
ll. 78–79 (K2 and PM), §1.5, ll. 299–304 (Theorem K2) and l. 307 ("Not full in Set: parity, 2n,
⌊n/2⌋ and m + n are missing"); VIK report l. 18. Read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/VIK-final-report.md). #531's comparison on the hom-types
(`CaseTyped.Naturals.Category`), and `LocalisedStellar.CategoryData`'s `FullyFaithfulTransfer`.

**What is not claimed.**
- *That the comparison is full into sets.* `NatHom.toPMHom` is onto `PMHom A B`, the functions of
  `PM(A, B)`, and those are not all the functions `V_A → V_B`: addition's graph is no function of
  `PM(N × N, N)` (`CaseTyped.Naturals.PMCalibration`'s `not_isPMFunction_additionGraph`), so it
  is no hom of PM and the relation of no class (`addition_no_member` excludes every member);
  nor are parity, doubling and halving (`Fixtures.fixtureNotPM_holds`). `pmCategory` is not the
  category of sets on the sets of values.
- *An equivalence of categories as one bundled statement, or an inverse functor*: the transfer is
  fully faithful and the identity on objects, which is IK's `M_c^N ≅ PM` in the sense of
  `FullyFaithfulTransfer`; the base has no notion of an isomorphism of categories.
- *That `M_c^N` is a category with no hypothesis*: `natCaseArrowCategory` and `NatHom.comp` take
  `HMGU`, and so do `NatHom.toPMHom_comp` and `natPMTransfer`. Only PM's own composition takes
  none. That the execution of a cut of two case-defined arrows exists with no `HMGU` is not
  derived from the direct closure here. "No hypothesis" is about PM's own composition: the types
  of N's signature, the linear patterns and the regime stay supplied.
- *Universal properties in PM*: products, coproducts, a terminal object, exponentials
  (`pmExponentials`, `pmEvaluationMisses`), a natural-number object, formation, recursion.
- *An embedding of the generated types' category*, or one quotient owner over a sort signature:
  they are `CaseTyped.Naturals.GeneratedEmbedding`'s and `CaseTyped.ArrowQuotient`'s.

**Choices made here.**
- *The presentation of the identity is one generic cell*, the base's generic point
  (`genericCtx`), not a table over the values of `A`.
- *`pmCategory` is `pmCategoryOf` at the direct closure*, so that PM is not defined by transport
  from `NatHom`; the closure through cuts is proved beside it, and gives the same record.
- *The transfer's indices are the types*, and both object maps are the identity.

**Choice.** `IsPMFunction.isValue`, `IsPMFunction.total`, `pmIdentity_holds`,
`pmComposition_holds`, `pmLaws_holds` and `pmCategory` use no `Classical.choice`: they rest on
`propext` and `Quot.sound` alone. `pmCompositionByCuts_holds`, `pmCategoryOf_byCuts`,
`NatHom.toPMHom_injective`, `NatHom.toPMHom_surjective`, `NatHom.exists_rel_iff`,
`NatHom.toPMHom_id`, `NatHom.toPMHom_comp`, `natHomPMComparison_holds` and `natPMTransfer` use it
through #531's classes: `NatHom.isPMFunction_rel` (Lemma L's Ramsey step, IC6), Result S (D1-b),
and the chosen composite of `NatHom.comp`.

**Ledger** (plan §4). Scope: naturals. Generated here: `pmIdentity_holds`, `pmComposition_holds`
and `pmLaws_holds` (G3.PM, given S0.* and S3.N); `pmCompositionByCuts_holds`,
`NatHom.toPMHom_comp` and `natHomPMComparison_holds` (G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N); `NatHom.toPMHom_injective`, `NatHom.toPMHom_surjective`, `NatHom.exists_rel_iff` and
`NatHom.toPMHom_id` (G3.PM, given S0.* and S3.N). Support, proved: `IsPMFunction.isValue` and
`IsPMFunction.total` (G3.PM), `pmCategoryOf_byCuts` (G3.PM, given L.hMGU). Support, data:
`pmCategory` (G3.PM) and `natPMTransfer` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N). The five
targets of `CaseTyped.Naturals.PMCategoryTargets` (G3.PM) are proved here.

**Imports.** `CaseTyped.Naturals.PMCategoryTargets`, for the statements, `PMHom` and the map; and
through it `CaseTyped.Naturals.Category` (#531's classes and their comparison),
`CaseTyped.Naturals.Instances` (`natSortInhabited`) and `CaseTyped.Exactness` (the generic point).
`CaseTyped.Naturals.PMUnification`, for the composite of two presentations
(`pmCompPresentation`). No calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

variable {A B C : CaseSort natSignature.Base}

/-! ## The functions of PM relate closed values, and are total -/

/-- **A function of `PM(A, B)` relates closed values of `A` to closed values of `B`** (support;
ledger G3.PM): a pair of the relation is an instance of a cell's guard and output under a closed
sorted substitution. No choice. -/
theorem IsPMFunction.isValue {R : Term signature → Term signature → Prop}
    (hR : IsPMFunction A B R) {x y : Term signature} (h : R x y) :
    IsValue natSignature A x ∧ IsValue natSignature B y := by
  obtain ⟨cells, hcells, -, -, hrel⟩ := hR
  obtain ⟨c, hc, σ, hσ, rfl, rfl⟩ := (hrel x y).mp h
  exact ⟨isValue_subst_of_closedSorted hσ (hcells c hc).1,
    isValue_subst_of_closedSorted hσ (hcells c hc).2.2.1⟩

/-- **A function of `PM(A, B)` is total on the closed values of `A`** (support; ledger G3.PM): its
guards are exhaustive. No choice. -/
theorem IsPMFunction.total {R : Term signature → Term signature → Prop}
    (hR : IsPMFunction A B R) {x : Term signature} (hx : IsValue natSignature A x) :
    ∃ y, R x y := by
  obtain ⟨cells, -, -, hex, hrel⟩ := hR
  obtain ⟨g, hg, σ, hσ, rfl⟩ := hex x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  exact ⟨_, (hrel _ _).mpr ⟨c, hc, σ, hσ, rfl, rfl⟩⟩

/-! ## The identity, the closure and the laws -/

/-- **`pmIdentity`, proved** (generated; ledger G3.PM, given S0.* and S3.N; the review of #531,
6165264900, item 6): equality on the closed values of `A` is the function of `PM(A, A)` presented
by the one cell `x ↦ x`, `x` a variable of sort `A` (the base's generic point): its guard is
linear, has every value of `A` as an instance, and its instances are the pairs `(v, v)`. No value
of `A` is listed. No choice. -/
theorem pmIdentity_holds : pmIdentity := fun A => by
  have hinh := natSortInhabited A
  refine ⟨[(genericCtx A, .var 0, .var 0)], fun c hc => ?_, List.pairwise_singleton _ _,
    fun v hv => ?_, fun x y => ?_⟩
  · rw [List.mem_singleton.mp hc]
    exact ⟨inT_genericPoint hinh, List.pairwise_singleton _ _, inT_genericPoint hinh,
      fun _ h => h⟩
  · exact ⟨_, List.mem_singleton_self _, (instanceSet_genericPoint_iff hinh v).mpr hv⟩
  · constructor
    · rintro ⟨rfl, hx⟩
      obtain ⟨σ, hσ, e⟩ := (instanceSet_genericPoint_iff hinh x).mpr hx
      exact ⟨_, List.mem_singleton_self _, σ, hσ, e, e⟩
    · rintro ⟨c, hc, σ, hσ, hx, hy⟩
      obtain rfl := List.mem_singleton.mp hc
      subst hx hy
      exact ⟨rfl, (instanceSet_genericPoint_iff hinh _).mp ⟨σ, hσ, rfl⟩⟩

/-- **`pmComposition`, proved: PM is closed under relational composition, with no `HMGU`**
(generated; ledger G3.PM, given S0.* and S3.N; the review of #531, 6165264900, item 6: "Prefer
proving direct PM closure separately if feasible so the comparison does not define PM by transport
from NatHom"; IK report l. 312): for a function `R` of `PM(A, B)` and a function `R'` of
`PM(B, C)`, the composite of their two presentations (`pmCompPresentation`) is a list of cells
with guards in `T_A`, linear and pairwise non-unifiable, outputs in `T_C` over their guards'
variables, and the relational composite as its relation; its guards are exhaustive because `R` is
total and takes values of `A` to values of `B`, on which `R'` is total. What the proof needs is
the principal unifier of a cell's output with a linear guard (`pmUnified_of_linear`); it uses
neither the split lemma, nor Lemma L, nor #531's linearisation, no cut and no execution. No
choice. -/
theorem pmComposition_holds : pmComposition := by
  intro A B C R R' hR hR'
  obtain ⟨cells, hcells, hdis, -, hrel⟩ := id hR
  obtain ⟨cells', hcells', hdis', -, hrel'⟩ := id hR'
  obtain ⟨cells'', h₁, h₂, h₃⟩ := pmCompPresentation hcells hdis hcells' hdis'
  have hcomp : ∀ x z, pmCompRel R R' x z ↔ CellRel natSignature cells'' x z := fun x z => by
    rw [← h₃]
    exact ⟨fun ⟨y, hxy, hyz⟩ => ⟨y, (hrel x y).mp hxy, (hrel' y z).mp hyz⟩,
      fun ⟨y, hxy, hyz⟩ => ⟨y, (hrel x y).mpr hxy, (hrel' y z).mpr hyz⟩⟩
  refine ⟨cells'', fun d hd => (h₁ d hd).1, List.pairwise_map.mpr h₂, fun v hv => ?_, hcomp⟩
  obtain ⟨y, hy⟩ := hR.total hv
  obtain ⟨z, hz⟩ := hR'.total (hR.isValue hy).2
  obtain ⟨d, hd, σ, hσ, e, -⟩ := (hcomp v z).mp ⟨y, hy, hz⟩
  exact ⟨(d.1, d.2.1), List.mem_map.mpr ⟨d, hd, rfl⟩, σ, hσ, e⟩

/-- **`pmCompositionByCuts`, proved: the closure through actual cuts** (generated; ledger G3.PM,
given S0.*, S1.wire, L.hMGU and S3.N; the review of #531, 6165264900, item 6: "closure (under HMGU
via actual cuts …)"; IK report §1.5, ll. 299–304, K2): with principal unifiers, a function `R` of
`PM(A, B)` and a function `R'` of `PM(B, C)` are the relations of two classes `p` and `q` of
case-defined arrows (`NatHom.exists_rel_of_isPMFunction`, the split of a presentation); the
composite `NatHom.comp hMGU p q`, the class of an execution of their wired cut, has the relational
composite as its relation (`NatHom.rel_comp`, Lemma A); and the relation of a class is a function
of PM (`NatHom.isPMFunction_rel`, Lemma L). `HMGU` is the existence of the cut's execution. -/
theorem pmCompositionByCuts_holds : pmCompositionByCuts := by
  intro hMGU A B C R R' hR hR'
  obtain ⟨p, hp⟩ := NatHom.exists_rel_of_isPMFunction hR
  obtain ⟨q, hq⟩ := NatHom.exists_rel_of_isPMFunction hR'
  have ep : NatHom.rel p = R := funext fun x => funext fun y => propext (hp x y)
  have eq : NatHom.rel q = R' := funext fun x => funext fun y => propext (hq x y)
  have ec : NatHom.rel (NatHom.comp hMGU p q) = pmCompRel R R' := by
    rw [← ep, ← eq]
    exact funext fun x => funext fun z => propext (NatHom.rel_comp hMGU p q x z)
  exact ⟨⟨p, q, ep, eq, ec⟩, ec ▸ NatHom.isPMFunction_rel (NatHom.comp hMGU p q)⟩

/-- **`pmLaws`, proved: units and associativity, as equalities of relations** (generated; ledger
G3.PM, given S0.* and S3.N; the review of #531, 6165264900, item 6): a function of `PM(A, B)`
relates closed values of `A` to closed values of `B` (`IsPMFunction.isValue`), so composing it
with equality on the values of `A` before it, or of `B` after it, changes nothing; and relational
composition is associative. By function and proposition extensionality. No choice. -/
theorem pmLaws_holds : pmLaws := by
  refine ⟨fun A B R hR => ⟨?_, ?_⟩, fun R R' R'' => ?_⟩
  · funext x z
    apply propext
    constructor
    · rintro ⟨y, ⟨rfl, -⟩, h⟩
      exact h
    · exact fun h => ⟨x, ⟨rfl, (hR.isValue h).1⟩, h⟩
  · funext x z
    apply propext
    constructor
    · rintro ⟨y, h, rfl, -⟩
      exact h
    · exact fun h => ⟨z, h, rfl, (hR.isValue h).2⟩
  · funext x w
    apply propext
    constructor
    · rintro ⟨z, ⟨y, h₁, h₂⟩, h₃⟩
      exact ⟨y, h₁, z, h₂, h₃⟩
    · rintro ⟨y, h₁, z, h₂, h₃⟩
      exact ⟨z, ⟨y, h₁, h₂⟩, h₃⟩

/-! ## The category of PM -/

/-- **The category of PM, as category data, with no hypothesis** (support; ledger G3.PM; IK report
l. 1, "PM, the category of maps definable by finite pattern matching"; the review of #531,
6165264900, items 6 and 8): `pmCategoryOf` at the proofs of its three targets. Its objects are
the types of N's signature, its arrows `A → B` the functions of `PM(A, B)`, as relations
(`PMHom`), its identities equality on the values, and its composition relational composition,
which is closed by the direct closure `pmComposition_holds`: no `HMGU`, no execution and no
choice. Not the category of sets on the sets of values: addition is no arrow `N × N → N` of it
(`not_isPMFunction_additionGraph`). -/
def pmCategory : LocalisedStellar.CategoryData :=
  pmCategoryOf pmIdentity_holds pmComposition_holds pmLaws_holds

/-- **The closure through cuts gives the same category** (support; ledger G3.PM, given L.hMGU):
with `HMGU`, `pmCategoryOf` at the closure that `pmCompositionByCuts_holds` gives is `pmCategory`.
A hom of PM is a relation with a proof that it is a function of PM, and two proofs of one
proposition are equal: the composition of PM does not depend on how the closure is proved, so PM
is not defined by transport from `NatHom`. -/
theorem pmCategoryOf_byCuts (hMGU : HMGU) :
    pmCategoryOf pmIdentity_holds
      (fun A B C R R' hR hR' => (pmCompositionByCuts_holds hMGU A B C R R' hR hR').2)
      pmLaws_holds = pmCategory :=
  rfl

/-! ## `NatHom` against `PMHom` -/

namespace NatHom

/-- **The comparison is faithful: `NatHom.toPMHom` is injective** (generated; ledger G3.PM, given
S0.* and S3.N; IK report l. 301, "faithful, by S"): two classes with one relation are one
(`NatHom.rel_injective`, Result S). -/
theorem toPMHom_injective : Function.Injective (toPMHom : NatHom A B → PMHom A B) :=
  fun _ _ h => rel_injective (congrArg Subtype.val h)

/-- **The comparison is full onto PM: `NatHom.toPMHom` is surjective** (generated; ledger G3.PM,
given S0.* and S3.N; IK report l. 304, "PM ⊆ image"): every function of `PM(A, B)` is the relation
of a class (`NatHom.exists_rel_of_isPMFunction`). Onto the homs of PM, not onto the functions
`V_A → V_B`: addition's graph is the relation of no class (`not_isPMFunction_additionGraph`). -/
theorem toPMHom_surjective : Function.Surjective (toPMHom : NatHom A B → PMHom A B) := by
  rintro ⟨R, hR⟩
  obtain ⟨p, hp⟩ := exists_rel_of_isPMFunction hR
  exact ⟨p, Subtype.ext (funext fun x => funext fun y => propext (hp x y))⟩

/-- **Some class has the relation `R` exactly when `R` is a function of PM** (generated; ledger
G3.PM, given S0.* and S3.N; the review of #531, 6165264900, item 6: "Name exists_rel_iff is
misleading (only takes IsPMFunction and concludes existence); rename to exists_rel_of_isPMFunction
or add the actual iff"; IK report l. 304, "Its image is PM"): the image of `[f] ↦ R_f` is PM, both
ways. (⇒) is K2's `image ⊆ PM` on the classes (`NatHom.isPMFunction_rel`), and (⇐) is #531's
`NatHom.exists_rel_of_isPMFunction`, the lemma that had this name. -/
theorem exists_rel_iff {R : Term signature → Term signature → Prop} :
    (∃ p : NatHom A B, ∀ x y, rel p x y ↔ R x y) ↔ IsPMFunction A B R :=
  ⟨fun ⟨p, hp⟩ => (isPMFunction_rel p).congr hp, exists_rel_of_isPMFunction⟩

/-- **The comparison keeps identities** (generated; ledger G3.PM, given S0.* and S3.N): the
identity class goes to the identity of PM, equality on the values of `A` (`NatHom.rel_id`). -/
theorem toPMHom_id (A : CaseSort natSignature.Base) :
    toPMHom (NatHom.id A) = PMHom.id pmIdentity_holds A :=
  Subtype.ext (funext fun x => funext fun y => propext (rel_id A x y))

/-- **The comparison keeps composition** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N; IK report l. 300, "a functor, by A4"): with `HMGU`, which the composition of classes takes,
the composite of two classes by execution goes to the composite of their images in PM, relational
composition (`NatHom.rel_comp`, Lemma A). The composition of PM takes no hypothesis. -/
theorem toPMHom_comp (hMGU : HMGU) (p : NatHom A B) (q : NatHom B C) :
    toPMHom (comp hMGU p q) = PMHom.comp pmComposition_holds (toPMHom p) (toPMHom q) :=
  Subtype.ext (funext fun x => funext fun z => propext (rel_comp hMGU p q x z))

end NatHom

/-- **`natHomPMComparison`, proved** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU and
S3.N; the review of #531, 6165264900, item 6: "bundle NatHom ≃ PMHom with identity/composition";
IK report l. 78, K2): `NatHom.toPMHom` is injective and surjective on every hom-type
(`NatHom.toPMHom_injective`, `NatHom.toPMHom_surjective`); some class has the relation `R` exactly
when `R` is a function of PM (`NatHom.exists_rel_iff`); the identity class goes to the identity
relation (`NatHom.toPMHom_id`); and with `HMGU` the composite of two classes goes to the
relational composite (`NatHom.toPMHom_comp`). `HMGU` enters the last clause only. Full onto PM,
and not full into sets (`not_isPMFunction_additionGraph`). -/
theorem natHomPMComparison_holds : natHomPMComparison :=
  ⟨fun _ _ => ⟨NatHom.toPMHom_injective, NatHom.toPMHom_surjective⟩,
    fun _ _ _ => NatHom.exists_rel_iff, fun A => congrArg Subtype.val (NatHom.toPMHom_id A),
    fun hMGU _ _ _ p q => congrArg Subtype.val (NatHom.toPMHom_comp hMGU p q)⟩

/-- **The comparison of `M_c^N` with PM, bundled as a fully faithful functor that is the identity
on objects** (support; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N; the review of #531,
6165264900, items 6 and 8: "bundle NatHom ≃ PMHom with identity/composition", "P0 bundle PM
comparison"; IK report l. 78, "K2 … M_c^N ≅ PM, an isomorphism of categories"): a
`LocalisedStellar.FullyFaithfulTransfer` from #531's category of case-defined arrows up to `≃_c`,
`natCaseArrowCategory hMGU`, to the category of PM, `pmCategory`. Its indices are the types of N's
signature, both of its object maps are the identity, and on arrows it is `NatHom.toPMHom`, a class
to its relation: injective, surjective, and keeping composition and identities. `HMGU` is the
parameter of its source's composition; its target takes none. Fully faithful onto PM, whose arrows
are the functions of PM: it is not full into the category of sets
(`not_isPMFunction_additionGraph`). With it `FullyFaithfulTransfer`'s theorems carry isomorphisms,
pullbacks and products between the two categories. -/
def natPMTransfer (hMGU : HMGU) :
    LocalisedStellar.FullyFaithfulTransfer (natCaseArrowCategory hMGU) pmCategory where
  I := CaseSort natSignature.Base
  a := fun A => A
  b := fun A => A
  F := fun _ _ p => NatHom.toPMHom p
  inj := fun _ _ => NatHom.toPMHom_injective
  surj := fun _ _ => NatHom.toPMHom_surjective
  map_comp := fun _ _ _ g f => NatHom.toPMHom_comp hMGU f g
  map_id := fun A => NatHom.toPMHom_id A

end TranscendentalSyntax.MLL.CaseTyped.Naturals
