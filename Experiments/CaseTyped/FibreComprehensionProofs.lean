import Experiments.CaseTyped.FibreComprehension
import Experiments.CaseTyped.ArrowQuotientDistributiveProofs

/-!
# R_c⁺: the empty-fibre obstruction, and a nonconstant family with its pullbacks, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.FibreComprehension` at the quotient owner, over any sort signature `S` with the raw
signature of terms fixed: the review of #559's items 4 and 6 (6178183346).

**What it proves.**
- *The relation of a class*, as #555's and #559's lemmas give it on representatives: total on the
  closed values of its source (`rel_total_class`, IC6), functional (`rel_functional_class`,
  determinacy), between closed values (`rel_isValue_class`); and the relations of the constant,
  injection, terminal and projection classes (`rel_const`, `rel_inl`, `rel_inr`, `rel_toUnit`,
  `rel_fst`, `rel_snd`).
- *The empty-fibre obstruction.* A commuting square from a sort `D` relates the closed value `d D`
  through both legs to one value, which both images reach (`exists_common_of_square`); so classes
  with disjoint images have no cone (`noCone_of_disjoint`) and no pullback. An admitted family is
  carrable (`carrable_of_admitted`), and the fibres of a carrable class over closed values are
  inhabited, by the pullback along the point of the value (`fibre_inhabited`). The images of
  `ι₁, ι₂ : 1 → 2` are disjoint (`injections_disjoint`), so `ι₁` is neither admitted nor carrable,
  and its reindexing along `ι₂` has no cone, no pullback and no representing object. Together the
  targets `noConeDisjoint_holds`, `admittedFibres_holds` and `d1Test_holds`.
- *TS's display map.* The copairing of the constant arrows at `a` and `b` is case-defined with the
  relation `displayRel` (`caseArrow_displayArrow`), its class #555's copairing of the constant
  classes (`displayMap_holds`); its class's relation, fibre by fibre (`rel_display`,
  `rel_display_a`, `rel_display_b`, `rel_display_cases`). Two distinct points against a single arrow
  forbid an isomorphism, in any category (`not_isIso_of_points`), so `1 + 1 ≇ 1`
  (`displayFibres_holds`).
- *A pullback by a decoder* (`pullbackByDecoder_of_values`): from TS's key lemma on the apex's
  values (`ApexValues`) and a decoder that sends each pair of the pullback set to its value, the
  square commutes, `r ∘ ⟨v, u⟩` mediates every cone, and mediators are unique, all read on
  relations, the relation of a class being injective (D1-b). It is a pullback cone in the owner's
  category, relative to every object (`isPullback_of_pullbackByDecoder`).
- *TS's legs and decoders, on relations*: the retraction (`rel_retract`), the decoders
  (`rel_decoderId`, `rel_decoderA`, `rel_decoderB`, `rel_decoderKernel_a`, `rel_decoderKernel_b`)
  and the kernel pair's legs (`rel_kernelLeft`, `rel_kernelRight`, `kernel_legs_cases`).
- *The four pullbacks.* TS's key lemma along the identity, the two points and `p` itself
  (`apexValues_id`, `apexValues_a`, `apexValues_b`, `apexValues_kernel`); so the targets
  `pullbackAlongIdentity_holds`, `pullbackAlongPoints_holds` and `kernelPair_holds`; with `HMGU`,
  in `arrowQuotientCategory O K hd hMGU` (`pullbacksHMGU_holds`).
- *The recogniser and the pieces.* `D` is typed under `z : B`, a per-star arrow, R_c-shaped and
  determinate, with the diagonal for relation (`recogniser_typed`, `recogniser_perStar`,
  `recogniser_rcShaped`, `recogniser_determinate`, `arrowRel_recogniser`), and no member at a sort
  with two values (`recogniser_not_member`): `recogniserSupplied_holds`. The class
  `⟨σ ∘ π₁, q ∘ π₂⟩` has the joint relation (`jointSplit_rel`); the base's per-star composition
  (`composite_perStarArrows_at`) gives every execution of the cut of a joint split against `D` its
  relation, the cones' points, and its occurrences, the solvable pairs: `pieces_holds`.

**Hypotheses.** Each theorem takes what its proof reads: closed values `hd`, for IC6 and the
generic point; Result S `hs`, for the relation of a class; a sort oracle `O` and a code `K` where
#559's `rel_pair` or the base's per-star composition take them; and the statements that the
operations on the classes read, at every proof. `HMGU` is taken by `pullbacksHMGU_holds` and by
`pieces_holds`' existence clause; by no law. The existence of composites and of pairings on the
classes are the hypotheses `arrowQuotientExecutionsAt` and `PairingClassesAt`; #558's class-level
existence is not used.

**Source contract.** `CaseTyped.FibreComprehension`'s, whose targets these prove: the review of
#559 (6178183346), items 4 and 6; TS's record (7229504670), §1, Theorem 3 and the key lemma;
VTs's record (7230621504), §2, items 7 and 9. The relations of the operations are #555's and
#559's lemmas (`arrowRel_injArrow`, `arrowRel_toUnitArrow`, `arrowRel_projArrow`,
`copairOf_caseArrow`, `copair_ofRep`, `rel_copair`, `rel_pair`, `arrowRel_undistArrow`,
`inl_ne_inr`, `eq_toUnit`), as they stand; the owner's (`ArrowQuotientHom.rel_comp`,
`ArrowQuotientHom.rel_id`, `ArrowQuotientHom.rel_injective`). The pieces rest on the base's per-star
composition (`composite_perStarArrows_at`, HD4e, issuecomment-7327782545).

**What is not claimed.** What `CaseTyped.FibreComprehension` does not state: no category with
families, natural model or dependent type theory in general; no uniformity in `σ` and no stable
comprehension; nothing at a signature with an uninhabited sort; nothing about HoTT, identity types
or univalence; no closure of C3 or B1.5.

**Choices made here.**
- *Every law on the classes is proved on relations*, which D1-b makes injective, so it holds at
  every proof of the statements that the operations read, the chosen composites and pairings
  included.
- *The decoders are total*: their values off the pullback set are closed values of the apex, which
  the mediators never reach, the cone condition keeping `⟨v, u⟩` in the pullback set.
- *The pullback criterion is stated once* (`pullbackByDecoder_of_values`), for every cospan, and
  read at TS's four apexes; the four keep TS's objects and legs.
- *The pieces are proved for every representative with the joint relation*, not only TS's written
  joint split: the relation of the executed cut depends on the joint split's relation only.
- *Names*: every declaration is in the namespace `FibreComprehension`; the class-level relation
  lemmas end in `_class` where #555's representative-level ones have the plain name.

**Choice.** By the axiom probe, no `Classical.choice` in `rel_functional_class`,
`rel_isValue_class`, `rel_const`, `rel_inl`, `rel_inr`, `rel_toUnit`, `rel_fst`, `rel_snd`,
`injections_disjoint`, `carrable_of_admitted`, `not_isIso_of_points`, `rel_retract`,
`rel_decoderId`, `rel_decoderB`, `apexValues_id`, `recogniser_typed`, `recogniser_perStar`,
`recogniser_rcShaped`, `recogniser_determinate` and `arrowRel_recogniser`. IC6
(`rel_total_class`, `caseArrow_displayArrow`), D1-b, the owner's composition and #555's pairing,
which choose by `Classical.choose`, and the mention of `CompositeExecution` bring it into the other
33.

**Ledger** (plan §4). Scope: base. Generated here: `noConeDisjoint_holds`, `admittedFibres_holds`,
`d1Test_holds`, `exists_common_of_square`, `noCone_of_disjoint` and `fibre_inhabited` (G1.comp,
given S0.*, S1.syntax and S1.wire); `carrable_of_admitted` (G1.comp); `displayMap_holds`,
`caseArrow_displayArrow`, `apexValues_id`, `apexValues_a`, `apexValues_b`,
`recogniserSupplied_holds` and `recogniser_not_member` (G1.comp, given S0.* and S1.syntax);
`displayFibres_holds`, `pullbackAlongIdentity_holds`, `pullbackAlongPoints_holds`,
`kernelPair_holds`, `pullbackByDecoder_of_values`, `isPullback_of_pullbackByDecoder`,
`apexValues_kernel` and `jointSplit_rel` (G1.comp, given S0.*, S1.syntax and S1.wire);
`pullbacksHMGU_holds` and `pieces_holds` (G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU).
Support, proved: `rel_total_class`, `rel_functional_class`, `rel_const`, `rel_inl`, `rel_inr`,
`rel_toUnit`, `rel_fst`, `rel_snd`, `injections_disjoint`, `rel_display`, `rel_display_a`,
`rel_display_b`, `rel_display_cases`, `rel_decoderId`, `rel_decoderB`, `recogniser_perStar`,
`recogniser_rcShaped`, `recogniser_determinate` and `arrowRel_recogniser` (S0.sequent);
`rel_isValue_class` (S0.pres); `recogniser_typed` (S0.universe); `not_isIso_of_points` (G1.comp);
`rel_retract` (G1.comp, given S0.* and S1.syntax); `rel_decoderA`, `rel_kernelLeft`,
`rel_kernelRight`, `kernel_legs_cases`, `rel_decoderKernel_a` and `rel_decoderKernel_b` (G1.comp,
given S0.*, S1.syntax and S1.wire). Supplied here: nothing.

**Imports.** `CaseTyped.FibreComprehension`, for the statements; and
`CaseTyped.ArrowQuotientDistributiveProofs`, for #559's lemmas (`rel_copair`, `rel_pair`,
`arrowRel_undistArrow`, `undist_at`, `inl_ne_inr`), and through it #555's
(`CaseTyped.ArrowQuotientUniversalProofs`: `rel_total`, `isValue_of_rel`, `arrowRel_injArrow`,
`arrowRel_toUnitArrow`, `arrowRel_projArrow`, `projArrowCtx`, `closedSorted_projArrowCtx`,
`copairOf_caseArrow`, `copair_ofRep`, `eq_toUnit`, `caseArrow_toUnitArrow`, `injections_at`,
`copairings_at`, `copairCongr_at`, `projections_at`, `pairings_at`, `pairingClasses_of_pairings`,
`pairingClosure_at`), the owner (`CaseTyped.ArrowQuotientProofs`), the constant arrows
(`CaseTyped.ConstantArrowsAt`), the one-star arrows (`CaseTyped.HubChains`), the per-star
composition (`CaseTyped.Composition`: `composite_perStarArrows_at`, `compositeRelocations_root`),
`caseArrow_functional_at` (`CaseTyped.DeterminacyCriterion`), `determinate_iff_outputs`
(`CaseTyped.LiteralCopyLaw`), `rcShaped_of_arrowShape` and `perStarArrow_of_rcShaped`
(`CaseTyped.ArrowPlacement`), IC6 (`CaseTyped.InternalCompleteness`) and the term lemmas. No module
of an extension and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar
open ArrowQuotientUniversal (ToUnitAt InjectionsAt CopairingsAt CopairCongrAt ProjectionsAt
  PairingClassesAt PairingClosureAt)
open ArrowQuotientDistributive (UndistAt)

namespace FibreComprehension

/-! ## The relation of a class: total, functional, between values -/

section ClassRelations

variable {S : SortSignature} {d : CaseSort S.Base → Term signature} {A B C : CaseSort S.Base}

/-- **The relation of a class is total on the closed values of its source, over a signature with a
closed value of each sort** (support; ledger S0.sequent): #555's `rel_total` on a representative.
-/
theorem rel_total_class (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (p : ArrowQuotientHom A B) {x : Term signature} (hx : IsValue S A x) :
    ∃ y, ArrowQuotientHom.rel hs p x y := by
  obtain ⟨f, rfl⟩ := ArrowQuotientHom.exists_rep p
  exact ArrowQuotientUniversal.rel_total hd f.2.1.toRcShaped f.2.2 x hx

/-- **The relation of a class is functional** (support; ledger S0.sequent): a representative is
determinate, so its relation is functional (`caseArrow_functional_at`). -/
theorem rel_functional_class (hs : arrowQuotientSeparationAt S) (p : ArrowQuotientHom A B)
    {x y y' : Term signature} (h : ArrowQuotientHom.rel hs p x y)
    (h' : ArrowQuotientHom.rel hs p x y') : y = y' := by
  obtain ⟨f, rfl⟩ := ArrowQuotientHom.exists_rep p
  exact (caseArrow_functional_at rfl rfl f.2).2.2 x y y' h h'

/-- **The pairs of the relation of a class are closed values of its two sorts** (support; ledger
S0.pres): #555's `isValue_of_rel` on a representative. No choice. -/
theorem rel_isValue_class (hs : arrowQuotientSeparationAt S) (p : ArrowQuotientHom A B)
    {x y : Term signature} (h : ArrowQuotientHom.rel hs p x y) : IsValue S A x ∧ IsValue S B y := by
  obtain ⟨f, rfl⟩ := ArrowQuotientHom.exists_rep p
  exact ArrowQuotientUniversal.isValue_of_rel h

/-- **The relation of a constant class** (support; ledger S0.sequent): every closed value of `A` to
`v`, and nothing else (`CoproductContexts.arrowRel_constArrow_at`). No choice. -/
theorem rel_const (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    {v : Term signature} (h : ConstAt S A B v) (hv : IsValue S B v) (x y : Term signature) :
    ArrowQuotientHom.rel hs (const h) x y ↔ IsValue S A x ∧ y = v :=
  CoproductContexts.arrowRel_constArrow_at (κ := arrowQuotientTyping A B) (a := 0) (b := 1)
    ⟨d A, hd A⟩ rfl rfl hv x y

/-- **The relation of `ι₁`'s class** (support; ledger S0.sequent): #555's `arrowRel_injArrow`. -/
theorem rel_inl (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hj : InjectionsAt S) (B C : CaseSort S.Base) (x y : Term signature) :
    ArrowQuotientHom.rel hs (ArrowQuotientUniversal.inl hj B C) x y ↔
      IsValue S B x ∧ y = inlTerm x :=
  ArrowQuotientUniversal.arrowRel_injArrow hd false B C x y

/-- **The relation of `ι₂`'s class** (support; ledger S0.sequent): #555's `arrowRel_injArrow`. -/
theorem rel_inr (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hj : InjectionsAt S) (B C : CaseSort S.Base) (x y : Term signature) :
    ArrowQuotientHom.rel hs (ArrowQuotientUniversal.inr hj B C) x y ↔
      IsValue S C x ∧ y = inrTerm x :=
  ArrowQuotientUniversal.arrowRel_injArrow hd true B C x y

/-- **The relation of the class `A → 1`** (support; ledger S0.sequent): #555's
`arrowRel_toUnitArrow`. -/
theorem rel_toUnit (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hT : ToUnitAt S) (A : CaseSort S.Base) (x y : Term signature) :
    ArrowQuotientHom.rel hs (ArrowQuotientUniversal.toUnit hT A) x y ↔
      IsValue S A x ∧ y = unitTerm :=
  ArrowQuotientUniversal.arrowRel_toUnitArrow hd A x y

/-- **The relation of `π₁`'s class** (support; ledger S0.sequent): #555's `arrowRel_projArrow`. -/
theorem rel_fst (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hπ : ProjectionsAt S) (B C : CaseSort S.Base) (x y : Term signature) :
    ArrowQuotientHom.rel hs (ArrowQuotientUniversal.fst hπ B C) x y ↔
      ∃ b c, x = pairTerm b c ∧ IsValue S B b ∧ IsValue S C c ∧ y = b :=
  ArrowQuotientUniversal.arrowRel_projArrow hd false B C x y

/-- **The relation of `π₂`'s class** (support; ledger S0.sequent): #555's `arrowRel_projArrow`. -/
theorem rel_snd (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hπ : ProjectionsAt S) (B C : CaseSort S.Base) (x y : Term signature) :
    ArrowQuotientHom.rel hs (ArrowQuotientUniversal.snd hπ B C) x y ↔
      ∃ b c, x = pairTerm b c ∧ IsValue S B b ∧ IsValue S C c ∧ y = c :=
  ArrowQuotientUniversal.arrowRel_projArrow hd true B C x y

end ClassRelations

/-! ## The empty-fibre obstruction -/

section Obstruction

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **A cone gives a common value of the two images, over a signature with a closed value of each
sort** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): for classes `σ : B → A`,
`q : E → A` and a commuting square `q ∘ u = σ ∘ v` from a sort `D`, at every proof of the statements
that composition reads, the closed value `d D` goes through `u` to some `e`, which `q` relates to
some `z` (#555's `rel_total`); the square, read on relations (`ArrowQuotientHom.rel_comp`), makes
`σ` relate some `x` to `z` too. -/
theorem exists_common_of_square (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) {A B E D : CaseSort S.Base} (σ : ArrowQuotientHom B A)
    (q : ArrowQuotientHom E A) (u : ArrowQuotientHom D E) (v : ArrowQuotientHom D B)
    (hsq : ArrowQuotientHom.comp hex hA hc u q = ArrowQuotientHom.comp hex hA hc v σ) :
    ∃ x y z, ArrowQuotientHom.rel hs σ x z ∧ ArrowQuotientHom.rel hs q y z := by
  obtain ⟨e, he⟩ := rel_total_class hd hs u (hd D)
  obtain ⟨z, hz⟩ := rel_total_class hd hs q (rel_isValue_class hs u he).2
  have h₁ : ArrowQuotientHom.rel hs (ArrowQuotientHom.comp hex hA hc u q) (d D) z :=
    (ArrowQuotientHom.rel_comp hs hex hA hc u q (d D) z).mpr ⟨e, he, hz⟩
  rw [hsq] at h₁
  obtain ⟨x, -, hx⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc v σ (d D) z).mp h₁
  exact ⟨x, e, z, hx, hz⟩

/-- **No cone over disjoint images** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire;
the review of #559, 6178183346, item 4): in the owner's category at every proof of its hypotheses,
classes `σ : B → A` and `q : E → A` whose relations meet at no closed value have no cone from any
object (`exists_common_of_square`). -/
theorem noCone_of_disjoint (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
    (hl : arrowQuotientClassLawsAt hι hex hA hc) {A B E : CaseSort S.Base}
    (σ : ArrowQuotientHom B A) (q : ArrowQuotientHom E A)
    (hdis : ∀ x y z, ArrowQuotientHom.rel hs σ x z → ArrowQuotientHom.rel hs q y z → False) :
    (arrowQuotientCategoryOf hι hex hA hc hl).NoCone (fun _ => True) q σ := by
  intro D _ c
  obtain ⟨x, y, z, hx, hy⟩ := exists_common_of_square hd hs hex hA hc σ q c.fst c.snd c.comm
  exact hdis x y z hx hy

/-- **`noConeDisjoint`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): no
cone (`noCone_of_disjoint`), so no pullback, a pullback having a cone. -/
theorem noConeDisjoint_holds : noConeDisjoint :=
  fun _ _ hd hs hι hex hA hc hl _ _ _ σ q hdis =>
    ⟨noCone_of_disjoint hd hs hι hex hA hc hl σ q hdis,
      fun ⟨P, _, c, _⟩ => noCone_of_disjoint hd hs hι hex hA hc hl σ q hdis P trivial c⟩

/-- **An admitted family is carrable, in any category given as data** (generated; ledger G1.comp):
its chosen cone along each arrow is a pullback whose apex is an object. No choice. -/
theorem carrable_of_admitted (𝒞 : LocalisedStellar.CategoryData) {E Γ : 𝒞.Obj}
    {p : 𝒞.Hom E Γ} (h : Admitted 𝒞 p) : 𝒞.Carrable (fun _ => True) p :=
  fun _ _ σ => ⟨h.apex σ, trivial, h.cone σ, h.isPullback σ⟩

/-- **Every fibre of a carrable class over a closed value is inhabited, over a signature with a
closed value of each sort** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): the
point of `c`, the constant class `1 → Γ` at `c` (`CoproductContexts.caseArrow_constArrow_at`),
relates `⋆` to `c` only (`rel_const`); the pullback along it has a cone, which gives a common value
of the two images (`exists_common_of_square`), so `c` itself. -/
theorem fibre_inhabited (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hι : arrowQuotientIdentityAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
    (hl : arrowQuotientClassLawsAt hι hex hA hc) {E Γ : CaseSort S.Base}
    {p : ArrowQuotientHom E Γ}
    (hp : (arrowQuotientCategoryOf hι hex hA hc hl).Carrable (fun _ => True) p) {c : Term signature}
    (hcv : IsValue S Γ c) : ∃ e, ArrowQuotientHom.rel hs p e c := by
  have hpt : ConstAt S .one Γ c := CoproductContexts.caseArrow_constArrow_at hd rfl rfl hcv
  obtain ⟨P, -, cn, -⟩ := hp .one trivial (const hpt)
  obtain ⟨x, e, z, hx, he⟩ := exists_common_of_square hd hs hex hA hc (const hpt) p cn.fst cn.snd
    cn.comm
  obtain ⟨-, rfl⟩ := (rel_const hd hs hpt hcv x z).mp hx
  exact ⟨e, he⟩

/-- **`admittedFibres`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): an
admitted family is carrable (`carrable_of_admitted`), and the fibres of a carrable class over
closed values are inhabited (`fibre_inhabited`). -/
theorem admittedFibres_holds : admittedFibres :=
  ⟨fun 𝒞 _ _ _ h => carrable_of_admitted 𝒞 h,
    fun _ _ hd hs hι hex hA hc hl _ _ _ hp _ hcv =>
      fibre_inhabited hd hs hι hex hA hc hl hp hcv⟩

/-- **The images of `ι₁, ι₂ : 1 → 2` are disjoint** (support; ledger S0.sequent): `ι₁` reaches
`inl ⋆` only and `ι₂` `inr ⋆` only (`rel_inl`, `rel_inr`, `inlTerm_ne_inrTerm`). No choice. -/
theorem injections_disjoint (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hj : InjectionsAt S) (x y z : Term signature)
    (hx : ArrowQuotientHom.rel hs (ArrowQuotientUniversal.inr hj .one .one) x z)
    (hy : ArrowQuotientHom.rel hs (ArrowQuotientUniversal.inl hj .one .one) y z) : False := by
  obtain ⟨-, rfl⟩ := (rel_inr hd hs hj .one .one x z).mp hx
  obtain ⟨-, h⟩ := (rel_inl hd hs hj .one .one y _).mp hy
  exact inlTerm_ne_inrTerm h.symm

/-- **`d1Test`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): the fibres
of `ι₁` (`rel_inl`); no cone over `ι₁` and `ι₂` (`noCone_of_disjoint`, `injections_disjoint`), so
no admitted family structure, no carrability, no pullback, and no object whose arrows map into the
cones: at the object itself its identity would give a cone. -/
theorem d1Test_holds : d1Test := by
  intro S d hd hs hj hι hex hA hc hl
  have hno := noCone_of_disjoint hd hs hι hex hA hc hl (ArrowQuotientUniversal.inr hj .one .one)
    (ArrowQuotientUniversal.inl hj .one .one) (injections_disjoint hd hs hj)
  refine ⟨fun e => ?_, fun e he => ?_, fun h => hno _ trivial (h.cone _),
    fun h => ?_, hno, fun ⟨P, _, c, _⟩ => hno P trivial c,
    fun P h => hno P trivial (h P ((arrowQuotientCategoryOf hι hex hA hc hl).id P))⟩
  · rw [rel_inl hd hs hj .one .one]
    constructor
    · rintro ⟨-, h⟩
      exact (inlTerm_inj h).symm
    · rintro rfl
      exact ⟨.unit, rfl⟩
  · obtain ⟨-, h⟩ := (rel_inl hd hs hj .one .one e _).mp he
    exact inlTerm_ne_inrTerm h.symm
  · obtain ⟨P, -, c, -⟩ := h .one trivial (ArrowQuotientUniversal.inr hj .one .one)
    exact hno P trivial c

end Obstruction

/-! ## TS's display map and its fibres -/

section Display

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **`p` is a case-defined arrow with the relation `displayRel`, over a signature with a closed
value of each sort** (generated; ledger G1.comp, given S0.* and S1.syntax): the constant arrows at
`a` and at `b` are case-defined (`CoproductContexts.caseArrow_constArrow_at`), so their copairing
is (#555's `copairOf_caseArrow`), relating `inl u` to `a` and `inr ⋆` to `b`
(`CoproductContexts.arrowRel_constArrow_at`). -/
theorem caseArrow_displayArrow (hd : ∀ s, IsValue S s (d s)) :
    CaseArrow (arrowQuotientTyping (totalSort S) (twoSort S)) 0 1 displayArrow ∧
      ∀ x y, arrowQuotientRel (totalSort S) (twoSort S) displayArrow x y ↔ displayRel S x y := by
  have ha : CaseArrow (arrowQuotientTyping (twoSort S) (twoSort S)) 0 1
      (CoproductContexts.constArrow (inlTerm unitTerm)) :=
    CoproductContexts.caseArrow_constArrow_at hd rfl rfl (.inl .unit)
  have hb : CaseArrow (arrowQuotientTyping .one (twoSort S)) 0 1
      (CoproductContexts.constArrow (inrTerm unitTerm)) :=
    CoproductContexts.caseArrow_constArrow_at hd rfl rfl (.inr .unit)
  obtain ⟨hcase, hrel⟩ := ArrowQuotientUniversal.copairOf_caseArrow hd ha hb
    (copairOf_copairing (rootSite 0) _ _)
  refine ⟨hcase, fun x y => (hrel x y).trans ?_⟩
  have hca := CoproductContexts.arrowRel_constArrow_at
    (κ := arrowQuotientTyping (twoSort S) (twoSort S)) (a := 0) (b := 1) ⟨d _, hd _⟩ rfl rfl
    (InTWith.inl InTWith.unit : IsValue S (twoSort S) (inlTerm unitTerm))
  have hcb := CoproductContexts.arrowRel_constArrow_at
    (κ := arrowQuotientTyping .one (twoSort S)) (a := 0) (b := 1) ⟨d _, hd _⟩ rfl rfl
    (InTWith.inr InTWith.unit : IsValue S (twoSort S) (inrTerm unitTerm))
  constructor
  · rintro (⟨u, rfl, h⟩ | ⟨u, rfl, h⟩)
    · obtain ⟨hu, rfl⟩ := (hca u y).mp h
      exact .inl ⟨u, hu, rfl, rfl⟩
    · obtain ⟨hu, rfl⟩ := (hcb u y).mp h
      rw [eq_unitTerm_of_isValue_one hu]
      exact .inr ⟨rfl, rfl⟩
  · rintro (⟨u, hu, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl ⟨u, rfl, (hca u _).mpr ⟨hu, rfl⟩⟩
    · exact .inr ⟨unitTerm, rfl, (hcb unitTerm _).mpr ⟨.unit, rfl⟩⟩

/-- **`displayMap`, proved** (generated; ledger G1.comp, given S0.* and S1.syntax): R_c-shaped, a
member and determinate, with its relation (`caseArrow_displayArrow`); its class is the copairing of
the constant classes, the written-out copairing of their representatives being `displayArrow`
(#555's `copair_ofRep`). -/
theorem displayMap_holds : displayMap := by
  intro S d hd
  obtain ⟨hcase, hrel⟩ := caseArrow_displayArrow hd
  exact ⟨⟨hcase.1.toRcShaped, hcase.2⟩, hcase.1.determinate, hcase, hrel,
    fun hk hkc ha hb _ => (ArrowQuotientUniversal.copair_ofRep hk hkc ⟨_, ha⟩ ⟨_, hb⟩
      (copairOf_copairing (rootSite 0) _ _)).symm⟩

/-- **The relation of `p`'s class** (support; ledger S0.sequent): `displayRel`
(`caseArrow_displayArrow`). -/
theorem rel_display (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hp : DisplayAt S) (x y : Term signature) :
    ArrowQuotientHom.rel hs (display hp) x y ↔ displayRel S x y :=
  (caseArrow_displayArrow hd).2 x y

/-- **`p` relates to `a` exactly the values `inl u`** (support; ledger S0.sequent): the fibre over
`a`. No choice. -/
theorem rel_display_a (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hp : DisplayAt S) (e : Term signature) :
    ArrowQuotientHom.rel hs (display hp) e (inlTerm unitTerm) ↔
      ∃ u, IsValue S (twoSort S) u ∧ e = inlTerm u := by
  rw [rel_display hd hs hp]
  constructor
  · rintro (⟨u, hu, rfl, -⟩ | ⟨-, h⟩)
    · exact ⟨u, hu, rfl⟩
    · exact absurd h inlTerm_ne_inrTerm
  · rintro ⟨u, hu, rfl⟩
    exact .inl ⟨u, hu, rfl, rfl⟩

/-- **`p` relates to `b` exactly `inr ⋆`** (support; ledger S0.sequent): the fibre over `b`. No
choice. -/
theorem rel_display_b (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hp : DisplayAt S) (e : Term signature) :
    ArrowQuotientHom.rel hs (display hp) e (inrTerm unitTerm) ↔ e = inrTerm unitTerm := by
  rw [rel_display hd hs hp]
  constructor
  · rintro (⟨u, -, -, h⟩ | ⟨rfl, -⟩)
    · exact absurd h.symm inlTerm_ne_inrTerm
    · rfl
  · rintro rfl
    exact .inr ⟨rfl, rfl⟩

/-- **`p` relates every value to `a` or to `b`** (support; ledger S0.sequent): the cases of
`displayRel`. No choice. -/
theorem rel_display_cases (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hp : DisplayAt S) {e z : Term signature} (h : ArrowQuotientHom.rel hs (display hp) e z) :
    (∃ u, IsValue S (twoSort S) u ∧ e = inlTerm u ∧ z = inlTerm unitTerm) ∨
      (e = inrTerm unitTerm ∧ z = inrTerm unitTerm) :=
  (rel_display hd hs hp e z).mp h

/-- **An object with two distinct points is not isomorphic to one with a single arrow from the
same object, in any category given as data** (support; ledger G1.comp): if `i ≠ j : T → X` and all
arrows `T → Y` are equal, no `f : X → Y` is an isomorphism, since `i = g ∘ f ∘ i = g ∘ f ∘ j = j`
for an inverse `g`. No choice. -/
theorem not_isIso_of_points (𝒞 : LocalisedStellar.CategoryData) {T X Y : 𝒞.Obj}
    {i j : 𝒞.Hom T X} (hij : i ≠ j) (hY : ∀ a b : 𝒞.Hom T Y, a = b) (f : 𝒞.Hom X Y) :
    ¬ 𝒞.IsIso f := by
  rintro ⟨g, -, hgf⟩
  have key : ∀ k : 𝒞.Hom T X, k = 𝒞.comp g (𝒞.comp f k) := fun k => by
    rw [← 𝒞.assoc, hgf, 𝒞.id_comp]
  exact hij ((key i).trans ((congrArg (𝒞.comp g) (hY _ _)).trans (key j).symm))

/-- **`displayFibres`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): the
fibres over `a` and `b` (`rel_display_a`, `rel_display_b`); every closed value of `1 + 1` is `a`
or `b` (`isValue_sum_inv`), each with a value in its fibre; and `1 + 1 ≇ 1`
(`not_isIso_of_points`), the injections `1 → 1 + 1` being distinct (#559's `inl_ne_inr`) and every
class `1 → 1` the arrow into `1` (#555's `eq_toUnit`). -/
theorem displayFibres_holds : displayFibres := by
  intro S O d hd hs hp
  refine ⟨rel_display_a hd hs hp, rel_display_b hd hs hp, fun c hc => ?_,
    fun hι hex hA hc hl ⟨f, hf⟩ => ?_⟩
  · rcases isValue_sum_inv hc with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · rw [eq_unitTerm_of_isValue_one hu]
      exact ⟨_, (rel_display_a hd hs hp _).mpr ⟨_, .inl .unit, rfl⟩⟩
    · rw [eq_unitTerm_of_isValue_one hu]
      exact ⟨_, (rel_display_b hd hs hp _).mpr rfl⟩
  · have hT : ToUnitAt S := ArrowQuotientUniversal.caseArrow_toUnitArrow hd
    have hj : InjectionsAt S := ArrowQuotientUniversal.injections_at hd
    exact not_isIso_of_points (arrowQuotientCategoryOf hι hex hA hc hl)
      (ArrowQuotientDistributive.inl_ne_inr O hd hj)
      (fun a b => (ArrowQuotientUniversal.eq_toUnit O hd hT a).trans
        (ArrowQuotientUniversal.eq_toUnit O hd hT b).symm) f hf

end Display

/-! ## A pullback by a decoder, from the apex's values -/

section Criterion

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **A pullback by a decoder, from TS's key lemma on values and the decoder's values, over a
signature with a sort oracle, a code of its sorts and a closed value of each sort** (generated;
ledger G1.comp, given S0.*, S1.syntax and S1.wire; the existence of pairings on the classes is a
hypothesis): where Result S holds, at every proof of the statements that composition and pairing
read, if the legs satisfy TS's key lemma on values (`ApexValues`) and the decoder `r` sends every
pair `(δ, e)` of the pullback set to the value `x` of the apex that the legs send to it, then
`(f₁, f₂)` is a pullback by `r` (`PullbackByDecoder`).
- *The square*: both composites relate a value `x` of the apex to the common value of `p (f₁ x)`
  and `σ (f₂ x)`, the relations being total and functional; the relation of a class is injective.
- *The mediator* `r ∘ ⟨v, u⟩`: at a value `y` of `D`, the cone condition read on relations gives
  `p (u y) = σ (v y)` (`ArrowQuotientHom.rel_comp`), the pairing's relation (#559's `rel_pair`)
  gives `⟨v, u⟩ y = (v y, u y)`, and the decoder its value `x`, which the legs send to `u y` and
  `v y`.
- *Uniqueness*: two classes with the same composites with both legs send each value to values with
  the same images under both legs, which are one by the key lemma's injectivity.
Equalities of classes, through relations. -/
theorem pullbackByDecoder_of_values (O : SortOracle S) (K : SortCode S)
    (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (hpc : PairingClassesAt S) (hpk : PairingClosureAt S)
    {E Γ Δ P : CaseSort S.Base} {p : ArrowQuotientHom E Γ} {σ : ArrowQuotientHom Δ Γ}
    {f₁ : ArrowQuotientHom P E} {f₂ : ArrowQuotientHom P Δ} {r : ArrowQuotientHom (.prod Δ E) P}
    (hv : ApexValues hs p σ f₁ f₂)
    (hr : ∀ e δ z, ArrowQuotientHom.rel hs p e z → ArrowQuotientHom.rel hs σ δ z →
      ∃ x, ArrowQuotientHom.rel hs r (pairTerm δ e) x ∧ ArrowQuotientHom.rel hs f₁ x e ∧
        ArrowQuotientHom.rel hs f₂ x δ) :
    PullbackByDecoder hex hA hc hpc hpk p σ f₁ f₂ r := by
  obtain ⟨hsq, -, hinj⟩ := hv
  refine ⟨?_, fun D u v huv => ?_, fun D m m' h₁ h₂ => ?_⟩
  · -- the square
    refine ArrowQuotientHom.rel_injective hs (funext fun x => funext fun z => propext ?_)
    rw [ArrowQuotientHom.rel_comp hs hex hA hc, ArrowQuotientHom.rel_comp hs hex hA hc]
    constructor
    · rintro ⟨e, he, hez⟩
      obtain ⟨δ, hδ⟩ := rel_total_class hd hs f₂ (rel_isValue_class hs f₁ he).1
      obtain ⟨z', hz'p, hz'σ⟩ := hsq x e δ he hδ
      rw [rel_functional_class hs p hez hz'p]
      exact ⟨δ, hδ, hz'σ⟩
    · rintro ⟨δ, hδ, hδz⟩
      obtain ⟨e, he⟩ := rel_total_class hd hs f₁ (rel_isValue_class hs f₂ hδ).1
      obtain ⟨z', hz'p, hz'σ⟩ := hsq x e δ he hδ
      rw [rel_functional_class hs σ hδz hz'σ]
      exact ⟨e, he, hz'p⟩
  · -- the mediator, value by value
    have hmed : ∀ y, IsValue S D y → ∃ δ e x, ArrowQuotientHom.rel hs v y δ ∧
        ArrowQuotientHom.rel hs u y e ∧ ArrowQuotientHom.rel hs f₁ x e ∧
        ArrowQuotientHom.rel hs f₂ x δ ∧ ∀ x', ArrowQuotientHom.rel hs
          (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.pair hpc hpk v u) r) y x' ↔
            x' = x := by
      intro y hy
      obtain ⟨e, he⟩ := rel_total_class hd hs u hy
      obtain ⟨δ, hδ⟩ := rel_total_class hd hs v hy
      obtain ⟨z, hz⟩ := rel_total_class hd hs p (rel_isValue_class hs u he).2
      have h₁ : ArrowQuotientHom.rel hs (ArrowQuotientHom.comp hex hA hc u p) y z :=
        (ArrowQuotientHom.rel_comp hs hex hA hc u p y z).mpr ⟨e, he, hz⟩
      rw [huv] at h₁
      obtain ⟨δ', hδ', hδ'z⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc v σ y z).mp h₁
      rw [rel_functional_class hs v hδ' hδ] at hδ'z
      obtain ⟨x, hrx, hx₁, hx₂⟩ := hr e δ z hz hδ'z
      refine ⟨δ, e, x, hδ, he, hx₁, hx₂, fun x' => ?_⟩
      rw [ArrowQuotientHom.rel_comp hs hex hA hc]
      constructor
      · rintro ⟨w, hw, hwx⟩
        obtain ⟨e₁, e₂, rfl, h₁, h₂⟩ :=
          (ArrowQuotientDistributive.rel_pair O K hd hs hpc hpk v u y w).mp hw
        rw [rel_functional_class hs v h₁ hδ, rel_functional_class hs u h₂ he] at hwx
        exact rel_functional_class hs r hwx hrx
      · rintro rfl
        exact ⟨pairTerm δ e, (ArrowQuotientDistributive.rel_pair O K hd hs hpc hpk v u y _).mpr
          ⟨δ, e, rfl, hδ, he⟩, hrx⟩
    constructor
    · refine ArrowQuotientHom.rel_injective hs (funext fun y => funext fun e' => propext ?_)
      rw [ArrowQuotientHom.rel_comp hs hex hA hc]
      constructor
      · rintro ⟨x', hmx', hx'e'⟩
        obtain ⟨δ, e, x, -, he, hx₁, -, hm⟩ :=
          hmed y (rel_isValue_class hs (ArrowQuotientHom.comp hex hA hc
            (ArrowQuotientUniversal.pair hpc hpk v u) r) hmx').1
        obtain rfl := (hm x').mp hmx'
        rw [rel_functional_class hs f₁ hx'e' hx₁]
        exact he
      · intro he'
        obtain ⟨δ, e, x, -, he, hx₁, -, hm⟩ := hmed y (rel_isValue_class hs u he').1
        rw [rel_functional_class hs u he' he]
        exact ⟨x, (hm x).mpr rfl, hx₁⟩
    · refine ArrowQuotientHom.rel_injective hs (funext fun y => funext fun δ' => propext ?_)
      rw [ArrowQuotientHom.rel_comp hs hex hA hc]
      constructor
      · rintro ⟨x', hmx', hx'δ'⟩
        obtain ⟨δ, e, x, hδ, -, -, hx₂, hm⟩ :=
          hmed y (rel_isValue_class hs (ArrowQuotientHom.comp hex hA hc
            (ArrowQuotientUniversal.pair hpc hpk v u) r) hmx').1
        obtain rfl := (hm x').mp hmx'
        rw [rel_functional_class hs f₂ hx'δ' hx₂]
        exact hδ
      · intro hδ'
        obtain ⟨δ, e, x, hδ, -, -, hx₂, hm⟩ := hmed y (rel_isValue_class hs v hδ').1
        rw [rel_functional_class hs v hδ' hδ]
        exact ⟨x, (hm x).mpr rfl, hx₂⟩
  · -- uniqueness
    have dir : ∀ (n n' : ArrowQuotientHom D P),
        ArrowQuotientHom.comp hex hA hc n f₁ = ArrowQuotientHom.comp hex hA hc n' f₁ →
        ArrowQuotientHom.comp hex hA hc n f₂ = ArrowQuotientHom.comp hex hA hc n' f₂ →
        ∀ y x, ArrowQuotientHom.rel hs n y x → ArrowQuotientHom.rel hs n' y x := by
      intro n n' e₁ e₂ y x hnx
      have hxv := (rel_isValue_class hs n hnx).2
      obtain ⟨x', hn'x'⟩ := rel_total_class hd hs n' (rel_isValue_class hs n hnx).1
      obtain ⟨e, he⟩ := rel_total_class hd hs f₁ hxv
      obtain ⟨δ, hδ⟩ := rel_total_class hd hs f₂ hxv
      have h₁ : ArrowQuotientHom.rel hs (ArrowQuotientHom.comp hex hA hc n f₁) y e :=
        (ArrowQuotientHom.rel_comp hs hex hA hc n f₁ y e).mpr ⟨x, hnx, he⟩
      have h₂ : ArrowQuotientHom.rel hs (ArrowQuotientHom.comp hex hA hc n f₂) y δ :=
        (ArrowQuotientHom.rel_comp hs hex hA hc n f₂ y δ).mpr ⟨x, hnx, hδ⟩
      rw [e₁] at h₁
      rw [e₂] at h₂
      obtain ⟨x₁, hx₁, hx₁e⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc n' f₁ y e).mp h₁
      obtain ⟨x₂, hx₂, hx₂δ⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc n' f₂ y δ).mp h₂
      rw [rel_functional_class hs n' hx₁ hn'x'] at hx₁e
      rw [rel_functional_class hs n' hx₂ hn'x'] at hx₂δ
      rw [hinj x x' e δ he hδ hx₁e hx₂δ]
      exact hn'x'
    exact ArrowQuotientHom.rel_injective hs (funext fun y => funext fun x => propext
      ⟨dir m m' h₁ h₂ y x, dir m' m h₁.symm h₂.symm y x⟩)

/-- **A pullback by a decoder is a pullback cone in the owner's category, relative to every
object** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): the square is the cone's,
the mediator `r ∘ ⟨v, u⟩` and uniqueness are `IsPullback`'s, at every proof of the category's
hypotheses. -/
theorem isPullback_of_pullbackByDecoder (hι : arrowQuotientIdentityAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (hl : arrowQuotientClassLawsAt hι hex hA hc)
    (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) {E Γ Δ P : CaseSort S.Base}
    {p : ArrowQuotientHom E Γ} {σ : ArrowQuotientHom Δ Γ} {f₁ : ArrowQuotientHom P E}
    {f₂ : ArrowQuotientHom P Δ} {r : ArrowQuotientHom (.prod Δ E) P}
    (h : PullbackByDecoder hex hA hc hpc hpk p σ f₁ f₂ r) :
    ∃ c : (arrowQuotientCategoryOf hι hex hA hc hl).Cone p σ P, c.fst = f₁ ∧ c.snd = f₂ ∧
      (arrowQuotientCategoryOf hι hex hA hc hl).IsPullback (fun _ => True) c :=
  ⟨⟨f₁, f₂, h.1⟩, rfl, rfl, fun D _ dc =>
    ⟨ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.pair hpc hpk dc.snd dc.fst) r,
      h.2.1 D dc.fst dc.snd dc.comm, fun m' h₁ h₂ => h.2.2 D m' _
        (h₁.trans (h.2.1 D dc.fst dc.snd dc.comm).1.symm)
        (h₂.trans (h.2.1 D dc.fst dc.snd dc.comm).2.symm)⟩⟩

end Criterion

/-! ## The relations of TS's legs and decoders -/

section LegRelations

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **The relation of the retraction `[1, const_a] : E → 1 + 1`** (support; ledger S0.sequent):
`inl u ↦ u`, and `inr ⋆ ↦ inl ⋆` (#559's `rel_copair`, `ArrowQuotientHom.rel_id`, `rel_const`). -/
theorem rel_retract (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hι : arrowQuotientIdentityAt S)
    (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm)) (x y : Term signature) :
    ArrowQuotientHom.rel hs (retract hk hkc hι ha) x y ↔
      (∃ u, IsValue S (twoSort S) u ∧ x = inlTerm u ∧ y = u) ∨
        (x = inrTerm unitTerm ∧ y = inlTerm unitTerm) := by
  unfold retract
  rw [ArrowQuotientDistributive.rel_copair hs hk hkc]
  constructor
  · rintro (⟨u, rfl, h⟩ | ⟨u, rfl, h⟩)
    · obtain ⟨rfl, hu⟩ := (ArrowQuotientHom.rel_id hs hι _ u y).mp h
      exact .inl ⟨_, hu, rfl, rfl⟩
    · obtain ⟨hu, rfl⟩ := (rel_const hd hs ha (.inl .unit) u y).mp h
      rw [eq_unitTerm_of_isValue_one hu]
      exact .inr ⟨rfl, rfl⟩
  · rintro (⟨u, hu, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl ⟨_, rfl, (ArrowQuotientHom.rel_id hs hι _ _ _).mpr ⟨rfl, hu⟩⟩
    · exact .inr ⟨unitTerm, rfl, (rel_const hd hs ha (.inl .unit) unitTerm _).mpr ⟨.unit, rfl⟩⟩

/-- **The decoder along the identity relates `pair(δ, e)` to `e`** (support; ledger S0.sequent):
`rel_snd`. No choice. -/
theorem rel_decoderId (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hπ : ProjectionsAt S) {δ e : Term signature} (hδ : IsValue S (twoSort S) δ)
    (he : IsValue S (totalSort S) e) :
    ArrowQuotientHom.rel hs (decoderId hπ) (pairTerm δ e) e :=
  (rel_snd hd hs hπ _ _ _ _).mpr ⟨δ, e, rfl, hδ, he, rfl⟩

/-- **The decoder along `a` relates `pair(⋆, inl u)` to `u`** (support; ledger S0.sequent):
`π₂`, then the retraction (`rel_snd`, `rel_retract`, `ArrowQuotientHom.rel_comp`). -/
theorem rel_decoderA (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hι : arrowQuotientIdentityAt S)
    (hπ : ProjectionsAt S) (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm))
    {u : Term signature} (hu : IsValue S (twoSort S) u) :
    ArrowQuotientHom.rel hs (decoderA hk hkc hι hπ hex hA hc ha)
      (pairTerm unitTerm (inlTerm u)) u :=
  (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr ⟨inlTerm u,
    (rel_snd hd hs hπ _ _ _ _).mpr ⟨unitTerm, inlTerm u, rfl, .unit, .inl hu, rfl⟩,
    (rel_retract hd hs hk hkc hι ha _ _).mpr (.inl ⟨u, hu, rfl, rfl⟩)⟩

/-- **The decoder along `b` relates every value of `1 × E` to `⋆`** (support; ledger S0.sequent):
`rel_toUnit`. No choice. -/
theorem rel_decoderB (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hT : ToUnitAt S) {x : Term signature} (hx : IsValue S (.prod .one (totalSort S)) x) :
    ArrowQuotientHom.rel hs (decoderB hT) x unitTerm :=
  (rel_toUnit hd hs hT _ x unitTerm).mpr ⟨hx, rfl⟩

/-- **The relation of the kernel pair's leg `[ι₁ ∘ π₁, ι₂ ∘ π₁]`** (support; ledger S0.sequent):
`inl(pair(w, w')) ↦ inl w` and `inr(pair(⋆, ⋆)) ↦ inr ⋆` (#559's `rel_copair`,
`ArrowQuotientHom.rel_comp`, `rel_fst`, `rel_inl`, `rel_inr`). -/
theorem rel_kernelLeft (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hπ : ProjectionsAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (x e : Term signature) :
    ArrowQuotientHom.rel hs (kernelLeft hj hk hkc hπ hex hA hc) x e ↔
      (∃ w w', IsValue S (twoSort S) w ∧ IsValue S (twoSort S) w' ∧
          x = inlTerm (pairTerm w w') ∧ e = inlTerm w) ∨
        (x = inrTerm (pairTerm unitTerm unitTerm) ∧ e = inrTerm unitTerm) := by
  unfold kernelLeft
  rw [ArrowQuotientDistributive.rel_copair hs hk hkc]
  constructor
  · rintro (⟨u, rfl, h⟩ | ⟨u, rfl, h⟩)
    · obtain ⟨m, hm, hme⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc _ _ u e).mp h
      obtain ⟨b, c, rfl, hb, hc', hmb⟩ := (rel_fst hd hs hπ _ _ u m).mp hm
      subst hmb
      obtain ⟨-, rfl⟩ := (rel_inl hd hs hj _ _ m e).mp hme
      exact .inl ⟨m, c, hb, hc', rfl, rfl⟩
    · obtain ⟨m, hm, hme⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc _ _ u e).mp h
      obtain ⟨b, c, rfl, hb, hc', hmb⟩ := (rel_fst hd hs hπ _ _ u m).mp hm
      subst hmb
      obtain ⟨-, rfl⟩ := (rel_inr hd hs hj _ _ m e).mp hme
      rw [eq_unitTerm_of_isValue_one hb, eq_unitTerm_of_isValue_one hc']
      exact .inr ⟨rfl, rfl⟩
  · rintro (⟨w, w', hw, hw', rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl ⟨pairTerm w w', rfl, (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr
        ⟨w, (rel_fst hd hs hπ _ _ _ _).mpr ⟨w, w', rfl, hw, hw', rfl⟩,
          (rel_inl hd hs hj _ _ _ _).mpr ⟨hw, rfl⟩⟩⟩
    · exact .inr ⟨pairTerm unitTerm unitTerm, rfl,
        (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr
        ⟨unitTerm, (rel_fst hd hs hπ _ _ _ _).mpr ⟨unitTerm, unitTerm, rfl, .unit, .unit, rfl⟩,
          (rel_inr hd hs hj _ _ _ _).mpr ⟨.unit, rfl⟩⟩⟩

/-- **The relation of the kernel pair's leg `[ι₁ ∘ π₂, ι₂ ∘ π₂]`** (support; ledger S0.sequent):
`inl(pair(w, w')) ↦ inl w'` and `inr(pair(⋆, ⋆)) ↦ inr ⋆`. -/
theorem rel_kernelRight (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hπ : ProjectionsAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (x e : Term signature) :
    ArrowQuotientHom.rel hs (kernelRight hj hk hkc hπ hex hA hc) x e ↔
      (∃ w w', IsValue S (twoSort S) w ∧ IsValue S (twoSort S) w' ∧
          x = inlTerm (pairTerm w w') ∧ e = inlTerm w') ∨
        (x = inrTerm (pairTerm unitTerm unitTerm) ∧ e = inrTerm unitTerm) := by
  unfold kernelRight
  rw [ArrowQuotientDistributive.rel_copair hs hk hkc]
  constructor
  · rintro (⟨u, rfl, h⟩ | ⟨u, rfl, h⟩)
    · obtain ⟨m, hm, hme⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc _ _ u e).mp h
      obtain ⟨b, c, rfl, hb, hc', hmc⟩ := (rel_snd hd hs hπ _ _ u m).mp hm
      subst hmc
      obtain ⟨-, rfl⟩ := (rel_inl hd hs hj _ _ m e).mp hme
      exact .inl ⟨b, m, hb, hc', rfl, rfl⟩
    · obtain ⟨m, hm, hme⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc _ _ u e).mp h
      obtain ⟨b, c, rfl, hb, hc', hmc⟩ := (rel_snd hd hs hπ _ _ u m).mp hm
      subst hmc
      obtain ⟨-, rfl⟩ := (rel_inr hd hs hj _ _ m e).mp hme
      rw [eq_unitTerm_of_isValue_one hb, eq_unitTerm_of_isValue_one hc']
      exact .inr ⟨rfl, rfl⟩
  · rintro (⟨w, w', hw, hw', rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl ⟨pairTerm w w', rfl, (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr
        ⟨w', (rel_snd hd hs hπ _ _ _ _).mpr ⟨w, w', rfl, hw, hw', rfl⟩,
          (rel_inl hd hs hj _ _ _ _).mpr ⟨hw', rfl⟩⟩⟩
    · exact .inr ⟨pairTerm unitTerm unitTerm, rfl,
        (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr
        ⟨unitTerm, (rel_snd hd hs hπ _ _ _ _).mpr ⟨unitTerm, unitTerm, rfl, .unit, .unit, rfl⟩,
          (rel_inr hd hs hj _ _ _ _).mpr ⟨.unit, rfl⟩⟩⟩

/-- **The kernel pair's legs, read together on a value of the apex** (support; ledger
S0.sequent): `x = inl(pair(w, w'))` with `x ↦ inl w'` and `x ↦ inl w`, or `x = inr(pair(⋆, ⋆))`
with both legs to `inr ⋆` (`rel_kernelRight`, `rel_kernelLeft`, `pairTerm_inj`). No choice. -/
theorem kernel_legs_cases (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hπ : ProjectionsAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) {x e δ : Term signature}
    (h₁ : ArrowQuotientHom.rel hs (kernelRight hj hk hkc hπ hex hA hc) x e)
    (h₂ : ArrowQuotientHom.rel hs (kernelLeft hj hk hkc hπ hex hA hc) x δ) :
    (∃ w w', IsValue S (twoSort S) w ∧ IsValue S (twoSort S) w' ∧
        x = inlTerm (pairTerm w w') ∧ e = inlTerm w' ∧ δ = inlTerm w) ∨
      (x = inrTerm (pairTerm unitTerm unitTerm) ∧ e = inrTerm unitTerm ∧
        δ = inrTerm unitTerm) := by
  rcases (rel_kernelRight hd hs hj hk hkc hπ hex hA hc x e).mp h₁ with
    ⟨w, w', hw, hw', rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases (rel_kernelLeft hd hs hj hk hkc hπ hex hA hc _ δ).mp h₂ with
      ⟨v, v', -, -, h, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pairTerm_inj (inlTerm_inj h)
    exact .inl ⟨_, _, hw, hw', rfl, rfl, rfl⟩
  · exact absurd h inlTerm_ne_inrTerm
  · exact absurd h.symm inlTerm_ne_inrTerm
  · exact .inr ⟨rfl, rfl, rfl⟩

/-- **The kernel pair's decoder on the pullback set, at `a`** (support; ledger S0.sequent):
`pair(inl w, inl w') ↦ inl(pair(w, w'))`: #559's `undist` (`arrowRel_undistArrow`), the copairing's
first branch (`rel_copair`), the pairing (`rel_pair`) of `retract ∘ π₁` and `π₂`, and `ι₁`. -/
theorem rel_decoderKernel_a (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hs : arrowQuotientSeparationAt S) (hj : InjectionsAt S) (hk : CopairingsAt S)
    (hkc : CopairCongrAt S) (hι : arrowQuotientIdentityAt S) (hπ : ProjectionsAt S)
    (hpc : PairingClassesAt S) (hpk : PairingClosureAt S) (hu : UndistAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm))
    (hw : ConstAt S (.prod (totalSort S) .one) (kernelSort S)
      (inrTerm (pairTerm unitTerm unitTerm))) {w w' : Term signature}
    (hwv : IsValue S (twoSort S) w) (hw'v : IsValue S (twoSort S) w') :
    ArrowQuotientHom.rel hs (decoderKernel hj hk hkc hι hπ hpc hpk hu hex hA hc ha hw)
      (pairTerm (inlTerm w) (inlTerm w')) (inlTerm (pairTerm w w')) := by
  unfold decoderKernel
  refine (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr
    ⟨inlTerm (pairTerm (inlTerm w) w'), ?_, ?_⟩
  · exact (ArrowQuotientDistributive.arrowRel_undistArrow hd (totalSort S) (twoSort S) .one _ _).mpr
      (.inl ⟨inlTerm w, w', .inl hwv, hw'v, rfl, rfl⟩)
  · refine (ArrowQuotientDistributive.rel_copair hs hk hkc _ _ _ _).mpr
      (.inl ⟨pairTerm (inlTerm w) w', rfl, ?_⟩)
    refine (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr ⟨pairTerm w w', ?_,
      (rel_inl hd hs hj _ _ _ _).mpr ⟨.pair hwv hw'v, rfl⟩⟩
    refine (ArrowQuotientDistributive.rel_pair O K hd hs hpc hpk _ _ _ _).mpr
      ⟨w, w', rfl, ?_, (rel_snd hd hs hπ _ _ _ _).mpr ⟨inlTerm w, w', rfl, .inl hwv, hw'v, rfl⟩⟩
    exact (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr ⟨inlTerm w,
      (rel_fst hd hs hπ _ _ _ _).mpr ⟨inlTerm w, w', rfl, .inl hwv, hw'v, rfl⟩,
      (rel_retract hd hs hk hkc hι ha _ _).mpr (.inl ⟨w, hwv, rfl, rfl⟩)⟩

/-- **The kernel pair's decoder on the pullback set, at `b`** (support; ledger S0.sequent):
`pair(inr ⋆, inr ⋆) ↦ inr(pair(⋆, ⋆))`: #559's `undist`, the copairing's second branch, the
constant (`rel_const`). -/
theorem rel_decoderKernel_b (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S)
    (hι : arrowQuotientIdentityAt S) (hπ : ProjectionsAt S) (hpc : PairingClassesAt S)
    (hpk : PairingClosureAt S) (hu : UndistAt S) (hex : arrowQuotientExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) (hc : arrowQuotientCongrAt S)
    (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm))
    (hw : ConstAt S (.prod (totalSort S) .one) (kernelSort S)
      (inrTerm (pairTerm unitTerm unitTerm))) :
    ArrowQuotientHom.rel hs (decoderKernel hj hk hkc hι hπ hpc hpk hu hex hA hc ha hw)
      (pairTerm (inrTerm unitTerm) (inrTerm unitTerm))
      (inrTerm (pairTerm unitTerm unitTerm)) := by
  unfold decoderKernel
  refine (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr
    ⟨inrTerm (pairTerm (inrTerm unitTerm) unitTerm), ?_, ?_⟩
  · exact (ArrowQuotientDistributive.arrowRel_undistArrow hd (totalSort S) (twoSort S) .one _ _).mpr
      (.inr ⟨inrTerm unitTerm, unitTerm, .inr .unit, .unit, rfl, rfl⟩)
  · exact (ArrowQuotientDistributive.rel_copair hs hk hkc _ _ _ _).mpr
      (.inr ⟨pairTerm (inrTerm unitTerm) unitTerm, rfl,
        (rel_const hd hs hw (.inr (.pair .unit .unit)) _ _).mpr ⟨.pair (.inr .unit) .unit, rfl⟩⟩)

end LegRelations

/-! ## TS's key lemma, and the four pullbacks -/

section Pullbacks

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **TS's key lemma along the identity** (generated; ledger G1.comp, given S0.* and S1.syntax):
the apex `E` with the legs `1_E` and `p`: a value `e` goes to `(e, p e)`, and the pairs
`(e, δ)` with `p e = δ` are reached once (`ArrowQuotientHom.rel_id`). -/
theorem apexValues_id (hs : arrowQuotientSeparationAt S) (hι : arrowQuotientIdentityAt S)
    (hp : DisplayAt S) :
    ApexValues hs (display hp) (ArrowQuotientHom.id hι (twoSort S))
      (ArrowQuotientHom.id hι (totalSort S)) (display hp) := by
  refine ⟨fun x e δ h₁ h₂ => ?_, fun e δ z h₁ h₂ => ?_, fun x x' e δ h₁ _ h₁' _ => ?_⟩
  · obtain ⟨rfl, -⟩ := (ArrowQuotientHom.rel_id hs hι _ x e).mp h₁
    exact ⟨δ, h₂, (ArrowQuotientHom.rel_id hs hι _ δ δ).mpr
      ⟨rfl, (rel_isValue_class hs _ h₂).2⟩⟩
  · obtain ⟨rfl, -⟩ := (ArrowQuotientHom.rel_id hs hι _ δ z).mp h₂
    exact ⟨e, (ArrowQuotientHom.rel_id hs hι _ e e).mpr ⟨rfl, (rel_isValue_class hs _ h₁).1⟩, h₁⟩
  · obtain ⟨rfl, -⟩ := (ArrowQuotientHom.rel_id hs hι _ x e).mp h₁
    obtain ⟨rfl, -⟩ := (ArrowQuotientHom.rel_id hs hι _ x' x).mp h₁'
    rfl

/-- **`pullbackAlongIdentity`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire): TS's key lemma (`apexValues_id`); the decoder `π₂` sends `(δ, e)` with `p e = δ` to `e`
(`rel_decoderId`); so a pullback by it (`pullbackByDecoder_of_values`), and a pullback cone
(`isPullback_of_pullbackByDecoder`). -/
theorem pullbackAlongIdentity_holds : pullbackAlongIdentity := by
  intro S O K d hd hs hι hex hA hc hl hπ hpc hpk hp
  have hv := apexValues_id hs hι hp
  have hpb : PullbackByDecoder hex hA hc hpc hpk (display hp) (ArrowQuotientHom.id hι (twoSort S))
      (ArrowQuotientHom.id hι (totalSort S)) (display hp) (decoderId hπ) :=
    pullbackByDecoder_of_values O K hd hs hex hA hc hpc hpk hv fun e δ z h₁ h₂ => by
      obtain ⟨rfl, -⟩ := (ArrowQuotientHom.rel_id hs hι _ δ z).mp h₂
      have he := (rel_isValue_class hs _ h₁).1
      exact ⟨e, rel_decoderId hd hs hπ (rel_isValue_class hs _ h₁).2 he,
        (ArrowQuotientHom.rel_id hs hι _ e e).mpr ⟨rfl, he⟩, h₁⟩
  exact ⟨hv, hpb, isPullback_of_pullbackByDecoder hι hex hA hc hl hpc hpk hpb⟩

/-- **TS's key lemma along the point `a`** (generated; ledger G1.comp, given S0.* and S1.syntax):
the apex `1 + 1` with the legs `ι₁` and `1 + 1 → 1`: a value `u` goes to `(inl u, ⋆)`, and the
pairs `(e, ⋆)` with `p e = a` are the `(inl u, ⋆)` (`rel_display_a`), reached once. -/
theorem apexValues_a (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hT : ToUnitAt S) (hj : InjectionsAt S) (hp : DisplayAt S)
    (ha : ConstAt S .one (twoSort S) (inlTerm unitTerm)) :
    ApexValues hs (display hp) (const ha) (ArrowQuotientUniversal.inl hj (twoSort S) .one)
      (ArrowQuotientUniversal.toUnit hT (twoSort S)) := by
  have hav : IsValue S (twoSort S) (inlTerm unitTerm) := .inl .unit
  refine ⟨fun x e δ h₁ h₂ => ?_, fun e δ z h₁ h₂ => ?_, fun x x' e δ h₁ _ h₁' _ => ?_⟩
  · obtain ⟨hx, rfl⟩ := (rel_inl hd hs hj _ _ x e).mp h₁
    obtain ⟨-, rfl⟩ := (rel_toUnit hd hs hT _ x δ).mp h₂
    exact ⟨inlTerm unitTerm, (rel_display_a hd hs hp _).mpr ⟨x, hx, rfl⟩,
      (rel_const hd hs ha hav _ _).mpr ⟨.unit, rfl⟩⟩
  · obtain ⟨hδ, rfl⟩ := (rel_const hd hs ha hav δ z).mp h₂
    obtain ⟨u, hu, rfl⟩ := (rel_display_a hd hs hp e).mp h₁
    exact ⟨u, (rel_inl hd hs hj _ _ u _).mpr ⟨hu, rfl⟩,
      (rel_toUnit hd hs hT _ u δ).mpr ⟨hu, eq_unitTerm_of_isValue_one hδ⟩⟩
  · obtain ⟨-, rfl⟩ := (rel_inl hd hs hj _ _ x e).mp h₁
    obtain ⟨-, h⟩ := (rel_inl hd hs hj _ _ x' _).mp h₁'
    exact inlTerm_inj h

/-- **TS's key lemma along the point `b`** (generated; ledger G1.comp, given S0.* and S1.syntax):
the apex `1` with the legs `ι₂` and `1 → 1`: `⋆` goes to `(inr ⋆, ⋆)`, the only pair `(e, ⋆)` with
`p e = b` (`rel_display_b`). -/
theorem apexValues_b (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hT : ToUnitAt S) (hj : InjectionsAt S) (hp : DisplayAt S)
    (hb : ConstAt S .one (twoSort S) (inrTerm unitTerm)) :
    ApexValues hs (display hp) (const hb) (ArrowQuotientUniversal.inr hj (twoSort S) .one)
      (ArrowQuotientUniversal.toUnit hT .one) := by
  have hbv : IsValue S (twoSort S) (inrTerm unitTerm) := .inr .unit
  refine ⟨fun x e δ h₁ h₂ => ?_, fun e δ z h₁ h₂ => ?_, fun x x' e δ h₁ _ h₁' _ => ?_⟩
  · obtain ⟨hx, rfl⟩ := (rel_inr hd hs hj _ _ x e).mp h₁
    obtain ⟨-, rfl⟩ := (rel_toUnit hd hs hT _ x δ).mp h₂
    rw [eq_unitTerm_of_isValue_one hx]
    exact ⟨inrTerm unitTerm, (rel_display_b hd hs hp _).mpr rfl,
      (rel_const hd hs hb hbv _ _).mpr ⟨.unit, rfl⟩⟩
  · obtain ⟨hδ, rfl⟩ := (rel_const hd hs hb hbv δ z).mp h₂
    obtain rfl := (rel_display_b hd hs hp e).mp h₁
    exact ⟨unitTerm, (rel_inr hd hs hj _ _ _ _).mpr ⟨.unit, rfl⟩,
      (rel_toUnit hd hs hT _ _ δ).mpr ⟨.unit, eq_unitTerm_of_isValue_one hδ⟩⟩
  · obtain ⟨hx, -⟩ := (rel_inr hd hs hj _ _ x e).mp h₁
    obtain ⟨hx', -⟩ := (rel_inr hd hs hj _ _ x' e).mp h₁'
    rw [eq_unitTerm_of_isValue_one hx, eq_unitTerm_of_isValue_one hx']

/-- **`pullbackAlongPoints`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire): TS's key lemma along each point (`apexValues_a`, `apexValues_b`); the decoders send the
pullback set's pairs to their values (`rel_decoderA`, `rel_decoderB`); so pullbacks by them
(`pullbackByDecoder_of_values`), and pullback cones (`isPullback_of_pullbackByDecoder`). -/
theorem pullbackAlongPoints_holds : pullbackAlongPoints := by
  intro S O K d hd hs hι hex hA hc hl hT hj hk hkc hπ hpc hpk hp ha hb
  have hav : IsValue S (twoSort S) (inlTerm unitTerm) := .inl .unit
  have hbv : IsValue S (twoSort S) (inrTerm unitTerm) := .inr .unit
  have hva := apexValues_a hd hs hT hj hp ha
  have hvb := apexValues_b hd hs hT hj hp hb
  have hpa : PullbackByDecoder hex hA hc hpc hpk (display hp) (const ha)
      (ArrowQuotientUniversal.inl hj (twoSort S) .one)
      (ArrowQuotientUniversal.toUnit hT (twoSort S)) (decoderA hk hkc hι hπ hex hA hc ha) :=
    pullbackByDecoder_of_values O K hd hs hex hA hc hpc hpk hva fun e δ z h₁ h₂ => by
      obtain ⟨hδ, rfl⟩ := (rel_const hd hs ha hav δ z).mp h₂
      obtain ⟨u, hu, rfl⟩ := (rel_display_a hd hs hp e).mp h₁
      rw [eq_unitTerm_of_isValue_one hδ]
      exact ⟨u, rel_decoderA hd hs hk hkc hι hπ hex hA hc ha hu,
        (rel_inl hd hs hj _ _ u _).mpr ⟨hu, rfl⟩, (rel_toUnit hd hs hT _ u _).mpr ⟨hu, rfl⟩⟩
  have hpb : PullbackByDecoder hex hA hc hpc hpk (display hp) (const hb)
      (ArrowQuotientUniversal.inr hj (twoSort S) .one)
      (ArrowQuotientUniversal.toUnit hT .one) (decoderB hT) :=
    pullbackByDecoder_of_values O K hd hs hex hA hc hpc hpk hvb fun e δ z h₁ h₂ => by
      obtain ⟨hδ, rfl⟩ := (rel_const hd hs hb hbv δ z).mp h₂
      obtain rfl := (rel_display_b hd hs hp e).mp h₁
      rw [eq_unitTerm_of_isValue_one hδ]
      exact ⟨unitTerm, rel_decoderB hd hs hT (.pair .unit (.inr .unit)),
        (rel_inr hd hs hj _ _ _ _).mpr ⟨.unit, rfl⟩, (rel_toUnit hd hs hT _ _ _).mpr ⟨.unit, rfl⟩⟩
  exact ⟨⟨hva, hpa, isPullback_of_pullbackByDecoder hι hex hA hc hl hpc hpk hpa⟩,
    hvb, hpb, isPullback_of_pullbackByDecoder hι hex hA hc hl hpc hpk hpb⟩

/-- **TS's key lemma for the kernel pair** (generated; ledger G1.comp, given S0.*, S1.syntax and
S1.wire): the apex `(1 + 1) × (1 + 1) + 1 × 1` with the legs `kernelRight` and `kernelLeft`: a
value `inl(pair(w, w'))` goes to `(inl w', inl w)`, `inr(pair(⋆, ⋆))` to `(inr ⋆, inr ⋆)`
(`kernel_legs_cases`); these are the pairs with `p e = p δ` (`rel_display_cases`), each reached
once. -/
theorem apexValues_kernel (hd : ∀ s, IsValue S s (d s)) (hs : arrowQuotientSeparationAt S)
    (hj : InjectionsAt S) (hk : CopairingsAt S) (hkc : CopairCongrAt S) (hπ : ProjectionsAt S)
    (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) (hp : DisplayAt S) :
    ApexValues hs (display hp) (display hp) (kernelRight hj hk hkc hπ hex hA hc)
      (kernelLeft hj hk hkc hπ hex hA hc) := by
  refine ⟨fun x e δ h₁ h₂ => ?_, fun e δ z h₁ h₂ => ?_, fun x x' e δ h₁ h₂ h₁' h₂' => ?_⟩
  · rcases kernel_legs_cases hd hs hj hk hkc hπ hex hA hc h₁ h₂ with
      ⟨w, w', hw, hw', rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨inlTerm unitTerm, (rel_display_a hd hs hp _).mpr ⟨w', hw', rfl⟩,
        (rel_display_a hd hs hp _).mpr ⟨w, hw, rfl⟩⟩
    · exact ⟨inrTerm unitTerm, (rel_display_b hd hs hp _).mpr rfl,
        (rel_display_b hd hs hp _).mpr rfl⟩
  · rcases rel_display_cases hd hs hp h₁ with ⟨w', hw', rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := (rel_display_a hd hs hp δ).mp h₂
      exact ⟨inlTerm (pairTerm w w'),
        (rel_kernelRight hd hs hj hk hkc hπ hex hA hc _ _).mpr (.inl ⟨w, w', hw, hw', rfl, rfl⟩),
        (rel_kernelLeft hd hs hj hk hkc hπ hex hA hc _ _).mpr (.inl ⟨w, w', hw, hw', rfl, rfl⟩)⟩
    · obtain rfl := (rel_display_b hd hs hp δ).mp h₂
      exact ⟨inrTerm (pairTerm unitTerm unitTerm),
        (rel_kernelRight hd hs hj hk hkc hπ hex hA hc _ _).mpr (.inr ⟨rfl, rfl⟩),
        (rel_kernelLeft hd hs hj hk hkc hπ hex hA hc _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
  · rcases kernel_legs_cases hd hs hj hk hkc hπ hex hA hc h₁ h₂ with
      ⟨w, w', -, -, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases kernel_legs_cases hd hs hj hk hkc hπ hex hA hc h₁' h₂' with
        ⟨v, v', -, -, rfl, h₃, h₄⟩ | ⟨rfl, h₃, h₄⟩
    · rw [inlTerm_inj h₃, inlTerm_inj h₄]
    · exact absurd h₃ inlTerm_ne_inrTerm
    · exact absurd h₃.symm inlTerm_ne_inrTerm
    · rfl

/-- **`kernelPair`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax and S1.wire): TS's
key lemma (`apexValues_kernel`); the decoder sends `(inl w, inl w')` to `inl(pair(w, w'))` and
`(inr ⋆, inr ⋆)` to `inr(pair(⋆, ⋆))` (`rel_decoderKernel_a`, `rel_decoderKernel_b`), the pairs of
the pullback set (`rel_display_cases`); so a pullback by it, and a pullback cone. -/
theorem kernelPair_holds : kernelPair := by
  intro S O K d hd hs hι hex hA hc hl hj hk hkc hπ hpc hpk hu hp ha hw
  have hv := apexValues_kernel hd hs hj hk hkc hπ hex hA hc hp
  have hpb : PullbackByDecoder hex hA hc hpc hpk (display hp) (display hp)
      (kernelRight hj hk hkc hπ hex hA hc) (kernelLeft hj hk hkc hπ hex hA hc)
      (decoderKernel hj hk hkc hι hπ hpc hpk hu hex hA hc ha hw) :=
    pullbackByDecoder_of_values O K hd hs hex hA hc hpc hpk hv fun e δ z h₁ h₂ => by
      rcases rel_display_cases hd hs hp h₁ with ⟨w', hw', rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨w, hwv, rfl⟩ := (rel_display_a hd hs hp δ).mp h₂
        exact ⟨inlTerm (pairTerm w w'),
          rel_decoderKernel_a O K hd hs hj hk hkc hι hπ hpc hpk hu hex hA hc ha hw hwv hw',
          (rel_kernelRight hd hs hj hk hkc hπ hex hA hc _ _).mpr
            (.inl ⟨w, w', hwv, hw', rfl, rfl⟩),
          (rel_kernelLeft hd hs hj hk hkc hπ hex hA hc _ _).mpr
            (.inl ⟨w, w', hwv, hw', rfl, rfl⟩)⟩
      · obtain rfl := (rel_display_b hd hs hp δ).mp h₂
        exact ⟨inrTerm (pairTerm unitTerm unitTerm),
          rel_decoderKernel_b hd hs hj hk hkc hι hπ hpc hpk hu hex hA hc ha hw,
          (rel_kernelRight hd hs hj hk hkc hπ hex hA hc _ _).mpr (.inr ⟨rfl, rfl⟩),
          (rel_kernelLeft hd hs hj hk hkc hπ hex hA hc _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
  exact ⟨hv, hpb, isPullback_of_pullbackByDecoder hι hex hA hc hl hpc hpk hpb⟩

/-- **`pullbacksHMGU`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and
L.hMGU): `arrowQuotientCategory O K hd hMGU` is `arrowQuotientCategoryOf` at the owner's proofs
(`arrowQuotientIdentity_at`, `arrowQuotientExecutions_at`, `arrowQuotientLemmaA_at`,
`arrowQuotientCongr_at`, `arrowQuotientClassLaws_at`), where the three statements above hold with
#555's and #559's proofs of what the operations read, the pairings on the classes from `HMGU`
(`pairingClasses_of_pairings`, `pairings_at`). -/
theorem pullbacksHMGU_holds : pullbacksHMGU := by
  intro S O K d hd hMGU hp ha hb
  have hs := arrowQuotientSeparation_at O
  have hι := arrowQuotientIdentity_at hd
  have hex := arrowQuotientExecutions_at (S := S) hMGU
  have hA := arrowQuotientLemmaA_at O K hd
  have hc := arrowQuotientCongr_at O K hd
  have hl := arrowQuotientClassLaws_at hι hex hA hc (arrowQuotientUnits_at O K hd)
    (arrowQuotientAssoc_at O K hd)
  have hT := ArrowQuotientUniversal.caseArrow_toUnitArrow hd
  have hj := ArrowQuotientUniversal.injections_at hd
  have hk := ArrowQuotientUniversal.copairings_at hd
  have hkc := ArrowQuotientUniversal.copairCongr_at O hd
  have hπ := ArrowQuotientUniversal.projections_at hd
  have hpc := ArrowQuotientUniversal.pairingClasses_of_pairings
    (ArrowQuotientUniversal.pairings_at hMGU O K hd)
  have hpk := ArrowQuotientUniversal.pairingClosure_at O K hd
  have hu := ArrowQuotientDistributive.undist_at hd
  have hw : ConstAt S (.prod (totalSort S) .one) (kernelSort S)
      (inrTerm (pairTerm unitTerm unitTerm)) :=
    CoproductContexts.caseArrow_constArrow_at hd rfl rfl (.inr (.pair .unit .unit))
  obtain ⟨-, -, c₁, -, -, h₁⟩ :=
    pullbackAlongIdentity_holds S O K d hd hs hι hex hA hc hl hπ hpc hpk hp
  obtain ⟨⟨-, -, c₂, -, -, h₂⟩, -, -, c₃, -, -, h₃⟩ :=
    pullbackAlongPoints_holds S O K d hd hs hι hex hA hc hl hT hj hk hkc hπ hpc hpk hp ha hb
  obtain ⟨-, -, c₄, -, -, h₄⟩ :=
    kernelPair_holds S O K d hd hs hι hex hA hc hl hj hk hkc hπ hpc hpk hu hp ha hw
  exact ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩⟩

end Pullbacks

/-! ## TS's recogniser, and the pieces of `D ∘ (σ × q)` -/

section Pieces

variable {S : SortSignature} {d : CaseSort S.Base → Term signature}

/-- **`D`'s star is typed at `⊢ (B × B)^⊥, 1`** (support; ledger S0.universe): under `z : B`, #555's
context `projArrowCtx B B`, its guard `pair(z, z)` is in `T_{B × B}` and its output `⋆` in `T_1`
(`twoRayStar_rayTyped`). No choice. -/
theorem recogniser_typed (hd : ∀ s, IsValue S s (d s)) {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {B : CaseSort S.Base} (ha : κ a = some (.prod B B)) (hb : κ b = some .one) :
    Typed S (arrowLocation κ a b) recogniser := fun k st hst => by
  obtain ⟨rfl, rfl⟩ := twoRayStar_apply hst
  exact ⟨ArrowQuotientUniversal.projArrowCtx B B, twoRayStar_rayTyped ha hb
    (.pair (.var ⟨rfl, ⟨d B, hd B⟩⟩) (.var ⟨rfl, ⟨d B, hd B⟩⟩)) .unit⟩

/-- **`D` is a per-star arrow `B × B → 1`** (support; ledger S0.sequent): one star, typed
(`recogniser_typed`), of the arrow shape (`arrowShape_twoRayStar`). No choice. -/
theorem recogniser_perStar (hd : ∀ s, IsValue S s (d s)) {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {B : CaseSort S.Base} (ha : κ a = some (.prod B B)) (hb : κ b = some .one) :
    PerStarArrow κ a b recogniser :=
  ⟨⟨1, fun k hk => by rw [twoRayStar_isSome hk]; decide⟩, recogniser_typed hd ha hb,
    arrowShape_twoRayStar⟩

/-- **`D` is R_c-shaped** (support; ledger S0.sequent): one star, so no two guards to unify
(`rcShaped_of_arrowShape`). No choice. -/
theorem recogniser_rcShaped (hd : ∀ s, IsValue S s (d s)) {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {B : CaseSort S.Base} (ha : κ a = some (.prod B B)) (hb : κ b = some .one) :
    RcShaped κ (arrowPlacement a b) recogniser :=
  rcShaped_of_arrowShape ha hb arrowShape_twoRayStar (recogniser_typed hd ha hb)
    ⟨1, fun k hk => by rw [twoRayStar_isSome hk]; decide⟩ ⟨0, rfl⟩ fun hne h h' =>
      absurd ((twoRayStar_rayRef h).1.trans (twoRayStar_rayRef h').1.symm) hne

/-- **`D` is determinate** (support; ledger S0.sequent): its output `⋆` has no variable
(`determinate_iff_outputs`). No choice. -/
theorem recogniser_determinate (hd : ∀ s, IsValue S s (d s))
    {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {B : CaseSort S.Base}
    (ha : κ a = some (.prod B B)) (hb : κ b = some .one) :
    Determinate (arrowLocation κ a b) (arrowPlacement a b) recogniser := by
  refine (determinate_iff_outputs ha hb (recogniser_rcShaped hd ha hb)).mpr ?_
  intro k p q π u _ hq x hx
  rcases (twoRayStar_rayRef hq).2 with ⟨-, he⟩ | ⟨-, he⟩
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact (InTWith.exists_of_hasVar (InTWith.unit : IsValue S .one unitTerm) hx).elim
      fun _ h => h.elim

/-- **The relation of `D`: the diagonal, to `⋆`** (support; ledger S0.sequent): `pair(w, w) ↦ ⋆`
for the closed values `w` of `B`, and nothing else (`arrowRel_twoRayStar_inv`,
`arrowRel_twoRayStar`, #555's `closedSorted_projArrowCtx`). No choice. -/
theorem arrowRel_recogniser (hd : ∀ s, IsValue S s (d s)) (B : CaseSort S.Base)
    (x z : Term signature) :
    arrowQuotientRel (.prod B B) .one recogniser x z ↔
      ∃ w, IsValue S B w ∧ x = pairTerm w w ∧ z = unitTerm := by
  have hg := ground_of_isValue (InTWith.unit : IsValue S .one unitTerm)
  constructor
  · intro h
    have hv := (ArrowQuotientUniversal.isValue_of_rel h).1
    obtain ⟨σ, rfl, rfl⟩ := arrowRel_twoRayStar_inv h
    rw [subst_pairTerm] at hv ⊢
    exact ⟨_, (InTWith.prod_pairTerm_inv hv).1, rfl,
      LocalisedStellar.subst_eq_self_of_ground hg σ⟩
  · rintro ⟨w, hw, rfl, rfl⟩
    have h := arrowRel_twoRayStar (κ := arrowQuotientTyping (.prod B B) .one) (a := 0) (b := 1)
      (s := pairTerm X X) (t := unitTerm) rfl rfl (Γ := ArrowQuotientUniversal.projArrowCtx B B)
      (.pair (.var ⟨rfl, ⟨d B, hd B⟩⟩) (.var ⟨rfl, ⟨d B, hd B⟩⟩)) .unit
      (ArrowQuotientUniversal.closedSorted_projArrowCtx hw hw)
    rw [subst_pairTerm, LocalisedStellar.subst_eq_self_of_ground hg] at h
    exact h

/-- **`D` is no member at a sort with two distinct values** (generated; ledger G1.comp, given S0.*
and S1.syntax): a member is exhaustive (IC6 over any signature, `arrowSequent_iff_exhaustiveAt_at`),
and `pair(w, w')` is related by `D` to nothing (`arrowRel_recogniser`, `pairTerm_inj`). -/
theorem recogniser_not_member (hd : ∀ s, IsValue S s (d s)) {B : CaseSort S.Base}
    {w w' : Term signature} (hw : IsValue S B w) (hw' : IsValue S B w') (hne : w ≠ w') :
    ¬ arrowSequent (arrowQuotientTyping (.prod B B) .one) 0 1 recogniser := by
  intro hm
  obtain ⟨z, hz⟩ := (exhaustiveAt_iff_arrowRel arrowShape_twoRayStar).mp
    ((arrowSequent_iff_exhaustiveAt_at hd rfl rfl (recogniser_rcShaped hd rfl rfl)).mp hm)
    (pairTerm w w') (.pair hw hw')
  obtain ⟨u, -, h, -⟩ := (arrowRel_recogniser hd B _ z).mp hz
  obtain ⟨h₁, h₂⟩ := pairTerm_inj h
  exact hne (h₁.trans h₂.symm)

/-- **`recogniserSupplied`, proved** (generated; ledger G1.comp, given S0.* and S1.syntax): a
per-star arrow (`recogniser_perStar`), R_c-shaped and determinate (`recogniser_rcShaped`,
`recogniser_determinate`), with the diagonal for relation (`arrowRel_recogniser`), and no member,
so no case-defined arrow, at a sort with two distinct values (`recogniser_not_member`). -/
theorem recogniserSupplied_holds : recogniserSupplied := fun _ _ hd _ =>
  ⟨recogniser_perStar hd rfl rfl,
    ⟨recogniser_rcShaped hd rfl rfl, recogniser_determinate hd rfl rfl⟩,
    arrowRel_recogniser hd _, fun _ _ hw hw' hne =>
      ⟨recogniser_not_member hd hw hw' hne, fun h => recogniser_not_member hd hw hw' hne h.2⟩⟩

/-- **The class `⟨σ ∘ π₁, q ∘ π₂⟩` has the joint relation** (generated; ledger G1.comp, given S0.*,
S1.syntax and S1.wire): where Result S holds, at every proof of the statements that its operations
read, `pair(δ, x) ↦ pair(σ δ, q x)` (#559's `rel_pair`, `ArrowQuotientHom.rel_comp`, `rel_fst`,
`rel_snd`). Its representatives are TS's joint splits, up to `≃_c`. -/
theorem jointSplit_rel (O : SortOracle S) (K : SortCode S) (hd : ∀ s, IsValue S s (d s))
    (hs : arrowQuotientSeparationAt S) (hπ : ProjectionsAt S) (hpc : PairingClassesAt S)
    (hpk : PairingClosureAt S) (hex : arrowQuotientExecutionsAt S) (hA : arrowQuotientLemmaAAt S)
    (hc : arrowQuotientCongrAt S) {Δ X B : CaseSort S.Base} (σ : ArrowQuotientHom Δ B)
    (q : ArrowQuotientHom X B) (y z : Term signature) :
    ArrowQuotientHom.rel hs (ArrowQuotientUniversal.pair hpc hpk
        (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.fst hπ Δ X) σ)
        (ArrowQuotientHom.comp hex hA hc (ArrowQuotientUniversal.snd hπ Δ X) q)) y z ↔
      JointRel hs σ q y z := by
  rw [ArrowQuotientDistributive.rel_pair O K hd hs hpc hpk]
  constructor
  · rintro ⟨e₁, e₂, rfl, h₁, h₂⟩
    obtain ⟨m, hm, hmσ⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc _ _ y e₁).mp h₁
    obtain ⟨b, c, hy, -, -, hmb⟩ := (rel_fst hd hs hπ _ _ y m).mp hm
    obtain ⟨m', hm', hm'q⟩ := (ArrowQuotientHom.rel_comp hs hex hA hc _ _ y e₂).mp h₂
    obtain ⟨b', c', hy', -, -, hmc⟩ := (rel_snd hd hs hπ _ _ y m').mp hm'
    obtain ⟨-, hcc⟩ := pairTerm_inj (hy.symm.trans hy')
    refine ⟨b, c, e₁, e₂, hy, rfl, ?_, ?_⟩
    · rw [← hmb]
      exact hmσ
    · rw [hcc, ← hmc]
      exact hm'q
  · rintro ⟨δ, x, w, w', rfl, rfl, hσ, hq⟩
    have hδ := (rel_isValue_class hs σ hσ).1
    have hx := (rel_isValue_class hs q hq).1
    exact ⟨w, w', rfl, (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr
        ⟨δ, (rel_fst hd hs hπ _ _ _ _).mpr ⟨δ, x, rfl, hδ, hx, rfl⟩, hσ⟩,
      (ArrowQuotientHom.rel_comp hs hex hA hc _ _ _ _).mpr
        ⟨x, (rel_snd hd hs hπ _ _ _ _).mpr ⟨δ, x, rfl, hδ, hx, rfl⟩, hq⟩⟩

/-- **`pieces`, proved** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU):
the joint relation on the classes (`jointSplit_rel`); for a representative `J` with it, read at the
typing `[Δ × X, B × B, 1]`, `J` is a per-star arrow with a star (`perStarArrow_of_rcShaped`,
`exists_occurs_of_rcShaped`) and so is `D` (`recogniser_perStar`); the base's per-star composition
(`composite_perStarArrows_at`) gives the existence with `HMGU`, every execution a per-star arrow
with the relational composite, the diagonal through `D` (`arrowRel_recogniser`), and the
occurrences one to one the solvable pairs. -/
theorem pieces_holds : pieces := by
  intro S O K d hd hs Δ X B σ q
  refine ⟨fun hπ hpc hpk hex hA hc y z => jointSplit_rel O K hd hs hπ hpc hpk hex hA hc σ q y z,
    fun J hJ => ?_⟩
  let κ : Nat → Option (CaseSort S.Base) := fun n => [.prod Δ X, .prod B B, .one][n]?
  have h0 : κ 0 = some (.prod Δ X) := rfl
  have h1 : κ 1 = some (.prod B B) := rfl
  have h2 : κ 2 = some .one := rfl
  have hfs := ((arrowQuotientCaseArrow_typing_iff h0 h1).mpr J.2).1.toRcShaped
  obtain ⟨hexist, hall⟩ := composite_perStarArrows_at O K hd h0 h1 h2
    (perStarArrow_of_rcShaped h0 hfs) (exists_occurs_of_rcShaped hfs)
    (recogniser_perStar hd h1 h2) ⟨0, rfl⟩
  refine ⟨fun hMGU => ?_, fun E hE => ?_⟩
  · obtain ⟨E, hE⟩ := hexist hMGU _ _ compositeRelocations_root
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  · obtain ⟨hEp, hrel, pairOf, hinj, hsolv, -⟩ := hall E hE
    refine ⟨⟨hEp.support, by rw [← arrowQuotientLocation_typing h0 h2]; exact hEp.typed,
      hEp.shape⟩, fun y z => ?_, pairOf, hinj, hsolv⟩
    have hyz := hrel y z
    rw [arrowQuotientLocation_typing h0 h2, arrowQuotientLocation_typing h0 h1,
      arrowQuotientLocation_typing h1 h2] at hyz
    refine hyz.trans ⟨fun ⟨m, hJm, hDm⟩ => ?_, fun ⟨δ, x, w, hy, hσ, hq, hz⟩ => ?_⟩
    · obtain ⟨δ, x, w, w', hy, hm, hσ, hq⟩ := (hJ y m).mp hJm
      obtain ⟨u, -, h, hz⟩ := (arrowRel_recogniser hd B m z).mp hDm
      obtain ⟨h₁, h₂⟩ := pairTerm_inj (hm.symm.trans h)
      exact ⟨δ, x, w, hy, hσ, by rw [h₁, ← h₂]; exact hq, hz⟩
    · exact ⟨pairTerm w w, (hJ y _).mpr ⟨δ, x, w, w, hy, rfl, hσ, hq⟩,
        (arrowRel_recogniser hd B _ z).mpr ⟨w, (rel_isValue_class hs σ hσ).2, rfl, hz⟩⟩

end Pieces

end FibreComprehension

end TranscendentalSyntax.MLL.CaseTyped
