import Experiments.CaseTyped.FibreComprehension
import Experiments.CaseTyped.ArrowQuotientDistributiveProofs

/-!
# R_c⁺: the empty-fibre obstruction, and a nonconstant family with its pullbacks, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.FibreComprehension` at the quotient owner, over any sort signature `S` with the raw
signature of terms fixed: the review of #559's items 4 and 6 (6178183346).

(Header to be completed with the proofs.)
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

end FibreComprehension

end TranscendentalSyntax.MLL.CaseTyped
