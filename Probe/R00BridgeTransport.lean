import Probe.R00BridgeStatements

/-!
# Research probe (#58, C3): the bridge from `Fam_×(M)` to `C`, the transports

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

Proofs of the transported statements of `Probe/R00BridgeStatements.lean`: the transfer
`CarrableTransferStatement`, and agent L4's F3.4, F3.6 and F3.7 (`Probe/FamMCarrable.lean`,
`Probe/FamMZero.lean`) read in `C`. The basic statements of that file are not proved here. Each
theorem takes the ones it uses as arguments, and its name ends in `_of`.
- `HomFamHomBijectionStatement`, `HomFamHomFunctorStatement`: L2's `FamHom` is L4's `Hom`.
- `CtxOfListStatement`: every object of L4's `Fam_×(M)` is a `ctxOfList (b₀ :: bs)`.
- `ReusableIsoFamObjStatement`: every reusable object is isomorphic to a `famObj (i :: l)`.
- `MIffInMStatement`, for the statements that do not quantify over it.
- `EveryObjectReusableStatement` and `FamGroundSigmaMatchesStatement`, for the core of F3.7 only.

**The method.** The category theory is proved once, for a category given as data (`bt_Cat`), and
read in three instances: L2's `Fam_×(M)` on all lists (`bt_famCat`), L4's on all families
(`bt_l4Cat`), and `C` (`bt_cCat`).
- Cones, pullbacks relative to a class of stages, carrability, weak pullbacks and products
  (`bt_Cat.Cone`, `bt_Cat.IsPullback`, `bt_Cat.HasPullback`, `bt_Cat.Carrable`, `bt_Cat.Weak`,
  `bt_Cat.IsProd`) are L4's definitions, field for field. `C`'s notions of
  `Probe/R00BridgeStatements.lean` and L4's are these, up to the structures (`bt_cCarrable_iff`,
  `bt_l4Carrable_iff` and the other bridges).
- The invariance under isomorphisms. Of the stages: `bt_Cat.Reach Ob Ob'` says that every object
  of `Ob` is isomorphic to one of `Ob'`. With `Reach` both ways, carrability and having a pullback
  do not depend on the class (`Carrable.mono`, `HasPullback.mono`); one way suffices for the
  absence of cones, for weak pullbacks and for products (`NoCone.mono`, `NoWeak.mono`,
  `IsProd.mono`). Of a cospan's two sources and its target: `bt_Cat.CospanEquiv`, built by
  `CospanEquiv.ofIsos` and `CospanEquiv.ofTarget`. Of a product: `IsProd.comp_iso`,
  `IsProd.iso_comp`, and the uniqueness of products, `IsProd.iso`.
- A fully faithful functor on an indexed family of objects (`bt_Transfer`) carries cones,
  pullbacks, carrability, the absence of cones, weak pullbacks, isomorphisms and products, with the
  indexed objects as the stages (`bt_Transfer.carrable_iff` and the others).
- Two transfers start from L2's `Fam_×(M)` on the lists `i :: l`: K3 to `C` (`bt_k3T`, `famK3F`,
  by `generalK3`), and the identification (a) to L4's `Fam_×(M)` (`bt_l4T`, `homOfFamHom`). With
  the stages up to isomorphism (`bt_reach_reusable`, `bt_reach_obC` and the others), they give
  `carrableTransfer_of`.
- L4's theorems are about `single e`, `E.append (single 0)` and `Γ.append B`; their K3 images are
  about `ctxOfList [e]`, `ctxOfList (δs ++ [0])` and `ctxOfList (γs ++ βs)`. The reindexings
  `bt_single`, `bt_starIso` and `bt_appendIso` are isomorphisms of L4's `Fam_×(M)` between them
  (`bt_reindex`).

**The transports.**
- The transfer, `carrableTransfer_of`: `famK3F f` is carrable in `C`, with the reusable stages,
  exactly when `homOfFamHom f` is carrable in L4's `Fam_×(M)`.
- F3.4: `carrableIffInjectiveX_of` (L4's `carrable_iff_injective_X`), `carrableIffProjection_of`
  (`carrable_iff_projection`) and `sliceCarrableIffProjection_of` (`sliceCarrable_iff_projection`).
  K3 carries L2's product `γs ++ βs` to a product of `famObj γs` and `famObj βs`
  (`bt_isProd_famAppend`), isomorphic to Fox's `parObj` by the uniqueness of products. Conversely,
  the pullback of Fox's `π₁ : Γ ⅋ B → Γ` along `σ : Δ → Γ` is `Δ ⅋ B`
  (`bt_Cat.carrable_of_isProd`). The slices reduce to `C` as in L4 (`bt_cSliceCarrable_iff`).
- F3.7: `notCarrableOfGround_of` (`not_carrable_of_ground`); `noWeakPullbackOfGround_of`
  (`no_weak_pullback_of_ground`), from `noWeakPullbackOfGround_reusable_of`, its form for a
  reusable apex, which needs no `EveryObjectReusableStatement`.
- F3.6: `notCarrableIndexDotX_of` (`not_carrable_indexDotX`) and `indexDotXPullbackOrNoCone_of`
  (`carrableZero_iff` and `carrableZero_indexDotX`, read in `C`).

**Corrections.** None. Every statement is proved as written, under the hypotheses above. The one
addition is `noWeakPullbackOfGround_reusable_of`.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

/-! ## 1. Categories as data -/

/-- **A category, as plain data**: objects, arrows, composition and identities, with the laws. -/
structure bt_Cat where
  /-- The objects. -/
  Obj : Type
  /-- The arrows. -/
  Hom : Obj → Obj → Type
  /-- Composition: `comp g f` is `g ∘ f`. -/
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  /-- The identities. -/
  id : (X : Obj) → Hom X X
  /-- The left unit law. -/
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  /-- The right unit law. -/
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  /-- Associativity. -/
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

namespace bt_Cat

variable (𝒞 : bt_Cat)

/-- **An isomorphism** (L4's `ProbeFamM.Hom.IsIso`, `CIsIso`): an arrow with a two-sided
inverse. -/
def IsIso {X Y : 𝒞.Obj} (f : 𝒞.Hom X Y) : Prop :=
  ∃ g : 𝒞.Hom Y X, 𝒞.comp f g = 𝒞.id Y ∧ 𝒞.comp g f = 𝒞.id X

/-- **A cone** over the cospan `E →p Γ ←σ Δ`, from the stage `D` (L4's `ProbeFamM.Cone`,
`CCone`). -/
structure Cone {E Γ Δ : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ) (D : 𝒞.Obj) where
  /-- The leg into `E`. -/
  fst : 𝒞.Hom D E
  /-- The leg into `Δ`. -/
  snd : 𝒞.Hom D Δ
  /-- The square commutes. -/
  comm : 𝒞.comp p fst = 𝒞.comp σ snd

/-- **A pullback cone**, relative to the class `Ob` of stages (L4's `ProbeFamM.Cone.IsPullback`,
`CCone.IsPullback`): every cone from a stage in `Ob` factors through it, uniquely. -/
def IsPullback (Ob : 𝒞.Obj → Prop) {E Γ Δ P : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ}
    (c : 𝒞.Cone p σ P) : Prop :=
  ∀ D, Ob D → ∀ d : 𝒞.Cone p σ D, ∃ m : 𝒞.Hom D P,
    (𝒞.comp c.fst m = d.fst ∧ 𝒞.comp c.snd m = d.snd) ∧
      ∀ m' : 𝒞.Hom D P, 𝒞.comp c.fst m' = d.fst → 𝒞.comp c.snd m' = d.snd → m' = m

/-- **`p` has a pullback along `σ`**, relative to `Ob` (L4's `ProbeFamM.HasPullback`,
`CHasPullback`): a pullback cone whose apex is in `Ob`. -/
def HasPullback (Ob : 𝒞.Obj → Prop) {E Γ Δ : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ) : Prop :=
  ∃ P, Ob P ∧ ∃ c : 𝒞.Cone p σ P, 𝒞.IsPullback Ob c

/-- **`p` is carrable**, relative to `Ob` (L4's `ProbeFamM.Carrable`, `CCarrable`): it has a
pullback along every arrow into its codomain from an object of `Ob`. -/
def Carrable (Ob : 𝒞.Obj → Prop) {E Γ : 𝒞.Obj} (p : 𝒞.Hom E Γ) : Prop :=
  ∀ Δ, Ob Δ → ∀ σ : 𝒞.Hom Δ Γ, 𝒞.HasPullback Ob p σ

/-- **No stage in `Ob` has a cone** over `p` and `σ`: the first disjunct of L4's
`ProbeFamM.carrableZero_iff`. -/
def NoCone (Ob : 𝒞.Obj → Prop) {E Γ Δ : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ) : Prop :=
  ∀ D, Ob D → 𝒞.Cone p σ D → False

/-- **`c` is a weak pullback for the stage `S`**: every cone from `S` factors through it, with no
uniqueness asked (the hypothesis of L4's `ProbeFamM.no_weak_pullback_of_ground`). -/
def Weak {E Γ Δ R : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ} (c : 𝒞.Cone p σ R)
    (S : 𝒞.Obj) : Prop :=
  ∀ d : 𝒞.Cone p σ S, ∃ m : 𝒞.Hom S R, 𝒞.comp c.fst m = d.fst ∧ 𝒞.comp c.snd m = d.snd

/-- **No cone from an apex in `Ob` is a weak pullback for the stage `S`** (the conclusion of L4's
`ProbeFamM.no_weak_pullback_of_ground`). -/
def NoWeak (Ob : 𝒞.Obj → Prop) {E Γ Δ : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ) (S : 𝒞.Obj) :
    Prop :=
  ∀ R, Ob R → ∀ c : 𝒞.Cone p σ R, 𝒞.Weak c S → False

/-- **A product** of `Γ` and `B`, relative to the class `Ob` of test objects: every pair of arrows
from an object of `Ob` factors through `(π₁, π₂)`, uniquely. -/
def IsProd (Ob : 𝒞.Obj → Prop) {P Γ B : 𝒞.Obj} (π₁ : 𝒞.Hom P Γ) (π₂ : 𝒞.Hom P B) : Prop :=
  ∀ Z, Ob Z → ∀ (f : 𝒞.Hom Z Γ) (g : 𝒞.Hom Z B), ∃ h : 𝒞.Hom Z P,
    (𝒞.comp π₁ h = f ∧ 𝒞.comp π₂ h = g) ∧
      ∀ h' : 𝒞.Hom Z P, 𝒞.comp π₁ h' = f → 𝒞.comp π₂ h' = g → h' = h

/-- **Every object of `Ob` is isomorphic to one of `Ob'`**: it receives an isomorphism from
one. -/
def Reach (Ob Ob' : 𝒞.Obj → Prop) : Prop :=
  ∀ X, Ob X → ∃ Y, Ob' Y ∧ ∃ θ : 𝒞.Hom Y X, 𝒞.IsIso θ

variable {𝒞}

/-- **A cone, precomposed** with an arrow into its apex. -/
abbrev Cone.precomp {E Γ Δ P D : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ} (c : 𝒞.Cone p σ P)
    (m : 𝒞.Hom D P) : 𝒞.Cone p σ D :=
  ⟨𝒞.comp c.fst m, 𝒞.comp c.snd m, by rw [← 𝒞.assoc, c.comm, 𝒞.assoc]⟩

/-! ### Isomorphisms -/

/-- **Identities are isomorphisms.** -/
theorem isIso_id (X : 𝒞.Obj) : 𝒞.IsIso (𝒞.id X) :=
  ⟨𝒞.id X, 𝒞.id_comp _, 𝒞.id_comp _⟩

/-- **Isomorphisms compose.** -/
theorem IsIso.comp {X Y Z : 𝒞.Obj} {g : 𝒞.Hom Y Z} {f : 𝒞.Hom X Y} (hg : 𝒞.IsIso g)
    (hf : 𝒞.IsIso f) : 𝒞.IsIso (𝒞.comp g f) := by
  obtain ⟨g', hg₁, hg₂⟩ := hg
  obtain ⟨f', hf₁, hf₂⟩ := hf
  refine ⟨𝒞.comp f' g', ?_, ?_⟩
  · rw [𝒞.assoc, ← 𝒞.assoc f, hf₁, 𝒞.id_comp, hg₁]
  · rw [𝒞.assoc, ← 𝒞.assoc g', hg₂, 𝒞.id_comp, hf₂]

/-- **Cancellation** against a one-sided inverse: `a ∘ (b ∘ u) = u` when `a ∘ b = 1`. -/
theorem cancel {X Y Z : 𝒞.Obj} {a : 𝒞.Hom Y X} {b : 𝒞.Hom X Y} (h : 𝒞.comp a b = 𝒞.id X)
    (u : 𝒞.Hom Z X) : 𝒞.comp a (𝒞.comp b u) = u := by
  rw [← 𝒞.assoc, h, 𝒞.id_comp]

/-! ### Changing the stages -/

/-- **A pullback cone stays one for other test stages**, if each of them is isomorphic to one of
the first class. -/
theorem IsPullback.mono_test {Ob Ob' : 𝒞.Obj → Prop} {E Γ Δ P : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} {c : 𝒞.Cone p σ P} (hc : 𝒞.IsPullback Ob c) (hr : 𝒞.Reach Ob' Ob) :
    𝒞.IsPullback Ob' c := by
  intro D' hD' d'
  obtain ⟨D, hD, θ, θ', hθ₁, hθ₂⟩ := hr D' hD'
  obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := hc D hD (d'.precomp θ)
  refine ⟨𝒞.comp m θ', ⟨?_, ?_⟩, fun m' h₁ h₂ => ?_⟩
  · rw [← 𝒞.assoc, hm₁, 𝒞.assoc, hθ₁, 𝒞.comp_id]
  · rw [← 𝒞.assoc, hm₂, 𝒞.assoc, hθ₁, 𝒞.comp_id]
  · have : 𝒞.comp m' θ = m := hu _ (by rw [← 𝒞.assoc, h₁]) (by rw [← 𝒞.assoc, h₂])
    rw [← this, 𝒞.assoc, hθ₁, 𝒞.comp_id]

/-- **A pullback cone stays one when its apex is replaced by an isomorphic one.** -/
theorem IsPullback.precomp_iso {Ob : 𝒞.Obj → Prop} {E Γ Δ P P' : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} {c : 𝒞.Cone p σ P} (hc : 𝒞.IsPullback Ob c) {ψ : 𝒞.Hom P' P}
    (hψ : 𝒞.IsIso ψ) : 𝒞.IsPullback Ob (c.precomp ψ) := by
  obtain ⟨ψ', hψ₁, hψ₂⟩ := hψ
  intro D hD d
  obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := hc D hD d
  refine ⟨𝒞.comp ψ' m, ⟨?_, ?_⟩, fun m' h₁ h₂ => ?_⟩
  · rw [𝒞.assoc, 𝒞.cancel hψ₁, hm₁]
  · rw [𝒞.assoc, 𝒞.cancel hψ₁, hm₂]
  · have : 𝒞.comp ψ m' = m := hu _ (by rw [← 𝒞.assoc]; exact h₁) (by rw [← 𝒞.assoc]; exact h₂)
    rw [← this, 𝒞.cancel hψ₂]

/-- **Having a pullback does not depend on the stages**, up to isomorphism both ways. -/
theorem HasPullback.mono {Ob Ob' : 𝒞.Obj → Prop} {E Γ Δ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} (h : 𝒞.HasPullback Ob p σ) (h₁ : 𝒞.Reach Ob Ob') (h₂ : 𝒞.Reach Ob' Ob) :
    𝒞.HasPullback Ob' p σ := by
  obtain ⟨P, hP, c, hc⟩ := h
  obtain ⟨P', hP', ψ, hψ⟩ := h₁ P hP
  exact ⟨P', hP', c.precomp ψ, (hc.precomp_iso hψ).mono_test h₂⟩

/-- **Having no cone passes to stages that receive arrows from the first ones.** -/
theorem NoCone.mono {Ob Ob' : 𝒞.Obj → Prop} {E Γ Δ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} (h : 𝒞.NoCone Ob p σ) (hr : 𝒞.Reach Ob' Ob) : 𝒞.NoCone Ob' p σ := by
  intro D' hD' d'
  obtain ⟨D, hD, θ, -⟩ := hr D' hD'
  exact h D hD (d'.precomp θ)

/-- **Having no weak pullback passes to apexes isomorphic to the first ones.** -/
theorem NoWeak.mono {Ob Ob' : 𝒞.Obj → Prop} {E Γ Δ S : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} (h : 𝒞.NoWeak Ob p σ S) (hr : 𝒞.Reach Ob' Ob) : 𝒞.NoWeak Ob' p σ S := by
  intro R' hR' c' hw'
  obtain ⟨R, hR, θ, θ', hθ₁, -⟩ := hr R' hR'
  refine h R hR (c'.precomp θ) fun d => ?_
  obtain ⟨m, h₁, h₂⟩ := hw' d
  exact ⟨𝒞.comp θ' m, by rw [𝒞.assoc, 𝒞.cancel hθ₁, h₁], by rw [𝒞.assoc, 𝒞.cancel hθ₁, h₂]⟩

/-- **A weak pullback for a stage is one for every isomorphic stage.** -/
theorem Weak.of_iso {E Γ Δ R S S' : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ}
    {c : 𝒞.Cone p σ R} (h : 𝒞.Weak c S') {κ : 𝒞.Hom S' S} (hκ : 𝒞.IsIso κ) : 𝒞.Weak c S := by
  obtain ⟨κ', hκ₁, -⟩ := hκ
  intro d
  obtain ⟨m, h₁, h₂⟩ := h (d.precomp κ)
  refine ⟨𝒞.comp m κ', ?_, ?_⟩
  · rw [← 𝒞.assoc, h₁, 𝒞.assoc, hκ₁, 𝒞.comp_id]
  · rw [← 𝒞.assoc, h₂, 𝒞.assoc, hκ₁, 𝒞.comp_id]

/-- **Having no weak pullback for a stage passes to every isomorphic stage.** -/
theorem NoWeak.of_iso {Ob : 𝒞.Obj → Prop} {E Γ Δ S S' : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} (h : 𝒞.NoWeak Ob p σ S) {κ : 𝒞.Hom S' S} (hκ : 𝒞.IsIso κ) :
    𝒞.NoWeak Ob p σ S' :=
  fun R hR c hw => h R hR c (hw.of_iso hκ)

/-- **A product stays one for other test objects**, if each of them is isomorphic to one of the
first class. -/
theorem IsProd.mono {Ob Ob' : 𝒞.Obj → Prop} {P Γ B : 𝒞.Obj} {π₁ : 𝒞.Hom P Γ}
    {π₂ : 𝒞.Hom P B} (h : 𝒞.IsProd Ob π₁ π₂) (hr : 𝒞.Reach Ob' Ob) : 𝒞.IsProd Ob' π₁ π₂ := by
  intro Z' hZ' f g
  obtain ⟨Z, hZ, θ, θ', hθ₁, -⟩ := hr Z' hZ'
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := h Z hZ (𝒞.comp f θ) (𝒞.comp g θ)
  refine ⟨𝒞.comp k θ', ⟨?_, ?_⟩, fun k' h₁ h₂ => ?_⟩
  · rw [← 𝒞.assoc, hk₁, 𝒞.assoc, hθ₁, 𝒞.comp_id]
  · rw [← 𝒞.assoc, hk₂, 𝒞.assoc, hθ₁, 𝒞.comp_id]
  · have : 𝒞.comp k' θ = k := hu _ (by rw [← 𝒞.assoc, h₁]) (by rw [← 𝒞.assoc, h₂])
    rw [← this, 𝒞.assoc, hθ₁, 𝒞.comp_id]

/-! ### Products -/

/-- **A product stays one when its object is replaced by an isomorphic one.** -/
theorem IsProd.comp_iso {Ob : 𝒞.Obj → Prop} {P E Γ B : 𝒞.Obj} {π₁ : 𝒞.Hom P Γ}
    {π₂ : 𝒞.Hom P B} (h : 𝒞.IsProd Ob π₁ π₂) {θ : 𝒞.Hom E P} (hθ : 𝒞.IsIso θ) :
    𝒞.IsProd Ob (𝒞.comp π₁ θ) (𝒞.comp π₂ θ) := by
  obtain ⟨θ', hθ₁, hθ₂⟩ := hθ
  intro Z hZ f g
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := h Z hZ f g
  refine ⟨𝒞.comp θ' k, ⟨?_, ?_⟩, fun k' h₁ h₂ => ?_⟩
  · rw [𝒞.assoc, 𝒞.cancel hθ₁, hk₁]
  · rw [𝒞.assoc, 𝒞.cancel hθ₁, hk₂]
  · have : 𝒞.comp θ k' = k := hu _ (by rw [← 𝒞.assoc]; exact h₁) (by rw [← 𝒞.assoc]; exact h₂)
    rw [← this, 𝒞.cancel hθ₂]

/-- **A product stays one when its first factor is replaced by an isomorphic one.** -/
theorem IsProd.iso_comp {Ob : 𝒞.Obj → Prop} {P Γ Γ' B : 𝒞.Obj} {π₁ : 𝒞.Hom P Γ}
    {π₂ : 𝒞.Hom P B} (h : 𝒞.IsProd Ob π₁ π₂) {ψ : 𝒞.Hom Γ Γ'} (hψ : 𝒞.IsIso ψ) :
    𝒞.IsProd Ob (𝒞.comp ψ π₁) π₂ := by
  obtain ⟨ψ', hψ₁, hψ₂⟩ := hψ
  intro Z hZ f g
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := h Z hZ (𝒞.comp ψ' f) g
  refine ⟨k, ⟨?_, hk₂⟩, fun k' h₁ h₂ => hu k' ?_ h₂⟩
  · rw [𝒞.assoc, hk₁, 𝒞.cancel hψ₁]
  · rw [← h₁, 𝒞.assoc, 𝒞.cancel hψ₂]

/-- **Two products of the same objects are isomorphic**, compatibly with the projections, when
both objects are test objects. -/
theorem IsProd.iso {Ob : 𝒞.Obj → Prop} {P P' Γ B : 𝒞.Obj} {π₁ : 𝒞.Hom P Γ} {π₂ : 𝒞.Hom P B}
    {π₁' : 𝒞.Hom P' Γ} {π₂' : 𝒞.Hom P' B} (h : 𝒞.IsProd Ob π₁ π₂) (h' : 𝒞.IsProd Ob π₁' π₂')
    (hP : Ob P) (hP' : Ob P') :
    ∃ θ : 𝒞.Hom P P', 𝒞.IsIso θ ∧ 𝒞.comp π₁' θ = π₁ ∧ 𝒞.comp π₂' θ = π₂ := by
  obtain ⟨θ, ⟨hθ₁, hθ₂⟩, -⟩ := h' P hP π₁ π₂
  obtain ⟨θ', ⟨hθ₁', hθ₂'⟩, -⟩ := h P' hP' π₁' π₂'
  obtain ⟨_, -, hu'⟩ := h' P' hP' π₁' π₂'
  obtain ⟨_, -, hu⟩ := h P hP π₁ π₂
  refine ⟨θ, ⟨θ', ?_, ?_⟩, hθ₁, hθ₂⟩
  · rw [hu' (𝒞.comp θ θ') (by rw [← 𝒞.assoc, hθ₁, hθ₁']) (by rw [← 𝒞.assoc, hθ₂, hθ₂']),
      hu' (𝒞.id P') (𝒞.comp_id _) (𝒞.comp_id _)]
  · rw [hu (𝒞.comp θ' θ) (by rw [← 𝒞.assoc, hθ₁', hθ₁]) (by rw [← 𝒞.assoc, hθ₂', hθ₂]),
      hu (𝒞.id P) (𝒞.comp_id _) (𝒞.comp_id _)]

/-- **Isomorphisms are carrable** (L4's `ProbeFamM.carrable_of_isIso`): the pullback along `σ` is
its source. -/
theorem carrable_of_isIso (Ob : 𝒞.Obj → Prop) {E Γ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    (hp : 𝒞.IsIso p) : 𝒞.Carrable Ob p := by
  obtain ⟨q, hpq, hqp⟩ := hp
  intro Δ hΔ σ
  refine ⟨Δ, hΔ, ⟨𝒞.comp q σ, 𝒞.id Δ, ?_⟩, fun D _ d => ⟨d.snd, ⟨?_, 𝒞.id_comp _⟩,
    fun m' _ h₂ => ?_⟩⟩
  · rw [𝒞.cancel hpq, 𝒞.comp_id]
  · rw [𝒞.assoc, ← d.comm, 𝒞.cancel hqp]
  · rw [← h₂, 𝒞.id_comp]

/-- **The pullback of a product projection** (L4's `ProbeFamM.carrable_fst`, without a chosen
product): if `(E, p, q)` is a product of `Γ` and `B`, and every stage `Δ` has a product `Q` with
`B` among the stages, then `p` is carrable. Along `σ : Δ → Γ`, the pullback is `Q`, with the legs
`⟨σ ∘ ρ₁, ρ₂⟩` and `ρ₁`. -/
theorem carrable_of_isProd {Ob : 𝒞.Obj → Prop} {E Γ B : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {q : 𝒞.Hom E B} (hpq : 𝒞.IsProd Ob p q)
    (hprod : ∀ Δ, Ob Δ → ∃ Q, Ob Q ∧ ∃ (ρ₁ : 𝒞.Hom Q Δ) (ρ₂ : 𝒞.Hom Q B), 𝒞.IsProd Ob ρ₁ ρ₂) :
    𝒞.Carrable Ob p := by
  intro Δ hΔ σ
  obtain ⟨Q, hQ, ρ₁, ρ₂, hρ⟩ := hprod Δ hΔ
  obtain ⟨h₀, ⟨h₀₁, h₀₂⟩, -⟩ := hpq Q hQ (𝒞.comp σ ρ₁) ρ₂
  refine ⟨Q, hQ, ⟨h₀, ρ₁, h₀₁⟩, fun D hD d => ?_⟩
  obtain ⟨m, ⟨hm₁, hm₂⟩, hmu⟩ := hρ D hD d.snd (𝒞.comp q d.fst)
  obtain ⟨_, -, hu⟩ := hpq D hD (𝒞.comp p d.fst) (𝒞.comp q d.fst)
  have e₁ : 𝒞.comp p (𝒞.comp h₀ m) = 𝒞.comp p d.fst := by
    rw [← 𝒞.assoc, h₀₁, 𝒞.assoc, hm₁, d.comm]
  have e₂ : 𝒞.comp q (𝒞.comp h₀ m) = 𝒞.comp q d.fst := by
    rw [← 𝒞.assoc, h₀₂, hm₂]
  refine ⟨m, ⟨?_, hm₁⟩, fun m' h₁ h₂ => hmu m' h₂ ?_⟩
  · show 𝒞.comp h₀ m = d.fst
    rw [hu _ e₁ e₂, hu d.fst rfl rfl]
  · rw [← h₁, ← 𝒞.assoc, h₀₂]

/-! ### Equivalences of cospans -/

variable (𝒞) in
/-- **An equivalence of cospans**: mutually inverse arrows between the sources of `(p, σ)` and
those of `(p', σ')`, which carry commuting squares to commuting squares, both ways. -/
structure CospanEquiv {E Γ Δ E' Γ' Δ' : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ)
    (p' : 𝒞.Hom E' Γ') (σ' : 𝒞.Hom Δ' Γ') where
  /-- The arrow between the first sources. -/
  α : 𝒞.Hom E E'
  /-- Its inverse. -/
  α' : 𝒞.Hom E' E
  /-- The arrow between the second sources. -/
  β : 𝒞.Hom Δ Δ'
  /-- Its inverse. -/
  β' : 𝒞.Hom Δ' Δ
  /-- `α ∘ α' = 1`. -/
  αα' : 𝒞.comp α α' = 𝒞.id E'
  /-- `α' ∘ α = 1`. -/
  α'α : 𝒞.comp α' α = 𝒞.id E
  /-- `β ∘ β' = 1`. -/
  ββ' : 𝒞.comp β β' = 𝒞.id Δ'
  /-- `β' ∘ β = 1`. -/
  β'β : 𝒞.comp β' β = 𝒞.id Δ
  /-- Commuting squares go to commuting squares. -/
  comm : ∀ {D : 𝒞.Obj} (u : 𝒞.Hom D E) (v : 𝒞.Hom D Δ), 𝒞.comp p u = 𝒞.comp σ v →
    𝒞.comp p' (𝒞.comp α u) = 𝒞.comp σ' (𝒞.comp β v)
  /-- And back. -/
  comm' : ∀ {D : 𝒞.Obj} (u : 𝒞.Hom D E') (v : 𝒞.Hom D Δ'), 𝒞.comp p' u = 𝒞.comp σ' v →
    𝒞.comp p (𝒞.comp α' u) = 𝒞.comp σ (𝒞.comp β' v)

section CospanEquiv

variable {E Γ Δ E' Γ' Δ' : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ} {p' : 𝒞.Hom E' Γ'}
  {σ' : 𝒞.Hom Δ' Γ'}

/-- **Pullbacks are carried along an equivalence of cospans**, with the same apex. -/
theorem HasPullback.transport {Ob : 𝒞.Obj → Prop} (h : 𝒞.HasPullback Ob p σ)
    (e : 𝒞.CospanEquiv p σ p' σ') : 𝒞.HasPullback Ob p' σ' := by
  obtain ⟨P, hP, c, hc⟩ := h
  refine ⟨P, hP, ⟨𝒞.comp e.α c.fst, 𝒞.comp e.β c.snd, e.comm _ _ c.comm⟩, fun D hD d => ?_⟩
  obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ :=
    hc D hD ⟨𝒞.comp e.α' d.fst, 𝒞.comp e.β' d.snd, e.comm' _ _ d.comm⟩
  refine ⟨m, ⟨?_, ?_⟩, fun m' h₁ h₂ => hu m' ?_ ?_⟩
  · show 𝒞.comp (𝒞.comp e.α c.fst) m = d.fst
    rw [𝒞.assoc, hm₁, 𝒞.cancel e.αα']
  · show 𝒞.comp (𝒞.comp e.β c.snd) m = d.snd
    rw [𝒞.assoc, hm₂, 𝒞.cancel e.ββ']
  · show 𝒞.comp c.fst m' = 𝒞.comp e.α' d.fst
    rw [← h₁, 𝒞.assoc, 𝒞.cancel e.α'α]
  · show 𝒞.comp c.snd m' = 𝒞.comp e.β' d.snd
    rw [← h₂, 𝒞.assoc, 𝒞.cancel e.β'β]

/-- **Having no cone is carried along an equivalence of cospans.** -/
theorem NoCone.transport {Ob : 𝒞.Obj → Prop} (h : 𝒞.NoCone Ob p σ)
    (e : 𝒞.CospanEquiv p σ p' σ') : 𝒞.NoCone Ob p' σ' :=
  fun D hD d => h D hD ⟨𝒞.comp e.α' d.fst, 𝒞.comp e.β' d.snd, e.comm' _ _ d.comm⟩

/-- **Having no weak pullback is carried along an equivalence of cospans.** -/
theorem NoWeak.transport {Ob : 𝒞.Obj → Prop} {S : 𝒞.Obj} (h : 𝒞.NoWeak Ob p σ S)
    (e : 𝒞.CospanEquiv p σ p' σ') : 𝒞.NoWeak Ob p' σ' S := by
  intro R hR c hw
  refine h R hR ⟨𝒞.comp e.α' c.fst, 𝒞.comp e.β' c.snd, e.comm' _ _ c.comm⟩ fun d => ?_
  obtain ⟨m, h₁, h₂⟩ := hw ⟨𝒞.comp e.α d.fst, 𝒞.comp e.β d.snd, e.comm _ _ d.comm⟩
  refine ⟨m, ?_, ?_⟩
  · show 𝒞.comp (𝒞.comp e.α' c.fst) m = d.fst
    rw [𝒞.assoc, h₁, 𝒞.cancel e.α'α]
  · show 𝒞.comp (𝒞.comp e.β' c.snd) m = d.snd
    rw [𝒞.assoc, h₂, 𝒞.cancel e.β'β]

/-- **The equivalence of cospans given by isomorphisms of the sources**: `(p, σ)` and
`(p ∘ α, σ ∘ β)`. -/
noncomputable def CospanEquiv.ofIsos {α : 𝒞.Hom E' E} {β : 𝒞.Hom Δ' Δ} (hα : 𝒞.IsIso α)
    (hβ : 𝒞.IsIso β) {p' : 𝒞.Hom E' Γ} {σ' : 𝒞.Hom Δ' Γ} (hp : 𝒞.comp p α = p')
    (hσ : 𝒞.comp σ β = σ') : 𝒞.CospanEquiv p σ p' σ' where
  α := Classical.choose hα
  α' := α
  β := Classical.choose hβ
  β' := β
  αα' := (Classical.choose_spec hα).2
  α'α := (Classical.choose_spec hα).1
  ββ' := (Classical.choose_spec hβ).2
  β'β := (Classical.choose_spec hβ).1
  comm u v h := by
    rw [← hp, ← hσ, 𝒞.assoc, 𝒞.cancel (Classical.choose_spec hα).1, 𝒞.assoc,
      𝒞.cancel (Classical.choose_spec hβ).1, h]
  comm' u v h := by
    rw [← hp, ← hσ] at h
    rw [← 𝒞.assoc, h, 𝒞.assoc]

/-- **The equivalence of cospans given by an isomorphism of the target**: `(p, σ)` and
`(ψ ∘ p, ψ ∘ σ)`, with the same cones. -/
noncomputable def CospanEquiv.ofTarget {ψ : 𝒞.Hom Γ Γ'} (hψ : 𝒞.IsIso ψ) {p' : 𝒞.Hom E Γ'}
    {σ' : 𝒞.Hom Δ Γ'} (hp : 𝒞.comp ψ p = p') (hσ : 𝒞.comp ψ σ = σ') :
    𝒞.CospanEquiv p σ p' σ' where
  α := 𝒞.id E
  α' := 𝒞.id E
  β := 𝒞.id Δ
  β' := 𝒞.id Δ
  αα' := 𝒞.id_comp _
  α'α := 𝒞.id_comp _
  ββ' := 𝒞.id_comp _
  β'β := 𝒞.id_comp _
  comm u v h := by
    rw [𝒞.id_comp, 𝒞.id_comp, ← hp, ← hσ, 𝒞.assoc, 𝒞.assoc, h]
  comm' u v h := by
    rw [𝒞.id_comp, 𝒞.id_comp, ← 𝒞.cancel (Classical.choose_spec hψ).2 (𝒞.comp p u),
      ← 𝒞.cancel (Classical.choose_spec hψ).2 (𝒞.comp σ v), ← 𝒞.assoc ψ, ← 𝒞.assoc ψ, hp, hσ,
      h]

/-- **The inverse equivalence of cospans.** -/
def CospanEquiv.symm (e : 𝒞.CospanEquiv p σ p' σ') : 𝒞.CospanEquiv p' σ' p σ where
  α := e.α'
  α' := e.α
  β := e.β'
  β' := e.β
  αα' := e.α'α
  α'α := e.αα'
  ββ' := e.β'β
  β'β := e.ββ'
  comm := e.comm'
  comm' := e.comm

end CospanEquiv

/-- **Carrability is invariant under an isomorphism of the source** (L4's
`ProbeFamM.Carrable.comp_isIso`). -/
theorem Carrable.comp_iso {Ob : 𝒞.Obj → Prop} {E E' Γ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    (hp : 𝒞.Carrable Ob p) {α : 𝒞.Hom E' E} (hα : 𝒞.IsIso α) : 𝒞.Carrable Ob (𝒞.comp p α) :=
  fun Δ hΔ σ => (hp Δ hΔ σ).transport (CospanEquiv.ofIsos hα (isIso_id Δ) rfl (𝒞.comp_id σ))

/-- **Carrability is invariant under an isomorphism of the target.** -/
theorem Carrable.iso_comp {Ob : 𝒞.Obj → Prop} {E Γ Γ' : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    (hp : 𝒞.Carrable Ob p) {ψ : 𝒞.Hom Γ Γ'} (hψ : 𝒞.IsIso ψ) : 𝒞.Carrable Ob (𝒞.comp ψ p) := by
  obtain ⟨ψ', hψ₁, -⟩ := _root_.id hψ
  intro Δ hΔ σ
  exact (hp Δ hΔ (𝒞.comp ψ' σ)).transport (CospanEquiv.ofTarget hψ rfl (𝒞.cancel hψ₁ σ))

/-- **Carrability does not depend on the stages**, up to isomorphism both ways. -/
theorem Carrable.mono {Ob Ob' : 𝒞.Obj → Prop} {E Γ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    (h : 𝒞.Carrable Ob p) (h₁ : 𝒞.Reach Ob Ob') (h₂ : 𝒞.Reach Ob' Ob) : 𝒞.Carrable Ob' p := by
  intro Δ' hΔ' σ'
  obtain ⟨Δ, hΔ, θ, θ', hθ₁, hθ₂⟩ := h₂ Δ' hΔ'
  exact ((h Δ hΔ (𝒞.comp σ' θ)).transport (CospanEquiv.ofIsos (isIso_id E) ⟨θ, hθ₂, hθ₁⟩
    (𝒞.comp_id p) (by rw [𝒞.assoc, hθ₁, 𝒞.comp_id]))).mono h₁ h₂

end bt_Cat

/-! ## 2. Fully faithful functors on indexed objects -/

/-- **A fully faithful functor on an indexed family of objects**: objects `a x` of `𝒜` and `b x`
of `ℬ`, and a bijection on every hom-set between them that preserves composition and
identities. -/
structure bt_Transfer (𝒜 ℬ : bt_Cat) where
  /-- The indices. -/
  I : Type
  /-- The objects of `𝒜`. -/
  a : I → 𝒜.Obj
  /-- The objects of `ℬ`. -/
  b : I → ℬ.Obj
  /-- The functor on arrows. -/
  F : (x y : I) → 𝒜.Hom (a x) (a y) → ℬ.Hom (b x) (b y)
  /-- It is faithful. -/
  inj : ∀ x y, Function.Injective (F x y)
  /-- It is full. -/
  surj : ∀ x y, Function.Surjective (F x y)
  /-- It preserves composition. -/
  map_comp : ∀ x y z (g : 𝒜.Hom (a y) (a z)) (f : 𝒜.Hom (a x) (a y)),
    F x z (𝒜.comp g f) = ℬ.comp (F y z g) (F x y f)
  /-- It preserves identities. -/
  map_id : ∀ x, F x x (𝒜.id (a x)) = ℬ.id (b x)

namespace bt_Transfer

variable {𝒜 ℬ : bt_Cat} (T : bt_Transfer 𝒜 ℬ)

/-- **The indexed objects of `𝒜`**, as a class of stages. -/
abbrev InA (D : 𝒜.Obj) : Prop := ∃ x, D = T.a x

/-- **The indexed objects of `ℬ`**, as a class of stages. -/
abbrev InB (D : ℬ.Obj) : Prop := ∃ x, D = T.b x

variable {T}

/-- **Commuting squares correspond**: the functor is faithful and preserves composition. -/
theorem comm_iff {x y z w : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) (σ : 𝒜.Hom (T.a z) (T.a y))
    (u : 𝒜.Hom (T.a w) (T.a x)) (v : 𝒜.Hom (T.a w) (T.a z)) :
    𝒜.comp p u = 𝒜.comp σ v ↔ ℬ.comp (T.F x y p) (T.F w x u) = ℬ.comp (T.F z y σ) (T.F w z v) := by
  rw [← T.map_comp, ← T.map_comp]
  exact ⟨congrArg _, fun h => T.inj _ _ h⟩

/-- **Isomorphisms correspond.** -/
theorem isIso_iff {x y : T.I} (f : 𝒜.Hom (T.a x) (T.a y)) :
    𝒜.IsIso f ↔ ℬ.IsIso (T.F x y f) := by
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨T.F y x g, by rw [← T.map_comp, h₁, T.map_id], by rw [← T.map_comp, h₂, T.map_id]⟩
  · rintro ⟨g', h₁, h₂⟩
    obtain ⟨g, rfl⟩ := T.surj y x g'
    exact ⟨g, T.inj _ _ (by rw [T.map_comp, h₁, T.map_id]),
      T.inj _ _ (by rw [T.map_comp, h₂, T.map_id])⟩

/-- **Pullbacks correspond**, with the indexed objects as the stages. -/
theorem hasPullback_iff {x y z : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) (σ : 𝒜.Hom (T.a z) (T.a y)) :
    𝒜.HasPullback T.InA p σ ↔ ℬ.HasPullback T.InB (T.F x y p) (T.F z y σ) := by
  constructor
  · rintro ⟨P, ⟨w, rfl⟩, c, hc⟩
    refine ⟨T.b w, ⟨w, rfl⟩, ⟨T.F w x c.fst, T.F w z c.snd, (comm_iff p σ _ _).mp c.comm⟩, ?_⟩
    rintro D ⟨v, rfl⟩ ⟨e₁, e₂, he⟩
    obtain ⟨d₁, rfl⟩ := T.surj v x e₁
    obtain ⟨d₂, rfl⟩ := T.surj v z e₂
    obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := hc (T.a v) ⟨v, rfl⟩ ⟨d₁, d₂, (comm_iff p σ d₁ d₂).mpr he⟩
    refine ⟨T.F v w m, ⟨?_, ?_⟩, fun m'' h₁ h₂ => ?_⟩
    · show ℬ.comp (T.F w x c.fst) (T.F v w m) = T.F v x d₁
      rw [← T.map_comp, hm₁]
    · show ℬ.comp (T.F w z c.snd) (T.F v w m) = T.F v z d₂
      rw [← T.map_comp, hm₂]
    · obtain ⟨m', rfl⟩ := T.surj v w m''
      refine congrArg (T.F v w) (hu m' (T.inj _ _ ?_) (T.inj _ _ ?_))
      · rw [T.map_comp]; exact h₁
      · rw [T.map_comp]; exact h₂
  · rintro ⟨P', ⟨w, rfl⟩, ⟨c₁', c₂', hc'⟩, hcu⟩
    obtain ⟨c₁, rfl⟩ := T.surj w x c₁'
    obtain ⟨c₂, rfl⟩ := T.surj w z c₂'
    refine ⟨T.a w, ⟨w, rfl⟩, ⟨c₁, c₂, (comm_iff p σ c₁ c₂).mpr hc'⟩, ?_⟩
    rintro D ⟨v, rfl⟩ d
    obtain ⟨m'', ⟨h₁, h₂⟩, hu⟩ :=
      hcu (T.b v) ⟨v, rfl⟩ ⟨T.F v x d.fst, T.F v z d.snd, (comm_iff p σ _ _).mp d.comm⟩
    obtain ⟨m, rfl⟩ := T.surj v w m''
    refine ⟨m, ⟨T.inj _ _ ?_, T.inj _ _ ?_⟩, fun m' h₁' h₂' => T.inj _ _ (hu _ ?_ ?_)⟩
    · rw [T.map_comp]; exact h₁
    · rw [T.map_comp]; exact h₂
    · show ℬ.comp (T.F w x c₁) (T.F v w m') = T.F v x d.fst
      rw [← T.map_comp, h₁']
    · show ℬ.comp (T.F w z c₂) (T.F v w m') = T.F v z d.snd
      rw [← T.map_comp, h₂']

/-- **Having no cone corresponds**, with the indexed objects as the stages. -/
theorem noCone_iff {x y z : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) (σ : 𝒜.Hom (T.a z) (T.a y)) :
    𝒜.NoCone T.InA p σ ↔ ℬ.NoCone T.InB (T.F x y p) (T.F z y σ) := by
  constructor
  · rintro h D ⟨v, rfl⟩ ⟨e₁, e₂, he⟩
    obtain ⟨d₁, rfl⟩ := T.surj v x e₁
    obtain ⟨d₂, rfl⟩ := T.surj v z e₂
    exact h (T.a v) ⟨v, rfl⟩ ⟨d₁, d₂, (comm_iff p σ d₁ d₂).mpr he⟩
  · rintro h D ⟨v, rfl⟩ d
    exact h (T.b v) ⟨v, rfl⟩ ⟨T.F v x d.fst, T.F v z d.snd, (comm_iff p σ _ _).mp d.comm⟩

/-- **Carrability corresponds**, with the indexed objects as the stages. -/
theorem carrable_iff {x y : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) :
    𝒜.Carrable T.InA p ↔ ℬ.Carrable T.InB (T.F x y p) := by
  constructor
  · rintro h Δ ⟨z, rfl⟩ σ'
    obtain ⟨σ, rfl⟩ := T.surj z y σ'
    exact (hasPullback_iff p σ).mp (h (T.a z) ⟨z, rfl⟩ σ)
  · rintro h Δ ⟨z, rfl⟩ σ
    exact (hasPullback_iff p σ).mpr (h (T.b z) ⟨z, rfl⟩ (T.F z y σ))

/-- **Products are carried to products**, with the indexed objects as the test objects. -/
theorem isProd_map {w y v : T.I} {π₁ : 𝒜.Hom (T.a w) (T.a y)} {π₂ : 𝒜.Hom (T.a w) (T.a v)}
    (h : 𝒜.IsProd T.InA π₁ π₂) : ℬ.IsProd T.InB (T.F w y π₁) (T.F w v π₂) := by
  rintro Z ⟨u, rfl⟩ f' g'
  obtain ⟨f, rfl⟩ := T.surj u y f'
  obtain ⟨g, rfl⟩ := T.surj u v g'
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := h (T.a u) ⟨u, rfl⟩ f g
  refine ⟨T.F u w k, ⟨by rw [← T.map_comp, hk₁], by rw [← T.map_comp, hk₂]⟩,
    fun k'' h₁ h₂ => ?_⟩
  obtain ⟨k', rfl⟩ := T.surj u w k''
  exact congrArg _ (hu k' (T.inj _ _ (by rw [T.map_comp]; exact h₁))
    (T.inj _ _ (by rw [T.map_comp]; exact h₂)))

/-- **Having no weak pullback corresponds**, with the indexed objects as the apexes and an
indexed stage. -/
theorem noWeak_iff {x y z s : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) (σ : 𝒜.Hom (T.a z) (T.a y)) :
    𝒜.NoWeak T.InA p σ (T.a s) ↔ ℬ.NoWeak T.InB (T.F x y p) (T.F z y σ) (T.b s) := by
  constructor
  · rintro h R ⟨r, rfl⟩ ⟨c₁', c₂', hc'⟩ hw
    obtain ⟨c₁, rfl⟩ := T.surj r x c₁'
    obtain ⟨c₂, rfl⟩ := T.surj r z c₂'
    refine h (T.a r) ⟨r, rfl⟩ ⟨c₁, c₂, (comm_iff p σ c₁ c₂).mpr hc'⟩ fun d => ?_
    obtain ⟨m'', h₁, h₂⟩ := hw ⟨T.F s x d.fst, T.F s z d.snd, (comm_iff p σ _ _).mp d.comm⟩
    obtain ⟨m, rfl⟩ := T.surj s r m''
    exact ⟨m, T.inj _ _ (by rw [T.map_comp]; exact h₁), T.inj _ _ (by rw [T.map_comp]; exact h₂)⟩
  · rintro h R ⟨r, rfl⟩ c hw
    refine h (T.b r) ⟨r, rfl⟩ ⟨T.F r x c.fst, T.F r z c.snd, (comm_iff p σ _ _).mp c.comm⟩ ?_
    rintro ⟨e₁, e₂, he⟩
    obtain ⟨d₁, rfl⟩ := T.surj s x e₁
    obtain ⟨d₂, rfl⟩ := T.surj s z e₂
    obtain ⟨m, h₁, h₂⟩ := hw ⟨d₁, d₂, (comm_iff p σ d₁ d₂).mpr he⟩
    refine ⟨T.F s r m, ?_, ?_⟩
    · show ℬ.comp (T.F r x c.fst) (T.F s r m) = T.F s x d₁
      rw [← T.map_comp, h₁]
    · show ℬ.comp (T.F r z c.snd) (T.F s r m) = T.F s z d₂
      rw [← T.map_comp, h₂]

end bt_Transfer

/-! ## 3. The three categories and the two transfers -/

/-- **L2's `Fam_×(M)`**, on all lists (`FamHom`, `FamHom.comp`, `FamHom.id`). -/
def bt_famCat : bt_Cat where
  Obj := List Nat
  Hom := FamHom
  comp g f := FamHom.comp g f
  id := FamHom.id
  id_comp := FamHom.id_comp
  comp_id := FamHom.comp_id
  assoc h g f := (FamHom.comp_assoc h g f).symm

/-- **L4's `Fam_×(M)`**, on all families, the empty one included (`ProbeFamM.Hom`). -/
def bt_l4Cat : bt_Cat where
  Obj := ProbeFamM.Ctx
  Hom := ProbeFamM.Hom
  comp g f := g.comp f
  id := ProbeFamM.Hom.id
  id_comp := ProbeFamM.Hom.id_comp
  comp_id := ProbeFamM.Hom.comp_id
  assoc := ProbeFamM.Hom.comp_assoc

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`C`**: the objects of `C`, and the comonoid morphisms (`CHom`, `CHom.comp`, `CHom.id`). -/
noncomputable def bt_cCat : bt_Cat where
  Obj := CObj (admStar hMGU)
  Hom := CHom hMGU
  comp g f := g.comp f
  id := CHom.id
  id_comp := CHom.id_comp
  comp_id := CHom.comp_id
  assoc h g f := (CHom.comp_assoc h g f).symm

/-- **K3, as a transfer** from L2's `Fam_×(M)` to `C`: `famK3F` on the lists `i :: l`, a
bijection on every hom-set that preserves identities and composition (`generalK3`). -/
noncomputable def bt_k3T : bt_Transfer bt_famCat (bt_cCat hMGU) where
  I := Nat × List Nat
  a x := x.1 :: x.2
  b x := famObj hMGU (x.1 :: x.2)
  F x y f := famK3F hMGU x.1 x.2 y.1 y.2 f
  inj x y := ((generalK3 hMGU).1 x.1 x.2 y.1 y.2).1
  surj x y := ((generalK3 hMGU).1 x.1 x.2 y.1 y.2).2
  map_comp x y z g f := (generalK3 hMGU).2.2 x.1 x.2 y.1 y.2 z.1 z.2 f g
  map_id x := (generalK3 hMGU).2.1 x.1 x.2

/-- **The identification (a), as a transfer** from L2's `Fam_×(M)` to L4's: `homOfFamHom` on the
lists `i :: l`, by `HomFamHomBijectionStatement` and `HomFamHomFunctorStatement`. -/
def bt_l4T (hM : MIffInMStatement) (hBij : HomFamHomBijectionStatement)
    (hFun : HomFamHomFunctorStatement) : bt_Transfer bt_famCat bt_l4Cat where
  I := Nat × List Nat
  a x := x.1 :: x.2
  b x := ctxOfList (x.1 :: x.2)
  F _ _ f := homOfFamHom hM f
  inj _ _ f g h := ((hBij hM _ _).1 f).symm.trans
    ((congrArg (famHomOfHom hM) h).trans ((hBij hM _ _).1 g))
  surj _ _ g := ⟨famHomOfHom hM g, (hBij hM _ _).2 g⟩
  map_comp _ _ _ g f := (hFun hM).2 _ _ _ f g
  map_id _ := (hFun hM).1 _

/-! ## 4. The stages, up to isomorphism -/

section Stages

/-- **`famObj l` is reusable**, by definition. -/
theorem bt_famObj_reusable (l : List Nat) : IsReusable hMGU (famObj hMGU l) :=
  ⟨parList l, isNegPar_parList l, rfl⟩

/-- **Every reusable object is isomorphic to a `famObj (i :: l)`**
(`ReusableIsoFamObjStatement`). -/
theorem bt_reach_reusable (hR : ReusableIsoFamObjStatement hMGU) :
    (bt_cCat hMGU).Reach (IsReusable hMGU) (bt_k3T hMGU).InB := by
  intro Z hZ
  obtain ⟨i, l, θ, θ', h₁, h₂⟩ := hR Z hZ
  exact ⟨famObj hMGU (i :: l), ⟨(i, l), rfl⟩, θ', θ, h₂, h₁⟩

/-- **Every `famObj (i :: l)` is reusable.** -/
theorem bt_reach_famObj : (bt_cCat hMGU).Reach (bt_k3T hMGU).InB (IsReusable hMGU) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, bt_famObj_reusable hMGU _, (bt_cCat hMGU).id _, bt_Cat.isIso_id _⟩

/-- **Every object of `C` is isomorphic to a `famObj (i :: l)`**, given that every object of `C` is
reusable. -/
theorem bt_reach_all (hEvery : EveryObjectReusableStatement hMGU)
    (hR : ReusableIsoFamObjStatement hMGU) :
    (bt_cCat hMGU).Reach (fun _ => True) (bt_k3T hMGU).InB :=
  fun Z _ => bt_reach_reusable hMGU hR Z (hEvery Z)

/-- **Every object of L4's `Fam_×(M)` is a `ctxOfList (b₀ :: bs)`** (`CtxOfListStatement`). -/
theorem bt_ctx_cases (hCtx : CtxOfListStatement) (B : ProbeFamM.Ctx) (hB : ProbeFamM.ObC B) :
    ∃ b₀ bs, B = ctxOfList (b₀ :: bs) := by
  have hB' := hCtx.2.1 B
  generalize listOfCtx B = L at hB'
  cases L with
  | nil =>
      subst hB'
      exact absurd hB (Nat.lt_irrefl 0)
  | cons b₀ bs => exact ⟨b₀, bs, hB'.symm⟩

variable (hM : MIffInMStatement) (hBij : HomFamHomBijectionStatement)
  (hFun : HomFamHomFunctorStatement)

/-- **Every object of L4's `Fam_×(M)` is an indexed one**, `ctxOfList (i :: l)`. -/
theorem bt_reach_obC (hCtx : CtxOfListStatement) :
    bt_l4Cat.Reach ProbeFamM.ObC (bt_l4T hM hBij hFun).InB := by
  intro B hB
  obtain ⟨b₀, bs, rfl⟩ := bt_ctx_cases hCtx B hB
  exact ⟨_, ⟨(b₀, bs), rfl⟩, bt_l4Cat.id _, bt_Cat.isIso_id _⟩

/-- **Every `ctxOfList (i :: l)` is an object of L4's `Fam_×(M)`.** -/
theorem bt_reach_ctxOfList : bt_l4Cat.Reach (bt_l4T hM hBij hFun).InB ProbeFamM.ObC := by
  rintro _ ⟨x, rfl⟩
  exact ⟨ctxOfList (x.1 :: x.2), Nat.zero_lt_succ x.2.length, bt_l4Cat.id _, bt_Cat.isIso_id _⟩

end Stages

/-! ## 5. The notions of `C` and of L4's `Fam_×(M)` are the abstract ones -/

section Bridges

variable {E Γ Δ : CObj (admStar hMGU)}

/-- **`CHasPullback` is `HasPullback` in `bt_cCat`.** -/
theorem bt_cHasPullback_iff (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ)
    (σ : CHom hMGU Δ Γ) : CHasPullback Ob p σ ↔ (bt_cCat hMGU).HasPullback Ob p σ := by
  constructor
  · rintro ⟨P, hP, c, hc⟩
    exact ⟨P, hP, ⟨c.fst, c.snd, c.comm⟩, fun D hD d => hc D hD ⟨d.fst, d.snd, d.comm⟩⟩
  · rintro ⟨P, hP, c, hc⟩
    exact ⟨P, hP, ⟨c.fst, c.snd, c.comm⟩, fun D hD d => hc D hD ⟨d.fst, d.snd, d.comm⟩⟩

/-- **`CCarrable` is `Carrable` in `bt_cCat`.** -/
theorem bt_cCarrable_iff (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ) :
    CCarrable Ob p ↔ (bt_cCat hMGU).Carrable Ob p :=
  ⟨fun h Δ hΔ σ => (bt_cHasPullback_iff hMGU Ob p σ).mp (h Δ hΔ σ),
    fun h Δ hΔ σ => (bt_cHasPullback_iff hMGU Ob p σ).mpr (h Δ hΔ σ)⟩

/-- **Having no `CCone` is `NoCone` in `bt_cCat`.** -/
theorem bt_cNoCone_iff (Ob : CObj (admStar hMGU) → Prop) (p : CHom hMGU E Γ)
    (σ : CHom hMGU Δ Γ) :
    (∀ D, Ob D → CCone p σ D → False) ↔ (bt_cCat hMGU).NoCone Ob p σ :=
  ⟨fun h D hD d => h D hD ⟨d.fst, d.snd, d.comm⟩, fun h D hD d => h D hD ⟨d.fst, d.snd, d.comm⟩⟩

/-- **`NoWeak` in `bt_cCat`, read on `CCone`.** -/
theorem bt_cNoWeak {Ob : CObj (admStar hMGU) → Prop} {S : CObj (admStar hMGU)}
    {p : CHom hMGU E Γ} {σ : CHom hMGU Δ Γ} (h : (bt_cCat hMGU).NoWeak Ob p σ S)
    (R : CObj (admStar hMGU)) (hR : Ob R) (c : CCone p σ R)
    (hc : ∀ d : CCone p σ S, ∃ m : CHom hMGU S R, c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) :
    False :=
  h R hR ⟨c.fst, c.snd, c.comm⟩ fun d => hc ⟨d.fst, d.snd, d.comm⟩

variable {E Γ Δ : ProbeFamM.Ctx}

/-- **L4's `HasPullback` is `HasPullback` in `bt_l4Cat`.** -/
theorem bt_l4HasPullback_iff (Ob : ProbeFamM.Ctx → Prop) (p : ProbeFamM.Hom E Γ)
    (σ : ProbeFamM.Hom Δ Γ) : ProbeFamM.HasPullback Ob p σ ↔ bt_l4Cat.HasPullback Ob p σ := by
  constructor
  · rintro ⟨P, hP, c, hc⟩
    exact ⟨P, hP, ⟨c.fst, c.snd, c.comm⟩, fun D hD d => hc D hD ⟨d.fst, d.snd, d.comm⟩⟩
  · rintro ⟨P, hP, c, hc⟩
    exact ⟨P, hP, ⟨c.fst, c.snd, c.comm⟩, fun D hD d => hc D hD ⟨d.fst, d.snd, d.comm⟩⟩

/-- **L4's `Carrable` is `Carrable` in `bt_l4Cat`.** -/
theorem bt_l4Carrable_iff (Ob : ProbeFamM.Ctx → Prop) (p : ProbeFamM.Hom E Γ) :
    ProbeFamM.Carrable Ob p ↔ bt_l4Cat.Carrable Ob p :=
  ⟨fun h Δ hΔ σ => (bt_l4HasPullback_iff Ob p σ).mp (h Δ hΔ σ),
    fun h Δ hΔ σ => (bt_l4HasPullback_iff Ob p σ).mpr (h Δ hΔ σ)⟩

/-- **Having no L4 `Cone` is `NoCone` in `bt_l4Cat`.** -/
theorem bt_l4NoCone_iff (Ob : ProbeFamM.Ctx → Prop) (p : ProbeFamM.Hom E Γ)
    (σ : ProbeFamM.Hom Δ Γ) :
    (∀ D, Ob D → ProbeFamM.Cone p σ D → False) ↔ bt_l4Cat.NoCone Ob p σ :=
  ⟨fun h D hD d => h D hD ⟨d.fst, d.snd, d.comm⟩, fun h D hD d => h D hD ⟨d.fst, d.snd, d.comm⟩⟩

/-- **The conclusion of L4's `no_weak_pullback_of_ground` is `NoWeak` in `bt_l4Cat`**, for all
apexes. -/
theorem bt_l4NoWeak {S : ProbeFamM.Ctx} {p : ProbeFamM.Hom E Γ} {σ : ProbeFamM.Hom Δ Γ}
    (h : ∀ (R : ProbeFamM.Ctx) (c : ProbeFamM.Cone p σ R),
      (∀ d : ProbeFamM.Cone p σ S, ∃ m : ProbeFamM.Hom S R,
        c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) → False) :
    bt_l4Cat.NoWeak (fun _ => True) p σ S :=
  fun R _ c hc => h R ⟨c.fst, c.snd, c.comm⟩ fun d => hc ⟨d.fst, d.snd, d.comm⟩

end Bridges

/-! ## 6. Products, slices and reindexings -/

section Products

/-- **Concatenation is a product in L2's `Fam_×(M)`**, for all test lists (`FamHom.fst_pair`,
`FamHom.snd_pair`, `FamHom.pair_fst_snd`). -/
theorem bt_fam_isProd (Ob : List Nat → Prop) (γs γs' : List Nat) :
    bt_famCat.IsProd Ob (FamHom.fst γs γs') (FamHom.snd γs γs') := by
  intro Z _ f g
  refine ⟨FamHom.pair f g, ⟨FamHom.fst_pair f g, FamHom.snd_pair f g⟩, fun h' h₁ h₂ => ?_⟩
  have h₁' : FamHom.comp (FamHom.fst γs γs') h' = f := h₁
  have h₂' : FamHom.comp (FamHom.snd γs γs') h' = g := h₂
  rw [← FamHom.pair_fst_snd h', h₁', h₂']

/-- **Fox's second projection `π₂ : Γ ⅋ B → B`, as an arrow of `C`.** -/
noncomputable def bt_parProj₂ (Γ B : CObj (admStar hMGU)) :
    CHom hMGU ((admCotensor hMGU).parObj Γ B) B :=
  ⟨(admCotensor hMGU).proj₂ Γ B, (admCotensor hMGU).proj₂_isCMor Γ B⟩

/-- **Fox's theorem, as a product of `C`** (`Cotensor.isProductIn`), for all test objects. -/
theorem bt_fox_isProd (Ob : CObj (admStar hMGU) → Prop) (Γ B : CObj (admStar hMGU)) :
    (bt_cCat hMGU).IsProd Ob (parProj₁ Γ B) (bt_parProj₂ hMGU Γ B) := by
  intro Z _ f g
  obtain ⟨-, -, hP⟩ := (admCotensor hMGU).isProductIn Γ B
  obtain ⟨h, hh, e₁, e₂, hu⟩ := hP Z f.1 g.1 f.2 g.2
  exact ⟨⟨h, hh⟩, ⟨Subtype.ext e₁, Subtype.ext e₂⟩, fun h' h₁ h₂ => Subtype.ext
    (hu h'.1 h'.2 (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))⟩

end Products

section Slices

variable {B₀ E Γ Δ : CObj (admStar hMGU)}

/-- **Pullbacks in a slice of `C` are the pullbacks of `C`** (L4's
`ProbeFamM.hasSlicePullback_iff`, read in `C`). -/
theorem bt_cHasSlicePullback_iff (Ob : CObj (admStar hMGU) → Prop) (γ : CHom hMGU Γ B₀)
    (p : CHom hMGU E Γ) (σ : CHom hMGU Δ Γ) :
    CHasSlicePullback Ob γ p σ ↔ CHasPullback Ob p σ := by
  constructor
  · rintro ⟨P, hP, π, c, hc⟩
    refine ⟨P, hP, c.toCCone, fun D hD e => ?_⟩
    obtain ⟨m, ⟨-, hm₁, hm₂⟩, hu⟩ := hc D hD _ ⟨e, rfl⟩
    refine ⟨m, ⟨hm₁, hm₂⟩, fun m' h₁ h₂ => hu m' ?_ h₁ h₂⟩
    rw [← c.over, ← CHom.comp_assoc]
    exact congrArg (fun f => (γ.comp p).comp f) h₁
  · rintro ⟨P, hP, c, hc⟩
    refine ⟨P, hP, (γ.comp p).comp c.fst, ⟨c, rfl⟩, fun D hD d e => ?_⟩
    obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := hc D hD e.toCCone
    refine ⟨m, ⟨?_, hm₁, hm₂⟩, fun m' _ h₁ h₂ => hu m' h₁ h₂⟩
    rw [← CHom.comp_assoc]
    change (γ.comp p).comp (c.fst.comp m) = d
    rw [hm₁]
    exact e.over

/-- **Carrability in a slice of `C` is carrability in `C`** (L4's `ProbeFamM.sliceCarrable_iff`,
read in `C`). -/
theorem bt_cSliceCarrable_iff (Ob : CObj (admStar hMGU) → Prop) (γ : CHom hMGU Γ B₀)
    (p : CHom hMGU E Γ) : CSliceCarrable Ob γ p ↔ CCarrable Ob p :=
  ⟨fun h Δ hΔ σ => (bt_cHasSlicePullback_iff hMGU Ob γ p σ).mp (h Δ hΔ σ),
    fun h Δ hΔ σ => (bt_cHasSlicePullback_iff hMGU Ob γ p σ).mpr (h Δ hΔ σ)⟩

end Slices

section Reindex

/-- **A reindexing of L4's families**: each component from the one at the same position, with the
term `x`. -/
def bt_reindex (Δ Γ : ProbeFamM.Ctx) (hlen : Γ.len = Δ.len)
    (hsort : ∀ k : Fin Γ.len, Δ.sort (Fin.cast hlen k) = Γ.sort k) : ProbeFamM.Hom Δ Γ where
  att := Fin.cast hlen
  term _ := X
  typed k := ProbeFamM.M_X_iff.mpr (hsort k)

/-- **A reindexing is an isomorphism** (L4's `ProbeFamM.Hom.isIso_of_bijective`). -/
theorem bt_reindex_isIso (Δ Γ : ProbeFamM.Ctx) (hlen : Γ.len = Δ.len)
    (hsort : ∀ k : Fin Γ.len, Δ.sort (Fin.cast hlen k) = Γ.sort k) :
    bt_l4Cat.IsIso (bt_reindex Δ Γ hlen hsort) :=
  ProbeFamM.Hom.isIso_of_bijective _ (fun _ => rfl)
    (fun _ _ h => Fin.ext (by have h' := congrArg Fin.val h; exact h'))
    (fun j => ⟨Fin.cast hlen.symm j, Fin.ext rfl⟩)

/-- **`ctxOfList [e]` is `Y_e`**, up to reindexing. -/
def bt_single (e : Nat) : ProbeFamM.Hom (ctxOfList [e]) (ProbeFamM.single e) :=
  bt_reindex _ _ rfl fun k => match k with
    | ⟨0, _⟩ => rfl

/-- **`Y_e` is `ctxOfList [e]`**, up to reindexing. -/
def bt_single' (e : Nat) : ProbeFamM.Hom (ProbeFamM.single e) (ctxOfList [e]) :=
  bt_reindex _ _ rfl fun k => match k with
    | ⟨0, _⟩ => rfl

/-- **`ctxOfList (γs ++ βs)` is `ctxOfList γs ⅋ ctxOfList βs`**, up to reindexing. -/
def bt_appendIso (γs βs : List Nat) :
    ProbeFamM.Hom (ctxOfList (γs ++ βs)) ((ctxOfList γs).append (ctxOfList βs)) :=
  bt_reindex _ _ List.length_append.symm fun k => by
    induction k using Fin.addCases with
    | left j =>
        rw [ProbeFamM.Ctx.append_sort_castAdd]
        exact List.getElem_append_left j.isLt
    | right j =>
        rw [ProbeFamM.Ctx.append_sort_natAdd]
        have hj : j.val < βs.length := j.isLt
        show (γs ++ βs)[γs.length + j.val]'(by
            rw [List.length_append]; exact Nat.add_lt_add_left hj _) = βs[j.val]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp

/-- **`ctxOfList (δs ++ [0])` is `ctxOfList δs ⅋ Y₀`**, up to reindexing. -/
def bt_starIso (δs : List Nat) :
    ProbeFamM.Hom (ctxOfList (δs ++ [0])) ((ctxOfList δs).append (ProbeFamM.single 0)) :=
  bt_reindex _ _ (List.length_append (as := δs) (bs := [0])).symm fun k => by
    induction k using Fin.addCases with
    | left j =>
        rw [ProbeFamM.Ctx.append_sort_castAdd]
        exact List.getElem_append_left j.isLt
    | right j =>
        rw [ProbeFamM.Ctx.append_sort_natAdd]
        have hj : j.val < 1 := j.isLt
        show (δs ++ [0])[δs.length + j.val]'(by
            rw [List.length_append]; exact Nat.add_lt_add_left hj _) = 0
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp

/-- **`bt_single e` is an isomorphism.** -/
theorem bt_single_isIso (e : Nat) : bt_l4Cat.IsIso (bt_single e) :=
  bt_reindex_isIso _ _ _ _

/-- **`bt_single' e` is an isomorphism.** -/
theorem bt_single'_isIso (e : Nat) : bt_l4Cat.IsIso (bt_single' e) :=
  bt_reindex_isIso _ _ _ _

/-- **`bt_appendIso γs βs` is an isomorphism.** -/
theorem bt_appendIso_isIso (γs βs : List Nat) : bt_l4Cat.IsIso (bt_appendIso γs βs) :=
  bt_reindex_isIso _ _ _ _

/-- **`bt_starIso δs` is an isomorphism.** -/
theorem bt_starIso_isIso (δs : List Nat) : bt_l4Cat.IsIso (bt_starIso δs) :=
  bt_reindex_isIso _ _ _ _

/-- **L4's `fst`, after `bt_appendIso`, is L2's `FamHom.fst`.** -/
theorem bt_fst_appendIso (hM : MIffInMStatement) (γs βs : List Nat) :
    (ProbeFamM.fst (ctxOfList γs) (ctxOfList βs)).comp (bt_appendIso γs βs) =
      homOfFamHom hM (FamHom.fst γs βs) :=
  ProbeFamM.Hom.ext rfl rfl

/-- **L4's `indexDotX i e` is `famIndexDotX i e`**, between the reindexings `bt_single`. -/
theorem bt_indexDotX_eq (hM : MIffInMStatement) (i e : Nat) :
    ProbeFamM.indexDotX i e =
      (bt_single i).comp ((homOfFamHom hM (famIndexDotX i e)).comp (bt_single' e)) := by
  refine ProbeFamM.Hom.ext (funext fun k => ProbeFamM.fin_one_eq _ _) (funext fun k => ?_)
  simp [ProbeFamM.indexDotX, bt_single, bt_single', bt_reindex, homOfFamHom, famIndexDotX]

/-- **The same, as a commuting square.** -/
theorem bt_indexDotX_comp (hM : MIffInMStatement) (i e : Nat) :
    (ProbeFamM.indexDotX i e).comp (bt_single e) =
      (bt_single i).comp (homOfFamHom hM (famIndexDotX i e)) := by
  refine ProbeFamM.Hom.ext (funext fun k => ProbeFamM.fin_one_eq _ _) (funext fun k => ?_)
  simp [ProbeFamM.indexDotX, bt_single, bt_reindex, homOfFamHom, famIndexDotX]

end Reindex

/-! ## 7. The transfer -/

/-- **Carrability transfers through K3** (`CarrableTransferStatement`; not one of L4's theorems,
but the step that its theorems below go through): `famK3F f` is carrable in `C`, with the reusable
stages, exactly when `homOfFamHom f` is carrable in L4's `Fam_×(M)`, with the stages `ObC`.

Proof. In `C`, the reusable stages may be replaced by the `famObj (i :: l)`, by
`ReusableIsoFamObjStatement` (`Carrable.mono`). K3 carries carrability with the stages
`famObj (i :: l)` to carrability in L2's `Fam_×(M)` with the stages `i :: l`
(`bt_Transfer.carrable_iff`), and the identification (a) carries that to L4's `Fam_×(M)` with the
stages `ctxOfList (i :: l)`. These are all of `ObC`, by `CtxOfListStatement`. -/
theorem carrableTransfer_of (hBij : HomFamHomBijectionStatement)
    (hFun : HomFamHomFunctorStatement) (hCtx : CtxOfListStatement)
    (hR : ReusableIsoFamObjStatement hMGU) : CarrableTransferStatement hMGU := by
  intro hM i l j l' f
  rw [bt_cCarrable_iff hMGU, bt_l4Carrable_iff]
  constructor
  · intro h
    have h₁ : (bt_cCat hMGU).Carrable (bt_k3T hMGU).InB (famK3F hMGU i l j l' f) :=
      h.mono (bt_reach_reusable hMGU hR) (bt_reach_famObj hMGU)
    have h₂ : bt_famCat.Carrable (bt_k3T hMGU).InA f :=
      (bt_Transfer.carrable_iff (T := bt_k3T hMGU) (x := (i, l)) (y := (j, l')) f).mpr h₁
    have h₃ : bt_l4Cat.Carrable (bt_l4T hM hBij hFun).InB (homOfFamHom hM f) :=
      (bt_Transfer.carrable_iff (T := bt_l4T hM hBij hFun) (x := (i, l)) (y := (j, l')) f).mp h₂
    exact h₃.mono (bt_reach_ctxOfList hM hBij hFun) (bt_reach_obC hM hBij hFun hCtx)
  · intro h
    have h₃ : bt_l4Cat.Carrable (bt_l4T hM hBij hFun).InB (homOfFamHom hM f) :=
      h.mono (bt_reach_obC hM hBij hFun hCtx) (bt_reach_ctxOfList hM hBij hFun)
    have h₂ : bt_famCat.Carrable (bt_k3T hMGU).InA f :=
      (bt_Transfer.carrable_iff (T := bt_l4T hM hBij hFun) (x := (i, l)) (y := (j, l')) f).mpr h₃
    have h₁ : (bt_cCat hMGU).Carrable (bt_k3T hMGU).InB (famK3F hMGU i l j l' f) :=
      (bt_Transfer.carrable_iff (T := bt_k3T hMGU) (x := (i, l)) (y := (j, l')) f).mp h₂
    exact h₁.mono (bt_reach_famObj hMGU) (bt_reach_reusable hMGU hR)

/-! ## 8. F3.4 -/

/-- **Agent E's Theorem S in `C`** (`CarrableIffInjectiveXStatement`), transported from L4's
`ProbeFamM.carrable_iff_injective_X`: `famK3F (φ, t)` is carrable in `C` exactly when `φ` is
injective and every `t_k` is `x`. By `carrableTransfer_of`, then L4's theorem with the stages
`ObC`, which contain `Y₀` (`Nat.one_pos`) and are closed under `Ctx.append`
(`ProbeFamM.obC_append`). -/
theorem carrableIffInjectiveX_of (hM : MIffInMStatement) (hBij : HomFamHomBijectionStatement)
    (hFun : HomFamHomFunctorStatement) (hCtx : CtxOfListStatement)
    (hR : ReusableIsoFamObjStatement hMGU) : CarrableIffInjectiveXStatement hMGU := by
  intro i l j l' f
  rw [carrableTransfer_of hMGU hBij hFun hCtx hR hM i l j l' f]
  exact ProbeFamM.carrable_iff_injective_X (Ob := ProbeFamM.ObC) Nat.one_pos
    (fun _ B h => ProbeFamM.obC_append B h) (homOfFamHom hM f)

/-- **The family of a concatenation is a product in `C`**: K3 carries L2's product
`(γs ++ βs, FamHom.fst, FamHom.snd)` (`bt_fam_isProd`) to a product of `famObj γs` and
`famObj βs`, first for the test objects `famObj (i :: l)` (`bt_Transfer.isProd_map`), then for all
reusable ones (`ReusableIsoFamObjStatement`). -/
theorem bt_isProd_famAppend (hR : ReusableIsoFamObjStatement hMGU) (g₀ : Nat) (gs : List Nat)
    (b₀ : Nat) (bs : List Nat) :
    (bt_cCat hMGU).IsProd (IsReusable hMGU)
      (famK3F hMGU g₀ (gs ++ b₀ :: bs) g₀ gs (FamHom.fst (g₀ :: gs) (b₀ :: bs)))
      (famK3F hMGU g₀ (gs ++ b₀ :: bs) b₀ bs (FamHom.snd (g₀ :: gs) (b₀ :: bs))) :=
  (bt_Transfer.isProd_map (T := bt_k3T hMGU) (w := (g₀, gs ++ b₀ :: bs)) (y := (g₀, gs))
    (v := (b₀, bs)) (bt_fam_isProd _ (g₀ :: gs) (b₀ :: bs))).mono (bt_reach_reusable hMGU hR)

/-- **F3.4 on the families, the forward direction**: if `famK3F f` is carrable in `C`, it is the
first projection of a product of `famObj (g₀ :: gs)` and a reusable object, or an isomorphism.
L4's `ProbeFamM.carrable_iff_projection` gives `θ : E ≅ Γ ⅋ B` with `fst ∘ θ = homOfFamHom f`, or
an isomorphism. After `bt_appendIso`, `θ` is the image of an isomorphism `θF` of L2's `Fam_×(M)`
with `FamHom.fst ∘ θF = f`, and K3 carries it to `C` (`bt_isProd_famAppend`,
`IsProd.comp_iso`). -/
theorem bt_famProjection (hM : MIffInMStatement) (hBij : HomFamHomBijectionStatement)
    (hFun : HomFamHomFunctorStatement) (hCtx : CtxOfListStatement)
    (hR : ReusableIsoFamObjStatement hMGU) {e₀ g₀ : Nat} {es gs : List Nat}
    (f : FamHom (e₀ :: es) (g₀ :: gs))
    (hf : (bt_cCat hMGU).Carrable (IsReusable hMGU) (famK3F hMGU e₀ es g₀ gs f)) :
    (∃ B, IsReusable hMGU B ∧ ∃ q : CHom hMGU (famObj hMGU (e₀ :: es)) B,
      (bt_cCat hMGU).IsProd (IsReusable hMGU) (famK3F hMGU e₀ es g₀ gs f) q) ∨
      (bt_cCat hMGU).IsIso (famK3F hMGU e₀ es g₀ gs f) := by
  have hL : ProbeFamM.Carrable ProbeFamM.ObC (homOfFamHom hM f) :=
    (carrableTransfer_of hMGU hBij hFun hCtx hR hM e₀ es g₀ gs f).mp
      ((bt_cCarrable_iff hMGU _ _).mpr hf)
  rcases (ProbeFamM.carrable_iff_projection _).mp hL with ⟨B, hB, θ, hθ, hfst⟩ | hiso
  · left
    obtain ⟨b₀, bs, rfl⟩ := bt_ctx_cases hCtx B hB
    obtain ⟨ι', hι₁, hι₂⟩ : ∃ ι' : ProbeFamM.Hom ((ctxOfList (g₀ :: gs)).append
          (ctxOfList (b₀ :: bs))) (ctxOfList ((g₀ :: gs) ++ (b₀ :: bs))),
        (bt_appendIso (g₀ :: gs) (b₀ :: bs)).comp ι' = ProbeFamM.Hom.id _ ∧
          ι'.comp (bt_appendIso (g₀ :: gs) (b₀ :: bs)) = ProbeFamM.Hom.id _ :=
      bt_appendIso_isIso (g₀ :: gs) (b₀ :: bs)
    have hθ₁ : bt_l4Cat.IsIso (ι'.comp θ) :=
      bt_Cat.IsIso.comp ⟨bt_appendIso (g₀ :: gs) (b₀ :: bs), hι₂, hι₁⟩ hθ
    obtain ⟨θF, hθF⟩ : ∃ θF : FamHom (e₀ :: es) (g₀ :: (gs ++ b₀ :: bs)),
        homOfFamHom hM θF = ι'.comp θ :=
      ⟨famHomOfHom hM (ι'.comp θ), (hBij hM _ _).2 _⟩
    have hθFiso : bt_famCat.IsIso θF :=
      (bt_Transfer.isIso_iff (T := bt_l4T hM hBij hFun) (x := (e₀, es))
        (y := (g₀, gs ++ b₀ :: bs)) θF).mpr (by
          show bt_l4Cat.IsIso (homOfFamHom hM θF)
          rw [hθF]
          exact hθ₁)
    have hcomp : FamHom.comp (FamHom.fst (g₀ :: gs) (b₀ :: bs)) θF = f := by
      apply (bt_l4T hM hBij hFun).inj (e₀, es) (g₀, gs)
      show homOfFamHom hM (FamHom.comp (FamHom.fst (g₀ :: gs) (b₀ :: bs)) θF) = homOfFamHom hM f
      rw [(hFun hM).2, hθF, ← bt_fst_appendIso hM, ← hfst, ProbeFamM.Hom.comp_assoc,
        ← ProbeFamM.Hom.comp_assoc (bt_appendIso _ _), hι₁, ProbeFamM.Hom.id_comp]
    have hiso : (bt_cCat hMGU).IsIso (famK3F hMGU e₀ es g₀ (gs ++ b₀ :: bs) θF) :=
      (bt_Transfer.isIso_iff (T := bt_k3T hMGU) (x := (e₀, es)) (y := (g₀, gs ++ b₀ :: bs))
        θF).mp hθFiso
    have hprod : (bt_cCat hMGU).IsProd (IsReusable hMGU)
        ((famK3F hMGU g₀ (gs ++ b₀ :: bs) g₀ gs (FamHom.fst (g₀ :: gs) (b₀ :: bs))).comp
          (famK3F hMGU e₀ es g₀ (gs ++ b₀ :: bs) θF))
        ((famK3F hMGU g₀ (gs ++ b₀ :: bs) b₀ bs (FamHom.snd (g₀ :: gs) (b₀ :: bs))).comp
          (famK3F hMGU e₀ es g₀ (gs ++ b₀ :: bs) θF)) :=
      (bt_isProd_famAppend hMGU hR g₀ gs b₀ bs).comp_iso hiso
    have key : famK3F hMGU e₀ es g₀ gs f =
        (famK3F hMGU g₀ (gs ++ b₀ :: bs) g₀ gs (FamHom.fst (g₀ :: gs) (b₀ :: bs))).comp
          (famK3F hMGU e₀ es g₀ (gs ++ b₀ :: bs) θF) := by
      rw [← famK3F_comp]
      exact congrArg _ hcomp.symm
    rw [← key] at hprod
    exact ⟨famObj hMGU (b₀ :: bs), bt_famObj_reusable hMGU _, _, hprod⟩
  · right
    exact (bt_Transfer.isIso_iff (T := bt_k3T hMGU) (x := (e₀, es)) (y := (g₀, gs)) f).mp
      ((bt_Transfer.isIso_iff (T := bt_l4T hM hBij hFun) (x := (e₀, es)) (y := (g₀, gs)) f).mpr
        hiso)

/-- **F3.4 in `C`, the forward direction**: a carrable `p : E → Γ` between reusable objects is
isomorphic over `Γ` to Fox's `π₁ : Γ ⅋ B → Γ`, or is an isomorphism. Move `p` to the families
`famObj e → famObj g` (`ReusableIsoFamObjStatement`, `Carrable.comp_iso`, `Carrable.iso_comp`),
apply `bt_famProjection`, move the product back (`IsProd.comp_iso`, `IsProd.iso_comp`), and
compare it with Fox's (`IsProd.iso`). -/
theorem bt_projection_of_carrable (hM : MIffInMStatement) (hBij : HomFamHomBijectionStatement)
    (hFun : HomFamHomFunctorStatement) (hCtx : CtxOfListStatement)
    (hR : ReusableIsoFamObjStatement hMGU) {E Γ : CObj (admStar hMGU)} (hE : IsReusable hMGU E)
    (hΓ : IsReusable hMGU Γ) {p : CHom hMGU E Γ}
    (hp : (bt_cCat hMGU).Carrable (IsReusable hMGU) p) :
    (∃ B, IsReusable hMGU B ∧ ∃ θ : CHom hMGU E ((admCotensor hMGU).parObj Γ B),
      CIsIso θ ∧ (parProj₁ Γ B).comp θ = p) ∨ CIsIso p := by
  obtain ⟨e₀, es, θE, θE', hE₁, hE₂⟩ := hR E hE
  obtain ⟨g₀, gs, θΓ, θΓ', hΓ₁, hΓ₂⟩ := hR Γ hΓ
  have hp' : (bt_cCat hMGU).Carrable (IsReusable hMGU) (θΓ.comp (p.comp θE')) :=
    (hp.comp_iso ⟨θE, hE₂, hE₁⟩).iso_comp ⟨θΓ', hΓ₁, hΓ₂⟩
  obtain ⟨f, hf⟩ := famK3F_surjective hMGU e₀ es g₀ gs (θΓ.comp (p.comp θE'))
  have hpeq : p = θΓ'.comp ((famK3F hMGU e₀ es g₀ gs f).comp θE) := by
    rw [hf, ← CHom.comp_assoc, ← CHom.comp_assoc, hE₂, CHom.comp_id, CHom.comp_assoc, hΓ₂,
      CHom.id_comp]
  rw [← hf] at hp'
  rcases bt_famProjection hMGU hM hBij hFun hCtx hR f hp' with ⟨B, hB, q, hq⟩ | hiso
  · left
    have hq' : (bt_cCat hMGU).IsProd (IsReusable hMGU)
        (θΓ'.comp ((famK3F hMGU e₀ es g₀ gs f).comp θE)) (q.comp θE) :=
      (hq.comp_iso ⟨θE', hE₁, hE₂⟩).iso_comp ⟨θΓ, hΓ₂, hΓ₁⟩
    rw [← hpeq] at hq'
    obtain ⟨θ, hθ, h₁, -⟩ := hq'.iso (bt_fox_isProd hMGU _ Γ B) hE (hΓ.par hMGU hB)
    exact ⟨B, hB, θ, hθ, h₁⟩
  · right
    rw [hpeq]
    exact bt_Cat.IsIso.comp ⟨θΓ, hΓ₂, hΓ₁⟩ (bt_Cat.IsIso.comp hiso ⟨θE', hE₁, hE₂⟩)

/-- **A projection, up to isomorphism, is carrable in `C`** (L4's `ProbeFamM.carrable_fst` and
`ProbeFamM.Carrable.comp_isIso`): the pullback of `π₁ : Γ ⅋ B → Γ` along `σ : Δ → Γ` is
`Δ ⅋ B`, which is reusable (`IsReusable.par`). -/
theorem bt_carrable_parProj {E Γ B : CObj (admStar hMGU)} (hB : IsReusable hMGU B)
    {θ : CHom hMGU E ((admCotensor hMGU).parObj Γ B)} (hθ : CIsIso θ) :
    (bt_cCat hMGU).Carrable (IsReusable hMGU) ((parProj₁ Γ B).comp θ) :=
  bt_Cat.carrable_of_isProd ((bt_fox_isProd hMGU _ Γ B).comp_iso hθ) fun Δ hΔ =>
    ⟨_, hΔ.par hMGU hB, parProj₁ Δ B, bt_parProj₂ hMGU Δ B, bt_fox_isProd hMGU _ Δ B⟩

/-- **F3.4 in `C`** (`CarrableIffProjectionStatement`), transported from L4's
`ProbeFamM.carrable_iff_projection`: a comonoid morphism `p : E → Γ` between reusable objects is
carrable in `C` exactly when it is isomorphic over `Γ` to Fox's `π₁ : Γ ⅋ B → Γ`, with `B`
reusable, or is an isomorphism. Forward: `bt_projection_of_carrable`, through L4's theorem. Back:
`bt_carrable_parProj` and `bt_Cat.carrable_of_isIso`. -/
theorem carrableIffProjection_of (hM : MIffInMStatement) (hBij : HomFamHomBijectionStatement)
    (hFun : HomFamHomFunctorStatement) (hCtx : CtxOfListStatement)
    (hR : ReusableIsoFamObjStatement hMGU) : CarrableIffProjectionStatement hMGU := by
  intro E Γ hE hΓ p
  rw [bt_cCarrable_iff]
  constructor
  · exact bt_projection_of_carrable hMGU hM hBij hFun hCtx hR hE hΓ
  · rintro (⟨B, hB, θ, hθ, rfl⟩ | hiso)
    · exact bt_carrable_parProj hMGU hB hθ
    · exact bt_Cat.carrable_of_isIso _ hiso

/-- **F3.4 in every slice of `C`** (`SliceCarrableIffProjectionStatement`), transported from L4's
`ProbeFamM.sliceCarrable_iff_projection`: L4's reduction `ProbeFamM.sliceCarrable_iff`, read in `C`
(`bt_cSliceCarrable_iff`), then `carrableIffProjection_of`. -/
theorem sliceCarrableIffProjection_of (hM : MIffInMStatement)
    (hBij : HomFamHomBijectionStatement) (hFun : HomFamHomFunctorStatement)
    (hCtx : CtxOfListStatement) (hR : ReusableIsoFamObjStatement hMGU) :
    SliceCarrableIffProjectionStatement hMGU := by
  intro B₀ E Γ hE hΓ γ p
  exact (bt_cSliceCarrable_iff hMGU _ γ p).trans
    (carrableIffProjection_of hMGU hM hBij hFun hCtx hR E Γ hE hΓ p)

/-! ## 9. F3.7 -/

/-- **F3.7 in `C`** (`NotCarrableOfGroundStatement`), transported from L4's
`ProbeFamM.not_carrable_of_ground`: if some output term of `f` is ground, `famK3F f` is not
carrable in `C`. By `carrableTransfer_of`, then L4's theorem with the stages `ObC`, which contain
`Y₀` and `E ⅋ Y₀`. -/
theorem notCarrableOfGround_of (hM : MIffInMStatement) (hBij : HomFamHomBijectionStatement)
    (hFun : HomFamHomFunctorStatement) (hCtx : CtxOfListStatement)
    (hR : ReusableIsoFamObjStatement hMGU) : NotCarrableOfGroundStatement hMGU := by
  intro i l j l' f k₀ hg hc
  exact ProbeFamM.not_carrable_of_ground (Ob := ProbeFamM.ObC) Nat.one_pos (homOfFamHom hM f)
    (k₀ := k₀) hg (ProbeFamM.obC_append _ (Nat.zero_lt_succ l.length))
    ((carrableTransfer_of hMGU hBij hFun hCtx hR hM i l j l' f).mp hc)

/-- **The core of F3.7 in `C`, for a reusable apex** (`NoWeakPullbackOfGroundStatement` with
`IsReusable hMGU R` added), transported from L4's `ProbeFamM.no_weak_pullback_of_ground`. It needs
no `EveryObjectReusableStatement`. In L4's `Fam_×(M)`, `groundSigma` after the reindexing
`bt_starIso` is `homOfFamHom σ` (`FamGroundSigmaMatchesStatement`), and the stage `single 0` is
`ctxOfList [0]` (`bt_single`); then the identification (a) and K3 carry L4's theorem to `C`, with
the apexes `famObj (i :: l)`, and `ReusableIsoFamObjStatement` extends it to the reusable ones. -/
theorem noWeakPullbackOfGround_reusable_of (hM : MIffInMStatement)
    (hBij : HomFamHomBijectionStatement) (hFun : HomFamHomFunctorStatement)
    (hR : ReusableIsoFamObjStatement hMGU) (hMatch : FamGroundSigmaMatchesStatement) :
    ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (f : FamHom (i :: l) (j :: l'))
      (k₀ : Fin (j :: l').length), FreeTermLifts.Ground (f.t k₀) →
      ∀ σ : FamHom (i :: (l ++ [(0 : Nat)])) (j :: l'), IsFamGroundSigma f k₀ σ →
      ∀ (R : CObj (admStar hMGU)), IsReusable hMGU R →
      ∀ (c : CCone (famK3F hMGU i l j l' f) (famK3F hMGU i (l ++ [0]) j l' σ) R),
        (∀ d : CCone (famK3F hMGU i l j l' f) (famK3F hMGU i (l ++ [0]) j l' σ)
            (literalObj hMGU 0),
          ∃ m : CHom hMGU (literalObj hMGU 0) R, c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) →
        False := by
  intro i l j l' f k₀ hg σ hσ R hRr c hc
  have hσL : (ProbeFamM.groundSigma (homOfFamHom hM f) k₀ hg).comp (bt_starIso (i :: l)) =
      homOfFamHom hM σ := by
    obtain ⟨h₁, h₂⟩ := (hMatch hM (i :: l) (j :: l') f k₀ hg σ).mp hσ
    refine ProbeFamM.Hom.ext (funext fun k => Fin.ext (h₁ k).symm) (funext fun k => ?_)
    show ProbeFamM.inst X ((ProbeFamM.groundSigma (homOfFamHom hM f) k₀ hg).term k) = σ.t k
    rw [((ProbeFamM.groundSigma (homOfFamHom hM f) k₀ hg).typed k).oneVar.inst_X]
    exact (h₂ k).symm
  have h₀ : bt_l4Cat.NoWeak (fun _ => True) (homOfFamHom hM f)
      (ProbeFamM.groundSigma (homOfFamHom hM f) k₀ hg) (ProbeFamM.single 0) :=
    bt_l4NoWeak fun _ c hc => ProbeFamM.no_weak_pullback_of_ground (homOfFamHom hM f) hg c hc
  have h₁ : bt_l4Cat.NoWeak (fun _ => True) (homOfFamHom hM f) (homOfFamHom hM σ)
      (ProbeFamM.single 0) :=
    h₀.transport (bt_Cat.CospanEquiv.ofIsos (bt_Cat.isIso_id _) (bt_starIso_isIso (i :: l))
      (bt_l4Cat.comp_id _) hσL)
  have h₂ : bt_l4Cat.NoWeak (bt_l4T hM hBij hFun).InB (homOfFamHom hM f) (homOfFamHom hM σ)
      (ctxOfList [0]) :=
    fun R' _ c' hw => h₁.of_iso (bt_single_isIso 0) R' trivial c' hw
  have h₃ : bt_famCat.NoWeak (bt_k3T hMGU).InA f σ [0] :=
    (bt_Transfer.noWeak_iff (T := bt_l4T hM hBij hFun) (x := (i, l)) (y := (j, l'))
      (z := (i, l ++ [0])) (s := (0, [])) f σ).mpr h₂
  have h₄ : (bt_cCat hMGU).NoWeak (bt_k3T hMGU).InB (famK3F hMGU i l j l' f)
      (famK3F hMGU i (l ++ [0]) j l' σ) (literalObj hMGU 0) :=
    (bt_Transfer.noWeak_iff (T := bt_k3T hMGU) (x := (i, l)) (y := (j, l'))
      (z := (i, l ++ [0])) (s := (0, [])) f σ).mp h₃
  exact bt_cNoWeak hMGU (h₄.mono (bt_reach_reusable hMGU hR)) R hRr c hc

/-- **The core of F3.7 in `C`** (`NoWeakPullbackOfGroundStatement`), transported from L4's
`ProbeFamM.no_weak_pullback_of_ground`: `noWeakPullbackOfGround_reusable_of`, with
`EveryObjectReusableStatement` for an arbitrary apex `R`. -/
theorem noWeakPullbackOfGround_of (hM : MIffInMStatement) (hBij : HomFamHomBijectionStatement)
    (hFun : HomFamHomFunctorStatement) (hR : ReusableIsoFamObjStatement hMGU)
    (hEvery : EveryObjectReusableStatement hMGU) (hMatch : FamGroundSigmaMatchesStatement) :
    NoWeakPullbackOfGroundStatement hMGU :=
  fun i l j l' f k₀ hg σ hσ R c hc =>
    noWeakPullbackOfGround_reusable_of hMGU hM hBij hFun hR hMatch i l j l' f k₀ hg σ hσ R
      (hEvery R) c hc

/-! ## 10. F3.6 -/

/-- **F3.6's negative half in `C`** (`NotCarrableIndexDotXStatement`), transported from L4's
`ProbeFamM.not_carrable_indexDotX`: `famK3F (famIndexDotX i e) : Y_e → Y_i` is not carrable. By
`carrableTransfer_of`, `homOfFamHom (famIndexDotX i e)` would be carrable in L4's `Fam_×(M)`, and
so would L4's `indexDotX i e`, its image under the reindexings `bt_single` (`bt_indexDotX_eq`,
`Carrable.comp_iso`, `Carrable.iso_comp`). -/
theorem notCarrableIndexDotX_of (hM : MIffInMStatement) (hBij : HomFamHomBijectionStatement)
    (hFun : HomFamHomFunctorStatement) (hCtx : CtxOfListStatement)
    (hR : ReusableIsoFamObjStatement hMGU) : NotCarrableIndexDotXStatement hMGU := by
  intro i e hc
  have h₁ : bt_l4Cat.Carrable ProbeFamM.ObC (homOfFamHom hM (famIndexDotX i e)) :=
    (bt_l4Carrable_iff _ _).mp
      ((carrableTransfer_of hMGU hBij hFun hCtx hR hM e [] i [] (famIndexDotX i e)).mp hc)
  have h₂ : bt_l4Cat.Carrable ProbeFamM.ObC
      ((bt_single i).comp ((homOfFamHom hM (famIndexDotX i e)).comp (bt_single' e))) :=
    (h₁.comp_iso (bt_single'_isIso e)).iso_comp (bt_single_isIso i)
  rw [← bt_indexDotX_eq hM i e] at h₂
  exact ProbeFamM.not_carrable_indexDotX i e ((bt_l4Carrable_iff _ _).mpr h₂)

/-- **F3.6's positive half, read in `C` without `0`** (`IndexDotXPullbackOrNoConeStatement`), from
L4's `ProbeFamM.carrableZero_iff` and `ProbeFamM.carrableZero_indexDotX`: along every `σ` from a
reusable object, either no reusable stage has a cone over `famK3F (famIndexDotX i e)` and `σ`, or
a pullback exists in `C`. Write `σ = famK3F s ∘ θ`, with `θ : Δ ≅ famObj (d₀ :: ds)`. In L4's
`Fam_×(M)`, the cospan of `indexDotX i e` and `bt_single i ∘ homOfFamHom s` is equivalent to that
of `homOfFamHom (famIndexDotX i e)` and `homOfFamHom s` (`bt_indexDotX_comp`); the identification
(a) and K3 carry each disjunct to `C`, and `θ` moves it back to `σ`. -/
theorem indexDotXPullbackOrNoCone_of (hM : MIffInMStatement)
    (hBij : HomFamHomBijectionStatement) (hFun : HomFamHomFunctorStatement)
    (hCtx : CtxOfListStatement) (hR : ReusableIsoFamObjStatement hMGU) :
    IndexDotXPullbackOrNoConeStatement hMGU := by
  intro i e Δ hΔ σ
  obtain ⟨d₀, ds, θ, θ', hθ₁, hθ₂⟩ := hR Δ hΔ
  obtain ⟨s, hs⟩ := famK3F_surjective hMGU d₀ ds i [] (σ.comp θ')
  have hσ : (famK3F hMGU d₀ ds i [] s).comp θ = σ := by
    rw [hs, ← CHom.comp_assoc, hθ₂, CHom.comp_id]
  have e₁ : bt_l4Cat.CospanEquiv (ProbeFamM.indexDotX i e) ((bt_single i).comp (homOfFamHom hM s))
      ((bt_single i).comp (homOfFamHom hM (famIndexDotX i e)))
      ((bt_single i).comp (homOfFamHom hM s)) :=
    bt_Cat.CospanEquiv.ofIsos (bt_single_isIso e) (bt_Cat.isIso_id _) (bt_indexDotX_comp hM i e)
      (bt_l4Cat.comp_id _)
  have e₂ : bt_l4Cat.CospanEquiv ((bt_single i).comp (homOfFamHom hM (famIndexDotX i e)))
      ((bt_single i).comp (homOfFamHom hM s)) (homOfFamHom hM (famIndexDotX i e))
      (homOfFamHom hM s) :=
    (bt_Cat.CospanEquiv.ofTarget (bt_single_isIso i) rfl rfl).symm
  have e₃ : (bt_cCat hMGU).CospanEquiv (famK3F hMGU e [] i [] (famIndexDotX i e))
      (famK3F hMGU d₀ ds i [] s) (famK3F hMGU e [] i [] (famIndexDotX i e)) σ :=
    bt_Cat.CospanEquiv.ofIsos (bt_Cat.isIso_id _) ⟨θ', hθ₁, hθ₂⟩ ((bt_cCat hMGU).comp_id _) hσ
  rcases (ProbeFamM.carrableZero_iff _).mp (ProbeFamM.carrableZero_indexDotX i e)
      (ctxOfList (d₀ :: ds)) (Nat.zero_lt_succ ds.length)
      ((bt_single i).comp (homOfFamHom hM s)) with hno | hpb
  · left
    have h₁ : bt_l4Cat.NoCone ProbeFamM.ObC (homOfFamHom hM (famIndexDotX i e))
        (homOfFamHom hM s) :=
      (((bt_l4NoCone_iff _ _ _).mp hno).transport e₁).transport e₂
    have h₂ : bt_famCat.NoCone (bt_k3T hMGU).InA (famIndexDotX i e) s :=
      (bt_Transfer.noCone_iff (T := bt_l4T hM hBij hFun) (x := (e, [])) (y := (i, []))
        (z := (d₀, ds)) _ _).mpr (h₁.mono (bt_reach_ctxOfList hM hBij hFun))
    have h₃ : (bt_cCat hMGU).NoCone (bt_k3T hMGU).InB (famK3F hMGU e [] i [] (famIndexDotX i e))
        (famK3F hMGU d₀ ds i [] s) :=
      (bt_Transfer.noCone_iff (T := bt_k3T hMGU) (x := (e, [])) (y := (i, [])) (z := (d₀, ds))
        _ _).mp h₂
    exact (bt_cNoCone_iff hMGU _ _ _).mpr ((h₃.mono (bt_reach_reusable hMGU hR)).transport e₃)
  · right
    have h₁ : bt_l4Cat.HasPullback ProbeFamM.ObC (homOfFamHom hM (famIndexDotX i e))
        (homOfFamHom hM s) :=
      (((bt_l4HasPullback_iff _ _ _).mp hpb).transport e₁).transport e₂
    have h₂ : bt_famCat.HasPullback (bt_k3T hMGU).InA (famIndexDotX i e) s :=
      (bt_Transfer.hasPullback_iff (T := bt_l4T hM hBij hFun) (x := (e, [])) (y := (i, []))
        (z := (d₀, ds)) _ _).mpr
        (h₁.mono (bt_reach_obC hM hBij hFun hCtx) (bt_reach_ctxOfList hM hBij hFun))
    have h₃ : (bt_cCat hMGU).HasPullback (bt_k3T hMGU).InB
        (famK3F hMGU e [] i [] (famIndexDotX i e)) (famK3F hMGU d₀ ds i [] s) :=
      (bt_Transfer.hasPullback_iff (T := bt_k3T hMGU) (x := (e, [])) (y := (i, []))
        (z := (d₀, ds)) _ _).mp h₂
    exact (bt_cHasPullback_iff hMGU _ _ _).mpr
      ((h₃.mono (bt_reach_famObj hMGU) (bt_reach_reusable hMGU hR)).transport e₃)

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
