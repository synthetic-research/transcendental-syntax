import Experiments.CaseTyped.ProductLiteralCopyLaw
import Experiments.CaseTyped.ArrowCategory
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺: pairing by execution, and the laws of the product (TFb's R7)

(Docstring in progress.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The supplied syntax: `f × g`, and the pairing by execution -/

/-- **`F` is `f × g`** (supplied; ledger S1.syntax; DT report l. 273: "f×f is the joint refinement
of the executed f∘π₁ and f∘π₂ (TFb R7), which is supplied"; TFb record 7230026267 §2, l. 59: "The
constructions themselves (projections, pairing, injections, copairing, !) are written down as
syntax, so they are supplied"): a joint refinement, from `p` to `o'`, of an execution of `f ∘ π₁`
and one of `g ∘ π₂` (B21's wired cut), each cutting the projection's output `w`, where the cut
formula `A` sits, against the arrow's input `w'`; `o₁` and `o₂` are `f`'s and `g`'s outputs.
`ProdTwice` with two arrows: `ProdOf A p w w' o o o' f f F` is `ProdTwice A p w w' o o' f F`
(`prodOf_self_iff`). As there, `f` and `g` keep their sites, and the joint refinement keeps their
variables apart by scopes; no relocation enters. -/
def ProdOf (A : Formula) (p : StableSite) (w w' : SequentVertex) (o₁ o₂ o' : StableSite)
    (f g F : RawConstellation signature) : Prop :=
  ∃ G₁ G₂, WiredCutExecution A w w' (projFirstStar p (.address w)) f G₁ ∧
    WiredCutExecution A w w' (projSecondStar p (.address w)) g G₂ ∧
    IsJointRefinement p o₁ o₂ o' G₁ G₂ F

/-- **`f × f` is `ProdTwice`** (support; ledger S1.syntax), by definition. No choice. -/
theorem prodOf_self_iff {A : Formula} {p : StableSite} {w w' : SequentVertex}
    {o o' : StableSite} {f F : RawConstellation signature} :
    ProdOf A p w w' o o o' f f F ↔ ProdTwice A p w w' o o' f F :=
  Iff.rfl

/-- **`E` is an execution of the pairing `⟨f, g⟩`** (support; ledger S0.exec; TFb's R7, TFb
report l. 168; the review of #511, item 6: "construct pairing of independently supplied
case-defined f,g by actual execution"): for some `f × g` from `(5, [])` to `(1, [])`
(`ProdOf`, `f` and `g` at the arrows' placement, their projections from `(5, [])` to `(6, [])`,
each cut against the arrow's input `(0, [])`), `E` executes the wired cut of the copy
`Diag_A = [+(0)(x), −(4)(pair(x, x))]`, from `(0, [])` to `(4, [])`, against `f × g`, at
`(4, [])` and `(5, [])` (B21, `WiredCutExecution`): `⟨f, g⟩ = (f × g) ∘ Diag_A`. Every cut is
written with the atom `a`; R00's wiring reads only the cut formula's leaves, so the atom is
immaterial (`pairingExecution_cutAtom`). The pairing lands at the arrows' placement of
`⊢ A^⊥, B × C`: its input `(0, [])` and its output `(1, [])`. -/
def PairingExecution (a : Nat) (f g E : RawConstellation signature) : Prop :=
  ∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F ∧
    WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E

/-- **The atom of the pairing's cuts is immaterial** (support; ledger S0.exec): R00's wiring and
the cut sites read the cut formula's leaves only, so the two are equal by definition, as for
composites (`compositeExecution_cutAtom`). -/
theorem pairingExecution_cutAtom (a a' : Nat) (f g E : RawConstellation signature) :
    PairingExecution a f g E ↔ PairingExecution a' f g E :=
  Iff.rfl

/-! ## The joint refinement of two operands, each with its own output sort

`CaseTyped.ProductExecutions` reads the joint refinement of two operands at one location, as
`f × f` needs. Here the operands are typed at two locations, with outputs `o₁ : τ₁` and
`o₂ : τ₂`, and the joint output at `o' : τ₁ × τ₂`, as `f × g` needs. The proofs are those of
`starJointRel_jointStar_iff`, `jointRefinement_star`, `jointRefinement_jointRel_iff` and
`jointRefinement_universe`, each operand read at its own location. -/

section JointTwo

variable {π₁ π₂ : Term signature} {i o₁ o₂ o' : StableSite}

/-- **A joint star of typed guards and outputs is typed, two output sorts** (support; ledger
S0.universe): its guard in `T_σ`, its pair of outputs in `T_{τ₁ × τ₂}`. -/
theorem jointStar_typed_of_ctx_two {L : Location S} {σ τ₁ τ₂ : CaseSort S.Base} (hip : L.sites i)
    (hσi : L.sortAt i = some σ) (ho' : L.sites o') (hτo' : L.sortAt o' = some (.prod τ₁ τ₂))
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) {t₁ t₂ : Term signature}
    {Γ₁ Γ₂ Γ' : SortCtx S} (hπ₁ : InT S Γ₁ σ π₁) (ht₁ : InT S Γ₁ τ₁ t₁) (ht₂ : InT S Γ₂ τ₂ t₂)
    (h₁ : ∀ y s, Γ₁ y = some s → InT S Γ' s (jointAt u 0 y))
    (h₂ : ∀ y s, Γ₂ y = some s → InT S Γ' s (jointAt u 1 y)) :
    ∀ j, RayTyped S L Γ' ((jointStar i o' u t₁ t₂).2 j) := by
  intro j
  rcases jointStar_ray_cases u t₁ t₂ j with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he]
  · exact .inl ⟨true, i, _, rfl, hip, .inl ⟨σ, hσi, InTWith.subst hπ₁ fun x s hx => h₁ x s hx.1⟩⟩
  · exact .inl ⟨false, o', _, rfl, ho', .inl ⟨.prod τ₁ τ₂, hτo',
      .pair (InTWith.subst ht₁ fun x s hx => h₁ x s hx.1)
        (InTWith.subst ht₂ fun x s hx => h₂ x s hx.1)⟩⟩

/-- **The joint tuples of a joint star, two output sorts** (support; ledger S0.sequent; TFb's
R7, TFb report l. 168): `(x, pair(e₁, e₂))` exactly when `(x, e₁)` is a tuple of the first arrow
star, at its location, and `(x, e₂)` of the second, at its own, for every principal unifier of
their guards; `starJointRel_jointStar_iff`'s proof, each operand at its location. -/
theorem starJointRel_jointStar_iff_two (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) {σ τ₁ τ₂ : CaseSort S.Base} {L₁ L₁' L₂ : Location S}
    (hσ₁ : L₁.sortAt i = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁) (hσ₁' : L₁'.sortAt i = some σ)
    (hτ₁' : L₁'.sortAt o₂ = some τ₂) (hi₂ : L₂.sites i) (hσ₂ : L₂.sortAt i = some σ)
    (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂))
    (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂)) {s₁ s₂ : RawStar signature}
    {t₁ t₂ : Term signature} (ha₁ : IsArrowStar i o₁ s₁ π₁ t₁) (ha₂ : IsArrowStar i o₂ s₂ π₂ t₂)
    (hT₁ : StarTyped S L₁ s₁) (hT₂ : StarTyped S L₁' s₂) (v : Nat → Term signature) :
    StarJointRel S L₂ i [o'] (jointStar i o' u t₁ t₂) v ↔
      ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧ StarJointRel S L₁ i [o₁] s₁ (pairValues (v 0) e₁) ∧
        StarJointRel S L₁' i [o₂] s₂ (pairValues (v 0) e₂) := by
  obtain ⟨Γ₁, hΓ₁⟩ := hT₁
  obtain ⟨Γ₂, hΓ₂⟩ := hT₂
  have typ₁ : ∀ {s : RawStar signature} {π t : Term signature} {Γ : SortCtx S},
      IsArrowStar i o₁ s π t → (∀ j, RayTyped S L₁ Γ (s.2 j)) → InT S Γ σ π ∧ InT S Γ τ₁ t :=
    fun {s π t Γ} ⟨p, q, hp, hq, _⟩ hΓ =>
      ⟨inT_of_rayTyped hσ₁ (hp ▸ hΓ p), inT_of_rayTyped hτ₁ (hq ▸ hΓ q)⟩
  have typ₂ : ∀ {s : RawStar signature} {π t : Term signature} {Γ : SortCtx S},
      IsArrowStar i o₂ s π t → (∀ j, RayTyped S L₁' Γ (s.2 j)) → InT S Γ σ π ∧ InT S Γ τ₂ t :=
    fun {s π t Γ} ⟨p, q, hp, hq, _⟩ hΓ =>
      ⟨inT_of_rayTyped hσ₁' (hp ▸ hΓ p), inT_of_rayTyped hτ₁' (hq ▸ hΓ q)⟩
  constructor
  · rintro ⟨Γ, hΓ, ξ, hξ, hin, hout⟩
    have e₀ := hin ⟨0, show 0 < 2 by decide⟩ _ (jointStar_ray_zero u t₁ t₂)
    have e₁ := hout 0 (show 0 < 1 by decide) ⟨1, show 1 < 2 by decide⟩ _ (jointStar_ray_one u t₁ t₂)
    rw [subst_pairTerm] at e₁
    have hT0 : InT S Γ σ (Term.subst (jointAt u 0) π₁) := by
      have h := hΓ ⟨0, show 0 < 2 by decide⟩
      rw [jointStar_ray_zero] at h
      exact inT_of_rayTyped hσ₂ h
    have hT1 : InT S Γ (.prod τ₁ τ₂) (pairTerm (Term.subst (jointAt u 0) t₁)
        (Term.subst (jointAt u 1) t₂)) := by
      have h := hΓ ⟨1, show 1 < 2 by decide⟩
      rw [jointStar_ray_one] at h
      exact inT_of_rayTyped hτ₂ h
    obtain ⟨hT1a, hT1b⟩ := InTWith.prod_pairTerm_inv hT1
    refine ⟨Term.subst ξ (Term.subst (jointAt u 0) t₁), Term.subst ξ (Term.subst (jointAt u 1) t₂),
      e₁.symm, (starJointRel_arrowStar_iff ha₁ _).mpr ⟨restrictCtx Γ₁ s₁,
        RayTyped.restrictCtx hΓ₁, O.sortedGrounding (restrictCtx Γ₁ s₁)
          (fun y => Term.subst ξ (jointAt u 0 y)),
        O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ₁ hx) _, ?_,
        ?_⟩, (starJointRel_arrowStar_iff ha₂ _).mpr ⟨restrictCtx Γ₂ s₂,
        RayTyped.restrictCtx hΓ₂, O.sortedGrounding (restrictCtx Γ₂ s₂)
          (fun y => Term.subst ξ (jointAt u 1 y)),
        O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ₂ hx) _, ?_,
        ?_⟩⟩
    · have hπ₁' : InT S (restrictCtx Γ₁ s₁) σ π₁ := by
        obtain ⟨p, -, hp, -, -⟩ := ha₁
        exact inT_of_rayTyped hσ₁ (hp ▸ RayTyped.restrictCtx hΓ₁ p)
      rw [O.subst_sortedGrounding_of_isValue hπ₁' (by
          rw [← SourceDualDescent.subst_subst]
          exact isValue_subst_of_closedSorted hξ hT0), ← SourceDualDescent.subst_subst]
      exact e₀
    · have ht₁' : InT S (restrictCtx Γ₁ s₁) τ₁ t₁ := by
        obtain ⟨-, q, -, hq, -⟩ := ha₁
        exact inT_of_rayTyped hτ₁ (hq ▸ RayTyped.restrictCtx hΓ₁ q)
      rw [O.subst_sortedGrounding_of_isValue ht₁' (by
          rw [← SourceDualDescent.subst_subst]
          exact isValue_subst_of_closedSorted hξ hT1a), ← SourceDualDescent.subst_subst]
      rfl
    · have hπ₂' : InT S (restrictCtx Γ₂ s₂) σ π₂ := by
        obtain ⟨p, -, hp, -, -⟩ := ha₂
        exact inT_of_rayTyped hσ₁' (hp ▸ RayTyped.restrictCtx hΓ₂ p)
      have hval : Term.subst (fun y => Term.subst ξ (jointAt u 1 y)) π₂ = v 0 := by
        rw [← SourceDualDescent.subst_subst, ← jointAt_solves u]
        exact e₀
      rw [O.subst_sortedGrounding_of_isValue hπ₂' (by
          rw [hval, ← e₀]
          exact isValue_subst_of_closedSorted hξ hT0), hval]
      rfl
    · have ht₂' : InT S (restrictCtx Γ₂ s₂) τ₂ t₂ := by
        obtain ⟨-, q, -, hq, -⟩ := ha₂
        exact inT_of_rayTyped hτ₁' (hq ▸ RayTyped.restrictCtx hΓ₂ q)
      rw [O.subst_sortedGrounding_of_isValue ht₂' (by
          rw [← SourceDualDescent.subst_subst]
          exact isValue_subst_of_closedSorted hξ hT1b), ← SourceDualDescent.subst_subst]
      rfl
  · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
    obtain ⟨Γ₁', hΓ₁', α₁, hα₁, hπα₁, htα₁⟩ := (starJointRel_arrowStar_iff ha₁ _).mp h₁
    obtain ⟨Γ₂', hΓ₂', α₂, hα₂, hπα₂, htα₂⟩ := (starJointRel_arrowStar_iff ha₂ _).mp h₂
    have hπα₁ : Term.subst α₁ π₁ = v 0 := hπα₁
    have htα₁ : Term.subst α₁ t₁ = e₁ := htα₁
    have hπα₂ : Term.subst α₂ π₂ = v 0 := hπα₂
    have htα₂ : Term.subst α₂ t₂ = e₂ := htα₂
    obtain ⟨hπ₁', ht₁'⟩ := typ₁ ha₁ hΓ₁'
    obtain ⟨hπ₂', ht₂'⟩ := typ₂ ha₂ hΓ₂'
    obtain ⟨μ, hμ₁, hμ₂⟩ := jointAt_principal u (hπα₁.trans hπα₂.symm)
    obtain ⟨Γ', hΓ'₁, hΓ'₂⟩ := jointAt_ctx O K hinh u hπ₁' hπ₂'
    have hty := jointStar_typed_of_ctx_two hi₂ hσ₂ ho₂ hτ₂ u hπ₁' ht₁' ht₂' hΓ'₁ hΓ'₂
    have hm₁ : ∀ t, Term.subst μ (Term.subst (jointAt u 0) t) = Term.subst α₁ t := fun t => by
      rw [SourceDualDescent.subst_subst]
      exact Term.subst_congr_hasVar _ _ fun z _ => (hμ₁ z).symm
    have hm₂ : ∀ t, Term.subst μ (Term.subst (jointAt u 1) t) = Term.subst α₂ t := fun t => by
      rw [SourceDualDescent.subst_subst]
      exact Term.subst_congr_hasVar _ _ fun z _ => (hμ₂ z).symm
    have hv0 : IsValue S σ (v 0) := by
      rw [← hπα₁]
      exact isValue_subst_of_closedSorted hα₁ hπ₁'
    have he₁ : IsValue S τ₁ e₁ := by
      rw [← htα₁]
      exact isValue_subst_of_closedSorted hα₁ ht₁'
    have he₂ : IsValue S τ₂ e₂ := by
      rw [← htα₂]
      exact isValue_subst_of_closedSorted hα₂ ht₂'
    refine ⟨Γ', hty, O.sortedGrounding Γ' μ,
      O.closedSorted_sortedGrounding (fun _ s _ => hinh s) μ, fun j π hj => ?_,
      fun n hn j t hj => ?_⟩
    · rcases jointStar_ray_cases u t₁ t₂ j with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at hj
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj
        have hT : InT S Γ' σ (Term.subst (jointAt u 0) π₁) := by
          have h := hty ⟨0, show 0 < 2 by decide⟩
          rw [jointStar_ray_zero] at h
          exact inT_of_rayTyped hσ₂ h
        rw [O.subst_sortedGrounding_of_isValue hT (by rw [hm₁, hπα₁]; exact hv0), hm₁, hπα₁]
      · exact absurd (LocalisedStellar.siteRay_inj hj).1 (by decide)
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      rcases jointStar_ray_cases u t₁ t₂ j with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] at hj
      · exact absurd (LocalisedStellar.siteRay_inj hj).1 (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hj
        have hT : InT S Γ' (.prod τ₁ τ₂) (pairTerm (Term.subst (jointAt u 0) t₁)
            (Term.subst (jointAt u 1) t₂)) := by
          have h := hty ⟨1, show 1 < 2 by decide⟩
          rw [jointStar_ray_one] at h
          exact inT_of_rayTyped hτ₂ h
        have hval : Term.subst μ (pairTerm (Term.subst (jointAt u 0) t₁)
            (Term.subst (jointAt u 1) t₂)) = pairTerm e₁ e₂ := by
          rw [subst_pairTerm, hm₁, hm₂, htα₁, htα₂]
        rw [O.subst_sortedGrounding_of_isValue hT (by rw [hval]; exact .pair he₁ he₂), hval, hv1]

end JointTwo

section JointRefinementTwo

variable {p o₁ o₂ o' : StableSite} {σ τ₁ τ₂ : CaseSort S.Base} {L₁ L₁' L₂ : Location S}
  {G₁ G₂ F : RawConstellation signature}

/-- **Every star of a joint refinement of two operands of their own sorts** (support; ledger
S0.sequent, S0.universe): for an arbitrary joint refinement, whatever its principal unifiers and
variants, each star has the shape of an arrow from `p` to `o'`, is typed at `L₂`, and its tuples
are `(x, pair(e₁, e₂))` with `(x, e₁)` a tuple of its first operand's star, at `L₁`, and
`(x, e₂)` of its second's, at `L₁'`. `jointRefinement_star`'s proof. -/
theorem jointRefinement_star_two (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁)
    (hσ₁' : L₁'.sortAt p = some σ) (hτ₁' : L₁'.sortAt o₂ = some τ₂) (hp₂ : L₂.sites p)
    (hσ₂ : L₂.sortAt p = some σ) (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂))
    (hT₁ : Typed S L₁ G₁) (hT₂ : Typed S L₁' G₂)
    {key : F.Occurrence → G₁.Occurrence × G₂.Occurrence}
    (hstar : ∀ c, ∃ π₁ t₁ π₂ t₂, IsArrowStar p o₁ (G₁.starAt (key c).1) π₁ t₁ ∧
      IsArrowStar p o₂ (G₂.starAt (key c).2) π₂ t₂ ∧
      ∃ u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂),
        (F.starAt c).Variant (jointStar p o' u t₁ t₂)) (c : F.Occurrence) :
    StarShape p [o'] (F.starAt c) ∧ StarTyped S L₂ (F.starAt c) ∧
      ∀ v, StarJointRel S L₂ p [o'] (F.starAt c) v ↔
        ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
          StarJointRel S L₁ p [o₁] (G₁.starAt (key c).1) (pairValues (v 0) e₁) ∧
          StarJointRel S L₁' p [o₂] (G₂.starAt (key c).2) (pairValues (v 0) e₂) := by
  obtain ⟨π₁, t₁, π₂, t₂, ha₁, ha₂, u, hvar⟩ := hstar c
  have hT₁c : StarTyped S L₁ (G₁.starAt (key c).1) :=
    hT₁ _ _ (Option.some_get (key c).1.property).symm
  have hT₂c : StarTyped S L₁' (G₂.starAt (key c).2) :=
    hT₂ _ _ (Option.some_get (key c).2.property).symm
  refine ⟨(starShape_jointStar u t₁ t₂).variant hvar.symm, ?_, fun v => ?_⟩
  · obtain ⟨Γ₁, hΓ₁⟩ := hT₁c
    obtain ⟨Γ₂, hΓ₂⟩ := hT₂c
    obtain ⟨q₁, r₁, hq₁, hr₁, -⟩ := ha₁
    obtain ⟨q₂, r₂, hq₂, hr₂, -⟩ := ha₂
    have hπ₁ := inT_of_rayTyped hσ₁ (hq₁ ▸ hΓ₁ q₁)
    have ht₁ := inT_of_rayTyped hτ₁ (hr₁ ▸ hΓ₁ r₁)
    have hπ₂ := inT_of_rayTyped hσ₁' (hq₂ ▸ hΓ₂ q₂)
    have ht₂ := inT_of_rayTyped hτ₁' (hr₂ ▸ hΓ₂ r₂)
    obtain ⟨Γ', hΓ'₁, hΓ'₂⟩ := jointAt_ctx O K hinh u hπ₁ hπ₂
    exact StarTyped.variant
      ⟨Γ', jointStar_typed_of_ctx_two hp₂ hσ₂ ho₂ hτ₂ u hπ₁ ht₁ ht₂ hΓ'₁ hΓ'₂⟩ hvar.symm
  · rw [← starJointRel_jointStar_iff_two O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂ ho₂ hτ₂ u ha₁ ha₂
      hT₁c hT₂c v]
    exact ⟨StarJointRel.variant S hvar, StarJointRel.variant S hvar.symm⟩

/-- **The joint relation of a joint refinement of two operands of their own sorts** (support;
ledger S0.sequent; TFb's R7): `(x, pair(e₁, e₂))` exactly when `(x, e₁)` is in the first
operand's relation and `(x, e₂)` in the second's; every ordered pair of operand stars realising
one input is matched, since their guards then unify. `jointRefinement_jointRel_iff`'s proof. -/
theorem jointRefinement_jointRel_iff_two (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁)
    (hσ₁' : L₁'.sortAt p = some σ) (hτ₁' : L₁'.sortAt o₂ = some τ₂) (hp₂ : L₂.sites p)
    (hσ₂ : L₂.sortAt p = some σ) (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂))
    (hT₁ : Typed S L₁ G₁) (hT₂ : Typed S L₁' G₂) (hF : IsJointRefinement p o₁ o₂ o' G₁ G₂ F)
    (v : Nat → Term signature) :
    JointRel S L₂ p [o'] F v ↔ ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
      JointRel S L₁ p [o₁] G₁ (pairValues (v 0) e₁) ∧
      JointRel S L₁' p [o₂] G₂ (pairValues (v 0) e₂) := by
  obtain ⟨h₁, h₂, key, -, hcov, hstar⟩ := hF
  have per := jointRefinement_star_two O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂ ho₂ hτ₂ hT₁ hT₂ hstar
  constructor
  · rintro ⟨c, s, hs, hsv⟩
    have hc : (F c).isSome = true := by rw [hs]; rfl
    obtain ⟨-, -, hrel⟩ := per ⟨c, hc⟩
    rw [starAt_eq_of_eq_some hs] at hrel
    obtain ⟨e₁, e₂, hv1, he₁, he₂⟩ := (hrel v).mp hsv
    exact ⟨e₁, e₂, hv1, ⟨_, _, (Option.some_get (key ⟨c, hc⟩).1.property).symm, he₁⟩,
      ⟨_, _, (Option.some_get (key ⟨c, hc⟩).2.property).symm, he₂⟩⟩
  · rintro ⟨e₁, e₂, hv1, ⟨k₁, s₁, hs₁, he₁⟩, ⟨k₂, s₂, hs₂, he₂⟩⟩
    have hk₁ : (G₁ k₁).isSome = true := by rw [hs₁]; rfl
    have hk₂ : (G₂ k₂).isSome = true := by rw [hs₂]; rfl
    obtain ⟨π₁, t₁, ha₁⟩ := h₁ ⟨k₁, hk₁⟩
    obtain ⟨π₂, t₂, ha₂⟩ := h₂ ⟨k₂, hk₂⟩
    have ha₁' := ha₁
    have ha₂' := ha₂
    rw [starAt_eq_of_eq_some hs₁] at ha₁'
    rw [starAt_eq_of_eq_some hs₂] at ha₂'
    obtain ⟨-, -, α₁, -, hα₁, -⟩ := (starJointRel_arrowStar_iff ha₁' _).mp he₁
    obtain ⟨-, -, α₂, -, hα₂, -⟩ := (starJointRel_arrowStar_iff ha₂' _).mp he₂
    obtain ⟨c, hc⟩ := hcov ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ π₁ t₁ π₂ t₂ ha₁ ha₂
      ⟨α₁, α₂, hα₁.trans hα₂.symm⟩
    obtain ⟨-, -, hrel⟩ := per c
    refine ⟨c.val, F.starAt c, (Option.some_get c.property).symm,
      (hrel v).mpr ⟨e₁, e₂, hv1, ?_, ?_⟩⟩
    · rw [hc, starAt_eq_of_eq_some hs₁]
      exact he₁
    · rw [hc, starAt_eq_of_eq_some hs₂]
      exact he₂

/-- **A joint refinement of typed, finite operands of their own sorts with well-shaped splits is
typed, finite, has the joint shape and well-shaped splits** (support; ledger S0.universe,
S0.H3c): two of its stars realising one input have operand stars realising it, which each
operand's splits make one, so their keys, and the stars, are one. `jointRefinement_universe`'s
proof. -/
theorem jointRefinement_universe_two (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hσ₁ : L₁.sortAt p = some σ) (hτ₁ : L₁.sortAt o₁ = some τ₁)
    (hct₁ : L₁.IsCaseTyped p) (hσ₁' : L₁'.sortAt p = some σ) (hτ₁' : L₁'.sortAt o₂ = some τ₂)
    (hct₁' : L₁'.IsCaseTyped p) (hp₂ : L₂.sites p) (hσ₂ : L₂.sortAt p = some σ)
    (ho₂ : L₂.sites o') (hτ₂ : L₂.sortAt o' = some (.prod τ₁ τ₂)) (hU₁ : UniverseOne L₁ G₁)
    (hU₂ : UniverseOne L₁' G₂) (hJ₁ : JointShape p [o₁] G₁) (hJ₂ : JointShape p [o₂] G₂)
    (hsp₁ : SplitsWellShaped L₁ G₁) (hsp₂ : SplitsWellShaped L₁' G₂)
    (hF : IsJointRefinement p o₁ o₂ o' G₁ G₂ F) :
    JointShape p [o'] F ∧ UniverseOne L₂ F ∧ SplitsWellShaped L₂ F := by
  obtain ⟨-, -, key, hinj, -, hstar⟩ := hF
  have per := jointRefinement_star_two O K hinh hσ₁ hτ₁ hσ₁' hτ₁' hp₂ hσ₂ ho₂ hτ₂ hU₁.1 hU₂.1
    hstar
  have hsh : ∀ c s, F c = some s → StarShape p [o'] s := fun c s hs => by
    have := (per ⟨c, by rw [hs]; rfl⟩).1
    rwa [starAt_eq_of_eq_some hs] at this
  have hFT : Typed S L₂ F := fun c s hs => by
    have := (per ⟨c, by rw [hs]; rfl⟩).2.1
    rwa [starAt_eq_of_eq_some hs] at this
  obtain ⟨M₁, hM₁⟩ := hU₁.2
  obtain ⟨M₂, hM₂⟩ := hU₂.2
  have hfin : ∃ N, F.SupportBelow N := by
    refine supportBelow_of_keys (M := M₂ * M₁)
      (fun c m => m = M₂ * (key c).1.val + (key c).2.val) (fun c => ?_) (fun c c' m h h' => ?_)
    · have h1 := hM₁ _ (key c).1.property
      have h2 := hM₂ _ (key c).2.property
      have : M₂ * ((key c).1.val + 1) ≤ M₂ * M₁ := Nat.mul_le_mul_left M₂ h1
      rw [Nat.mul_succ] at this
      exact ⟨_, by omega, rfl⟩
    · have h2 := hM₂ _ (key c).2.property
      have h2' := hM₂ _ (key c').2.property
      obtain ⟨e₁, e₂⟩ := pairCode_inj h2 h2' (h.symm.trans h')
      exact hinj c c' (Prod.ext (Subtype.ext e₁) (Subtype.ext e₂))
  refine ⟨JointShape.of_starShape hsh, ⟨hFT, hfin⟩,
    splitsWellShaped_of_inputs O hσ₂ hsh hFT fun c c' s s' w w' hs hs' hw hw' h0 => ?_⟩
  have hc : (F c).isSome = true := by rw [hs]; rfl
  have hc' : (F c').isSome = true := by rw [hs']; rfl
  obtain ⟨-, -, hrel⟩ := per ⟨c, hc⟩
  obtain ⟨-, -, hrel'⟩ := per ⟨c', hc'⟩
  rw [starAt_eq_of_eq_some hs] at hrel
  rw [starAt_eq_of_eq_some hs'] at hrel'
  obtain ⟨x₁, x₂, -, h₁, h₂⟩ := (hrel w).mp hw
  obtain ⟨x₁', x₂', -, h₁', h₂'⟩ := (hrel' w').mp hw'
  have e₁ := eq_of_starJointRel_of_splits hsp₁ hJ₁ hct₁
    (Option.some_get (key ⟨c, hc⟩).1.property).symm
    (Option.some_get (key ⟨c', hc'⟩).1.property).symm h₁ h₁' h0
  have e₂ := eq_of_starJointRel_of_splits hsp₂ hJ₂ hct₁'
    (Option.some_get (key ⟨c, hc⟩).2.property).symm
    (Option.some_get (key ⟨c', hc'⟩).2.property).symm h₂ h₂' h0
  exact congrArg Subtype.val (hinj ⟨c, hc⟩ ⟨c', hc'⟩ (Prod.ext (Subtype.ext e₁) (Subtype.ext e₂)))

end JointRefinementTwo

/-! ## The pairing's cut: `Diag_A` against a joint shape at `A × A → τ`

`CaseTyped.ProductExecutions`' `(f × f) ∘ Diag_A` (its `DiagIn` section) is read at `f × f`'s
output `(3, [])`, of sort `B × B`. The pairing's cut is the same hub chain, with the joint
refinement's output at `(1, [])`, of any sort `τ` (`τ = B × C` for `f × g`), and the composite
typed at the arrows' location of `⊢ A^⊥, τ`; the proofs are the `DiagIn` section's. -/

/-- **The location of `f × g`**, `{(5, []) : A × A, (1, []) : τ}` (support; ledger S0.interface).
-/
abbrev prodOfLoc (A τ : CaseSort S.Base) : Location S :=
  (Location.single (rootSite 5) (.prod A A)).union (Location.single (rootSite 1) τ)

section PairingCut

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A τ : CaseSort S.Base}
  {F : RawConstellation signature}

/-- **The pairing's cut is a hub chain** (support; ledger S0.exec), for any `F` of the shape of
an arrow from `(5, [])` to `(1, [])`, typed: `F`, the wire, `Diag_A`. -/
abbrev pairingCutChain (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hT : Typed S (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c) : HubChain (diagInCut a F) :=
  upChain (upArrow_of_jointShape hJ hT ⟨by decide, by decide, by decide⟩) hne (by decide)
    (by decide) (by decide) (.var 0) plainTerm_pairXX

/-- **A star of `F`, typed for the pairing's cut** (support; ledger S0.universe; the review of
#493, §1: "the proof must type the actual wire payload at A×A"): its input in `T_{A×A}`, its other
rays typed at the arrows' location of `⊢ A^⊥, τ`. -/
theorem jointShape_typed_pairingCut (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) {c : Nat} {Γ : SortCtx S}
    (hΓ : ∀ p x, F.rayRef c p = some x → RayTyped S (prodOfLoc A τ) Γ x) :
    (∀ p π, F.rayRef c p = some (LocalisedStellar.siteRay true (.address (5, [])) π) →
      InT S Γ (.prod A A) π) ∧
    ∀ p x, F.rayRef c p = some x →
      (∀ π, x ≠ LocalisedStellar.siteRay true (.address (5, [])) π) →
        RayTyped S (arrowLocation κ a b) Γ x := by
  refine ⟨fun p π hp => inT_of_rayTyped union_single_sortAt_left (hΓ p _ hp),
    fun p x hx hnot => ?_⟩
  rcases hΓ p x hx with ⟨bb, ℓ, t, rfl, -, hpay⟩ | hpad
  · rcases hJ.sign hx with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · exact absurd rfl (hnot t)
    · rw [List.mem_singleton.mp hℓ] at hpay ⊢
      have h1 : (prodOfLoc A τ).sortAt (rootSite 1) = some τ :=
        union_single_sortAt_right (by decide)
      rcases hpay with ⟨τ', hτ', ht⟩ | ⟨hτ', -⟩
      · rw [h1] at hτ'
        cases hτ'
        exact .inl ⟨false, rootSite 1, t, rfl, arrowLocation_sites.mpr (.inr rfl),
          .inl ⟨_, arrowLocation_sortAt_output.trans hτ, ht⟩⟩
      · rw [h1] at hτ'
        cases hτ'
  · exact .inr hpad

/-- **The pairing's cut is sorted** (support; ledger S0.universe): both boundaries of sort
`A × A`, the wire's payload typed at `A × A` from the copy, not at the atom `a`'s sort. -/
abbrev pairingCutSorted (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) :
    (pairingCutChain (a := a) hJ hT hne).C.Sorted (arrowLocation κ a b)
      (cutSites (.negAtom a) (4, []) (5, [])) :=
  upSorted (upArrow_of_jointShape hJ hT ⟨by decide, by decide, by decide⟩) hne (by decide)
    (by decide) (by decide) (.var 0) plainTerm_pairXX (.prod A A) (hinh _)
    (fun c hc => by
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨Γ, hΓ⟩ := hT c s hs
      exact ⟨Γ, jointShape_typed_pairingCut hτ hJ fun p x hx => by
        obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
        exact hi ▸ hΓ i⟩)
    ⟨diagCtx A, .pair (diagCtx_inT hinh A) (diagCtx_inT hinh A),
      .inl ⟨true, rootSite 0, X, rfl, arrowLocation_sites.mpr (.inl rfl),
        .inl ⟨A, arrowLocation_sortAt_input.trans hA, diagCtx_inT hinh A⟩⟩⟩

/-- **The output star of a class of the pairing's cut has the shape of an arrow from `(0, [])` to
`(1, [])`** (support; ledger S0.sequent): its free rays are `Diag_A`'s `+(0)(x)` and its star of
`F`'s output. -/
theorem pairingCut_starShape (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hτ : κ b = some τ) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hT : Typed S (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c)
    {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (pairingCutChain hJ hT hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) :
    StarShape (rootSite 0) [rootSite 1]
      (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) := by
  obtain ⟨c, hc, hFc⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  refine l.starShape (pairingCutSorted hinh hA hτ hJ hT hne) O K hinh hsat u
    (fun p c' ℓ t h => ?_) (fun p c' ℓ t h => ?_) (.inr ⟨0, _, upChain_freeHub.mpr ⟨rfl, rfl⟩⟩)
    (fun o ho => ?_) (fun p p' c' ℓ t t' h h' => ?_) (fun p p' c' ℓ t t' h h' => ?_)
    (fun p p' c' ℓ t t' h h' => ?_)
  · rw [hc] at h
    obtain ⟨hx, hnot⟩ := upChain_free₀.mp h
    rcases hJ.sign hx with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · exact absurd rfl (hnot t)
    · exact .inr ⟨rfl, hℓ⟩
  · obtain ⟨-, he⟩ := upChain_freeHub.mp h
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inl ⟨rfl, rfl⟩
  · obtain ⟨q, t, hq⟩ := hJ.output c hFc o ho
    refine .inl ⟨q, t, ?_⟩
    rw [hc]
    exact upChain_free₀.mpr ⟨hq, fun π he => absurd (LocalisedStellar.siteRay_inj he).1
      (by decide)⟩
  · rw [hc] at h h'
    exact hJ.uniq (upChain_free₀.mp h).1 (upChain_free₀.mp h').1
  · rw [(upChain_freeHub.mp h).1, (upChain_freeHub.mp h').1]
  · rw [hc] at h
    obtain ⟨-, he'⟩ := upChain_freeHub.mp h'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    obtain ⟨hx, -⟩ := upChain_free₀.mp h
    rcases hJ.sign hx with ⟨-, h5⟩ | ⟨h0, -⟩
    · exact absurd h5 (by decide)
    · cases h0

/-- **The joint tuples of a class of the pairing's cut, from its star of `F`** (support; ledger
S0.sequent; DT report l. 58, in `×` form): `(x, w)` exactly when `x` is a value of `A` and
`(pair(x, x), w)` a tuple of the star, under every principal solution. -/
theorem pairingCut_starJointRel_iff (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {δ : LinkDiagram (diagInCut a F) DualD} (hsat : δ.Saturated)
    (l : (pairingCutChain hJ hT hne).Line δ)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) {c : Nat}
    (hc : δ.map.vertex l.v₀ = 2 * c + 1) {s : RawStar signature} (hs : F c = some s)
    (v : Nat → Term signature) :
    StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1]
        (δ.outputStar u (cutSites (.negAtom a) (4, []) (5, []))) v ↔
      IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s
        (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  have hin0 : (arrowLocation κ a b).sortAt (rootSite 0) = some A :=
    arrowLocation_sortAt_input.trans hA
  have hio : ∀ o ∈ [rootSite 1], (arrowLocation κ a b).sortAt o = some τ := fun o ho => by
    rw [List.mem_singleton.mp ho]
    exact arrowLocation_sortAt_output.trans hτ
  obtain ⟨ΓF, hΓF⟩ := hT c s hs
  have hΓF' : ∀ p x, F.rayRef c p = some x → RayTyped S (prodOfLoc A τ) ΓF x := fun p x hx => by
    obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
    exact hi ▸ hΓF i
  have hctx := jointShape_typed_pairingCut (a := a) hτ hJ hΓF'
  constructor
  · intro h
    have hΓ₀ : (pairingCutChain (a := a) hJ hT hne).C.SortedCtx
        (pairingCutSorted hinh hA hτ hJ hT hne) (δ.map.vertex l.v₀) ΓF := by
      rw [hc]
      exact upSorted_sortedCtx_arrow hctx.1 hctx.2
    have hΓ₂ : (pairingCutChain (a := a) hJ hT hne).C.SortedCtx
        (pairingCutSorted hinh hA hτ hJ hT hne) (pairingCutChain (a := a) hJ hT hne).hub
        (diagCtx A) :=
      upSorted_sortedCtx_hub (.pair (diagCtx_inT hinh A) (diagCtx_inT hinh A))
        (.inl ⟨true, rootSite 0, X, rfl, arrowLocation_sites.mpr (.inl rfl), .inl ⟨A, hin0,
          diagCtx_inT hinh A⟩⟩)
    obtain ⟨α, β, hα, hβ, hport, -, hinH, hout₀, -⟩ :=
      l.solutions_of_starJointRel (pairingCutSorted hinh hA hτ hJ hT hne) O K hinh hsat u
        hin0 hio hΓ₀ hΓ₂ h
    have e₁ : β 0 = v 0 := hinH 0 X (upChain_freeHub.mpr ⟨rfl, rfl⟩)
    refine ⟨e₁ ▸ hβ 0 A rfl, ΓF, hΓF, α, hα, fun i π hi => ?_, fun n hn i t hi => ?_⟩
    · have h' : F.rayRef c i.val = some (LocalisedStellar.siteRay true (rootSite 5) π) := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hi]
      have := hport i.val π 1 (pairTerm X X) (by rw [hc]; exact upChain_rPort_arrow.mpr h')
        (upChain_lPort_hub.mpr ⟨rfl, rfl⟩)
      rw [this, subst_pairTerm, ← e₁]
      rfl
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      have h' : F.rayRef c i.val = some (LocalisedStellar.siteRay false (rootSite 1) t) := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hi]
        rfl
      exact hout₀ 0 (by decide) i.val t (by
        rw [hc]
        exact upChain_free₀.mpr ⟨h', fun π he => absurd (LocalisedStellar.siteRay_inj he).1
          (by decide)⟩)
  · rintro ⟨hv0A, Γ, hΓ, σ, hσ, hin, hout⟩
    obtain ⟨q₀, t₀, hq₀⟩ := hJ.output c (by show (F c).isSome = true; rw [hs]; rfl) (rootSite 1)
      (List.mem_singleton.mpr rfl)
    obtain ⟨i₁, hi₁, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q₀).symm.trans hq₀)
    have hv1 : Term.subst σ t₀ = v 1 := hout 0 (by decide) i₁ t₀ hi₁
    have hv1B : IsValue S τ (v 1) := hv1 ▸ isValue_subst_of_closedSorted hσ
      (inT_of_rayTyped (union_single_sortAt_right (by decide)) (hi₁ ▸ hΓ i₁))
    refine l.starJointRel_of_solutions (pairingCutSorted hinh hA hτ hJ hT hne) O K hinh hsat u
      (τi := A) (τo := τ) hin0 hio hv0A ?_
      (α := σ) (β := fun _ => v 0)
      (fun p t q t' hR hL => ?_) (fun p π h => ?_) (fun p π h => ?_) (fun n hn p t h => ?_)
      (fun n hn p t h => ?_)
    · intro n hn
      have : n = 0 := by simp at hn; exact hn
      subst this
      exact hv1B
    · rw [hc] at hR
      have hR' := upChain_rPort_arrow.mp hR
      obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
      obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hR')
      rw [hin i t hi, subst_pairTerm]
      rfl
    · rw [hc] at h
      obtain ⟨hx, -⟩ := upChain_free₀.mp h
      rcases hJ.sign hx with ⟨-, h5⟩ | ⟨h0, -⟩
      · exact absurd h5 (by decide)
      · cases h0
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      rfl
    · have : n = 0 := by simp at hn; exact hn
      subst this
      rw [hc] at h
      obtain ⟨hx, -⟩ := upChain_free₀.mp h
      obtain ⟨i, hi, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hx)
      exact hout 0 (by decide) i t hi
    · obtain ⟨-, he⟩ := upChain_freeHub.mp h
      exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The pairing's cut has an execution** (support; ledger S0.exec, L.hMGU), under `HMGU`, for a
finite `F`: the classes of the stars of `F` whose guard meets the diagonal, by
`HubChain.exists_execution`. -/
theorem pairingCut_exists_execution (hMGU : HMGU) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hU : UniverseOne (prodOfLoc A τ) F) (hne : ∃ c, Occurs F c) :
    ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, [])
      (diagStar (rootSite 0) (rootSite 4)) F E := by
  obtain ⟨N, hN⟩ := hU.2
  exact (pairingCutChain (a := a) hJ hU.1 hne).exists_execution hMGU _ (upCut_supportBelow hN)

/-- **Every execution of the pairing's cut, star by star: the per-key normal form** (support;
ledger S0.exec, S0.sequent): for every representative and principal solution that `IsExecution`
admits, its stars correspond one to one, by an injective key, to the stars of `F` whose input
meets the diagonal; each has the shape of an arrow from `(0, [])` to `(1, [])`, and its tuples are
`(x, w)` with `(pair(x, x), w)` a tuple of its star of `F`. The key is taken by
`Classical.choose`. -/
theorem pairingCut_execution_keys (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hτ : κ b = some τ)
    (hJ : JointShape (rootSite 5) [rootSite 1] F) (hT : Typed S (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    ∃ key : E.Occurrence → Nat, (∀ o o', key o = key o' → o = o') ∧
      (∀ c s x w, F c = some s → StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s
        (pairValues (pairTerm x x) w) → ∃ o, key o = c) ∧
      ∀ o, ∃ s, F (key o) = some s ∧ StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
        ∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
          IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s
            (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  let H := pairingCutChain (a := a) hJ hT hne
  let P : Nat → RawStar signature → Prop := fun k s => ∃ c s₀, k = 2 * c + 1 ∧ F c = some s₀ ∧
    StarShape (rootSite 0) [rootSite 1] s ∧
    ∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] s v ↔
      IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s₀
        (pairValues (pairTerm (v 0) (v 0)) (v 1))
  obtain ⟨key, hinj, hP, hon⟩ := H.execution_keys hE P
    (fun δ l u hδ => by
      obtain ⟨c, hc, hFc⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.mp hFc
      exact ⟨c, s₀, hc, hs₀, pairingCut_starShape O K hinh hA hτ hJ hT hne hδ.2 l u,
        pairingCut_starJointRel_iff O K hinh hA hτ hJ hT hne hδ.2 l u hc hs₀⟩)
    (fun k s s' hv ⟨c, s₀, hc, hs₀, hsh, hrel⟩ =>
      ⟨c, s₀, hc, hs₀, hsh.variant hv.symm, fun v =>
        ⟨fun h => (hrel v).mp (StarJointRel.variant S hv h),
          fun h => StarJointRel.variant S hv.symm ((hrel v).mpr h)⟩⟩)
  have hodd : ∀ o, ∃ c s₀, key o = 2 * c + 1 ∧ F c = some s₀ ∧
      StarShape (rootSite 0) [rootSite 1] (E.starAt o) ∧
      ∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
        IsValue S A (v 0) ∧ StarJointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] s₀
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) :=
    fun o => (hP o).2.2
  refine ⟨fun o => key o / 2, fun o o' h => hinj o o' ?_, fun c s x w hs hsx => ?_, fun o => ?_⟩
  · obtain ⟨c₁, -, h₁, -⟩ := hodd o
    obtain ⟨c₂, -, h₂, -⟩ := hodd o'
    simp only at h
    omega
  · have hFc : (F c).isSome = true := by rw [hs]; rfl
    obtain ⟨-, -, σ, -, hin, -⟩ := hsx
    obtain ⟨p₀, π₀, hp₀⟩ := hJ.input c hFc
    obtain ⟨i₀, hi₀, -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p₀).symm.trans hp₀)
    have hπ : Term.subst σ π₀ = pairTerm x x := hin i₀ π₀ hi₀
    obtain ⟨o, ho⟩ := hon (2 * c + 1) (upCut_isSome_arrow hFc) (upSlot_arrow (by omega))
      (H.exists_chainSolves_key (upCut_isSome_arrow hFc) (upSlot_arrow (by omega)) (α := σ)
        (β := fun _ => x) fun p t q t' hR hL => by
          have hR' := upChain_rPort_arrow.mp hR
          obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
          obtain rfl := hJ.uniq hR' hp₀
          rw [(LocalisedStellar.siteRay_inj (Option.some.inj (hR'.symm.trans hp₀))).2.2, hπ,
            subst_pairTerm]
          rfl)
    exact ⟨o, by simp only [ho]; omega⟩
  · obtain ⟨c, s₀, hc, hs₀, hsh, hrel⟩ := hodd o
    refine ⟨s₀, ?_, hsh, hrel⟩
    simp only [hc, show (2 * c + 1) / 2 = c by omega]
    exact hs₀

/-- **Every execution of the pairing's cut is a typed, finite arrow from `A` to `τ` with disjoint
guards, whose relation is `F`'s on the diagonal** (support; ledger S0.exec, S0.sequent,
S0.universe, S0.H3c): for `F` of the shape of an arrow from `(5, [])` to `(1, [])`, typed and
finite, with well-shaped splits, every execution has the joint shape with the input `(0, [])` and
the output `(1, [])`, is typed at the arrows' location of `⊢ A^⊥, τ` with finite support, has
well-shaped splits (two of its stars realising one input meet `F` at one star, by `F`'s splits),
and `(x, w)` is in its relation exactly when `x` is a value of `A` and `(pair(x, x), w)` is in
`F`'s. It has a star when some pair `(pair(c₀, c₀), w₀)` is in `F`'s relation
(`pairingCut_occurs`). -/
theorem pairingCut_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hτ : κ b = some τ) (hJ : JointShape (rootSite 5) [rootSite 1] F)
    (hU : UniverseOne (prodOfLoc A τ) F) (hsp : SplitsWellShaped (prodOfLoc A τ) F)
    (hne : ∃ c, Occurs F c) {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4)) F E) :
    JointShape (rootSite 0) [rootSite 1] E ∧ MemberUniverse (arrowLocation κ a b) E ∧
      SplitsWellShaped (arrowLocation κ a b) E ∧
      ∀ v, JointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] E v ↔
        IsValue S A (v 0) ∧ JointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] F
          (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
  obtain ⟨key, hinj, hon, hper⟩ := pairingCut_execution_keys O K hinh hA hτ hJ hU.1 hne hE
  obtain ⟨N, hN⟩ := hU.2
  have hsh : ∀ k s, E k = some s → StarShape (rootSite 0) [rootSite 1] s := fun k s hs => by
    obtain ⟨-, -, hsh, -⟩ := hper ⟨k, by rw [hs]; rfl⟩
    rwa [starAt_eq_of_eq_some hs] at hsh
  have hEU : MemberUniverse (arrowLocation κ a b) E :=
    (pairingCutChain (a := a) hJ hU.1 hne).C.memberUniverse_of_execution
      (pairingCutSorted hinh hA hτ hJ hU.1 hne) O K hinh (upCut_supportBelow hN) HubChain.keyedBy
      hE
  have hct : (prodOfLoc A τ).IsCaseTyped (rootSite 5) :=
    ⟨.prod A A, .inl rfl, union_single_sortAt_left⟩
  have hrel : ∀ v, JointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] E v ↔
      IsValue S A (v 0) ∧ JointRel S (prodOfLoc A τ) (rootSite 5) [rootSite 1] F
        (pairValues (pairTerm (v 0) (v 0)) (v 1)) := by
    intro v
    constructor
    · rintro ⟨k, s, hs, hsv⟩
      obtain ⟨s₀, hs₀, -, hrel⟩ := hper ⟨k, by rw [hs]; rfl⟩
      rw [starAt_eq_of_eq_some hs] at hrel
      obtain ⟨hv0, h⟩ := (hrel v).mp hsv
      exact ⟨hv0, _, s₀, hs₀, h⟩
    · rintro ⟨hv0, c, s₀, hs₀, h⟩
      obtain ⟨o, ho⟩ := hon c s₀ (v 0) (v 1) hs₀ h
      obtain ⟨s₁, hs₁, -, hrel⟩ := hper o
      rw [ho, hs₀] at hs₁
      cases hs₁
      exact ⟨o.val, E.starAt o, (Option.some_get o.property).symm, (hrel v).mpr ⟨hv0, h⟩⟩
  refine ⟨JointShape.of_starShape hsh, hEU, splitsWellShaped_of_inputs O
    (arrowLocation_sortAt_input.trans hA) hsh hEU.1 (fun k k' s s' w w' hs hs' hw hw' h0 => ?_),
    hrel⟩
  obtain ⟨s₀, hs₀, -, hrel⟩ := hper ⟨k, by rw [hs]; rfl⟩
  obtain ⟨s₀', hs₀', -, hrel'⟩ := hper ⟨k', by rw [hs']; rfl⟩
  rw [starAt_eq_of_eq_some hs] at hrel
  rw [starAt_eq_of_eq_some hs'] at hrel'
  obtain ⟨-, h⟩ := (hrel w).mp hw
  obtain ⟨-, h'⟩ := (hrel' w').mp hw'
  have hkk := eq_of_starJointRel_of_splits hsp hJ hct hs₀ hs₀' h h' (by
    show pairTerm (w 0) (w 0) = pairTerm (w' 0) (w' 0)
    rw [h0])
  exact congrArg Subtype.val (hinj ⟨k, _⟩ ⟨k', _⟩ hkk)

end PairingCut

/-! ## `f × g`: it exists, and every one is a joint shape with the independent product relation -/

section ProdOfExecutions

variable {κ₁ κ₂ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **`f × g` exists** (support; ledger S1.syntax, L.hMGU; DT report l. 273, with two arrows):
under `HMGU`, an execution of `f ∘ π₁` and one of `g ∘ π₂`, whose stars are arrow stars, and a
joint refinement of the two (`exists_jointRefinement`), for R_c-shaped `f : A → B` and
`g : A → C` with a star each, at one input atom `a` and one output atom `b`. -/
theorem exists_prodOf (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) :
    ∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F := by
  obtain ⟨G₁, hG₁⟩ := projCut_exists_execution hMGU false hA₁ hf hfne
  obtain ⟨G₂, hG₂⟩ := projCut_exists_execution hMGU true hA₂ hg hgne
  obtain ⟨-, hU₂, -⟩ := projCut_execution O K hinh true hA₂ hC hg hgne hG₂
  obtain ⟨M₂, hM₂⟩ := hU₂.2
  obtain ⟨F, hF⟩ := exists_jointRefinement hMGU (o := rootSite 1) hM₂
    (projCut_isArrowStar O K hinh false hA₁ hB hf hfne hG₁)
    (projCut_isArrowStar O K hinh true hA₂ hC hg hgne hG₂)
  exact ⟨F, G₁, G₂, hG₁, hG₂, hF⟩

/-- **Every `f × g` is a non-empty, typed, finite single-leaf arrow from `A × A` to `B × C` with
disjoint guards, whose relation is `R_f × R_g`** (support; ledger S0.sequent, S0.universe,
S0.H3c; `prodTwice_execution` with two arrows): for every execution of `f ∘ π₁` and of `g ∘ π₂`
and every joint refinement of the two, whatever its principal unifiers and variants, `f × g` has
the shape of an arrow from `(5, [])` to `(1, [])`, is typed at `{(5, []) : A × A, (1, []) : B × C}`
with finite support, has well-shaped splits and a star, and `(x, w)` is in its relation exactly
when `x = pair(c, d)` and `w = pair(e₁, e₂)` with `(c, e₁) ∈ R_f` and `(d, e₂) ∈ R_g`, the two
factors independent: every ordered pair of stars of `f` and of `g` is matched, the diagonal ones
and the others alike. -/
theorem prodOf_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k)
    {F : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F) :
    JointShape (rootSite 5) [rootSite 1] F ∧ UniverseOne (prodOfLoc A (.prod B C)) F ∧
      SplitsWellShaped (prodOfLoc A (.prod B C)) F ∧ (∃ c, Occurs F c) ∧
      ∀ v, JointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] F v ↔
        ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g d e₂ := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hJR⟩ := hF
  obtain ⟨hAS₁, hU₁, hsp₁, -, hrel₁⟩ := projCut_execution O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨hAS₂, hU₂, hsp₂, -, hrel₂⟩ := projCut_execution O K hinh true hA₂ hC hg hgne hG₂
  have hσ₁ : (projLoc A B).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁ : (projLoc A B).sortAt (rootSite 1) = some B := union_single_sortAt_right (by decide)
  have hσ₁' : (projLoc A C).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁' : (projLoc A C).sortAt (rootSite 1) = some C := union_single_sortAt_right (by decide)
  have hσ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 5) = some (.prod A A) :=
    union_single_sortAt_left
  have hτ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 1) = some (.prod B C) :=
    union_single_sortAt_right (by decide)
  obtain ⟨hJS, hU, hsp⟩ := jointRefinement_universe_two O K hinh hσ₁ hτ₁
    ⟨.prod A A, .inl rfl, hσ₁⟩ hσ₁' hτ₁' ⟨.prod A A, .inl rfl, hσ₁'⟩ (Or.inl rfl) hσ₂
    (Or.inr rfl) hτ₂ hU₁ hU₂ hAS₁.jointShape hAS₂.jointShape hsp₁ hsp₂ hJR
  have hrel : ∀ v, JointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] F v ↔
      ∃ c d e₁ e₂, v 0 = pairTerm c d ∧ v 1 = pairTerm e₁ e₂ ∧
        ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f c e₁ ∧
        ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g d e₂ := by
    intro v
    rw [jointRefinement_jointRel_iff_two O K hinh (L₂ := prodOfLoc A (.prod B C)) hσ₁ hτ₁ hσ₁'
      hτ₁' (Or.inl rfl) hσ₂ (Or.inr rfl) hτ₂ hU₁.1 hU₂.1 hJR v]
    constructor
    · rintro ⟨e₁, e₂, hv1, h₁, h₂⟩
      obtain ⟨c, d, -, hx, hc⟩ := (hrel₁ (v 0) e₁).mp ((jointRel_singleton_iff hAS₁ _).mp h₁)
      obtain ⟨c', d', -, hx', hc'⟩ := (hrel₂ (v 0) e₂).mp ((jointRel_singleton_iff hAS₂ _).mp h₂)
      have e := hx.symm.trans hx'
      obtain ⟨rfl, rfl⟩ := pairTerm_inj e
      exact ⟨c, d, e₁, e₂, hx, hv1, hc, hc'⟩
    · rintro ⟨c, d, e₁, e₂, hv0, hv1, hc, hd⟩
      have hcA := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
        (arrowLocation_sortAt_output.trans hB) hc).1
      have hdA := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₂)
        (arrowLocation_sortAt_output.trans hC) hd).1
      refine ⟨e₁, e₂, hv1, (jointRel_singleton_iff hAS₁ _).mpr ((hrel₁ _ _).mpr
        ⟨c, d, hdA, hv0, hc⟩), (jointRel_singleton_iff hAS₂ _).mpr ((hrel₂ _ _).mpr
        ⟨d, c, hcA, hv0, hd⟩)⟩
  refine ⟨hJS, hU, hsp, ?_, hrel⟩
  obtain ⟨k₀, hk₀⟩ := hfne
  obtain ⟨l₀, hl₀⟩ := hgne
  obtain ⟨c₀, e₀, h₀⟩ := exists_arrowRel_of_occurs O hA₁ hf hk₀
  obtain ⟨d₀, e₀', h₀'⟩ := exists_arrowRel_of_occurs O hA₂ hg hl₀
  obtain ⟨c, s, hs, -⟩ := (hrel (pairValues (pairTerm c₀ d₀) (pairTerm e₀ e₀'))).mpr
    ⟨c₀, d₀, e₀, e₀', rfl, rfl, h₀, h₀'⟩
  exact ⟨c, by show (F c).isSome = true; rw [hs]; rfl⟩

end ProdOfExecutions

/-! ## The pairing's executions: existence, shape and relation -/

section PairingExecutions

variable {κ₁ κ₂ κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **The pairing's constructions exist** (support; ledger S1.syntax, S1.wire, L.hMGU), under
`HMGU`: an `f × g` (`exists_prodOf`), and, for every `f × g`, an execution of its cut against
`Diag_A` (`pairingCut_exists_execution`); so a pairing execution (`PairingExecution`). `HMGU`
enters here only. -/
theorem pairing_exists_execution (hMGU : HMGU) (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B)
    (hf : RcShaped κ₁ (arrowPlacement a b) f) (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A)
    (hC : κ₂ b = some C) (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) :
    (∃ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
        f g F) ∧
      (∀ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
          (rootSite 1) f g F →
        ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
          F E) ∧
      ∃ E, PairingExecution a f g E := by
  have hex : ∀ F, ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1)
      (rootSite 1) f g F →
      ∃ E, WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
        F E := fun F hF => by
    obtain ⟨hJ, hU, -, hFne, -⟩ := prodOf_execution O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
    exact pairingCut_exists_execution hMGU hJ hU hFne
  obtain ⟨F, hF⟩ := exists_prodOf hMGU O K hinh hA₁ hB hf hfne hA₂ hC hg hgne
  obtain ⟨E, hE⟩ := hex F hF
  exact ⟨⟨F, hF⟩, hex, E, F, hF, hE⟩

/-- **Every pairing execution is a typed, finite single-leaf arrow from `A` to `B × C` with
disjoint guards, whose relation pairs `R_f` and `R_g` on one input** (support; ledger S0.exec,
S0.sequent, S0.universe, S0.H3c): for every `f × g` and every execution of its cut against
`Diag_A`, whatever the representatives and principal solutions, the arrows' shape from `(0, [])`
to `(1, [])`, typed at the arrows' location of `⊢ A^⊥, B × C` with finite support, well-shaped
splits, and `(x, y)` in its relation exactly when `y = pair(e₁, e₂)` with `(x, e₁) ∈ R_f` and
`(x, e₂) ∈ R_g`. -/
theorem pairing_execution (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) (hA : κ a = some A)
    (hBC : κ b = some (.prod B C)) {E : RawConstellation signature}
    (hE : PairingExecution a f g E) :
    ArrowShape (rootSite 0) (rootSite 1) E ∧ MemberUniverse (arrowLocation κ a b) E ∧
      SplitsWellShaped (arrowLocation κ a b) E ∧
      ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) E x y ↔
        ∃ e₁ e₂, y = pairTerm e₁ e₂ ∧
          ArrowRel S (arrowLocation κ₁ a b) (rootSite 0) (rootSite 1) f x e₁ ∧
          ArrowRel S (arrowLocation κ₂ a b) (rootSite 0) (rootSite 1) g x e₂ := by
  obtain ⟨F, hF, hE⟩ := hE
  obtain ⟨hJ, hU, hsp, hFne, hrelF⟩ := prodOf_execution O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  obtain ⟨hJE, hUE, hspE, hrelE⟩ := pairingCut_execution O K hinh hA hBC hJ hU hsp hFne hE
  have hAS := ArrowShape.of_jointShape hJE
  refine ⟨hAS, hUE, hspE, fun x y => ?_⟩
  show ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) E (pairValues x y 0)
    (pairValues x y 1) ↔ _
  rw [← jointRel_singleton_iff hAS (pairValues x y), hrelE, hrelF]
  constructor
  · rintro ⟨-, c, d, e₁, e₂, hv0, hv1, hc, hd⟩
    have hv0' : pairTerm x x = pairTerm c d := hv0
    obtain ⟨rfl, rfl⟩ := pairTerm_inj hv0'
    exact ⟨e₁, e₂, hv1, hc, hd⟩
  · rintro ⟨e₁, e₂, hy, h₁, h₂⟩
    exact ⟨(isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
      (arrowLocation_sortAt_output.trans hB) h₁).1, x, x, e₁, e₂, rfl, hy, h₁, h₂⟩

end PairingExecutions

/-! ## Item 2: the compatible branch-pair occurrence correspondence -/

variable (S) in
/-- **The joint relation of a pair of arrow stars** (support; ledger S0.sequent): the tuples
`(x, pair(e₁, e₂))` with `(x, e₁)` a tuple of the first star, at `L₁`, and `(x, e₂)` of the
second, at `L₂`, both at the arrows' sites. Two stars are *compatible* when it has a tuple: their
guards meet at a closed value, which both realise. -/
def PairStarRel (L₁ L₂ : Location S) (s₁ s₂ : RawStar signature) (v : Nat → Term signature) :
    Prop :=
  ∃ e₁ e₂, v 1 = pairTerm e₁ e₂ ∧
    StarJointRel S L₁ (rootSite 0) [rootSite 1] s₁ (pairValues (v 0) e₁) ∧
    StarJointRel S L₂ (rootSite 0) [rootSite 1] s₂ (pairValues (v 0) e₂)

section Correspondence

variable {κ₁ κ₂ κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B C : CaseSort S.Base}
  {f g : RawConstellation signature}

/-- **Every pairing execution's occurrences correspond one to one to the compatible pairs of
branches of `f` and `g`, each occurrence's relation the pair's joint relation** (support; ledger
S0.exec; the review of #511, item 6: "establish compatible branch-pair occurrence
correspondence"): for every `f × g` and every execution of its cut against `Diag_A`, whatever
the representatives, principal unifiers and solutions and variants, a bijection of the
occurrences with the pairs `(k, l)` of a star of `f` and a star of `g` whose guards meet at a
closed value (`PairStarRel` has a tuple), such that the relation of each occurrence's star is its
pair's joint relation; and the bijection is characterised by that, so it is unique. It is the
composite of the three keys: the pairing cut's onto the stars of `f × g` whose guard meets the
diagonal (`pairingCut_execution_keys`), the joint refinement's onto the pairs of the
projections' stars whose guards unify (`IsJointRefinement`), and the projections' onto the stars
of `f` and of `g` (`projCut_execution_keys`). Only the diagonal cut restricts the pairs: `f × g`
has all of them (`prodOf_execution`). #511's interfaces are for `f × f`, whose diagonal pairs are
`(k, k)`; here every compatible pair survives, the guards of `f` and of `g` being unrelated. -/
theorem pairing_bijection (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA₁ : κ₁ a = some A) (hB : κ₁ b = some B) (hf : RcShaped κ₁ (arrowPlacement a b) f)
    (hfne : ∃ k, Occurs f k) (hA₂ : κ₂ a = some A) (hC : κ₂ b = some C)
    (hg : RcShaped κ₂ (arrowPlacement a b) g) (hgne : ∃ k, Occurs g k) (hA : κ a = some A)
    (hBC : κ b = some (.prod B C)) {F E : RawConstellation signature}
    (hF : ProdOf (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 1) (rootSite 1)
      f g F)
    (hE : WiredCutExecution (.negAtom a) (4, []) (5, []) (diagStar (rootSite 0) (rootSite 4))
      F E) :
    ∃ e : IndexBijection E.Occurrence {kl : f.Occurrence × g.Occurrence //
        ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
          (g.starAt kl.2) v},
      ∀ o, (∀ v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
          PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
            (f.starAt (e.forward o).1.1) (g.starAt (e.forward o).1.2) v) ∧
        ∀ kl, e.forward o = kl ↔
          ∀ v, (StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1] (E.starAt o) v ↔
            PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1.1)
              (g.starAt kl.1.2) v) := by
  obtain ⟨hJ, hU, hsp, hFne, -⟩ := prodOf_execution O K hinh hA₁ hB hf hfne hA₂ hC hg hgne hF
  obtain ⟨key₃, hinj₃, hon₃, hper₃⟩ := pairingCut_execution_keys O K hinh hA hBC hJ hU.1 hFne hE
  obtain ⟨-, hEU, -, -⟩ := pairingCut_execution O K hinh hA hBC hJ hU hsp hFne hE
  obtain ⟨G₁, G₂, hG₁, hG₂, h₁, h₂, key₂, hinj₂, hcov₂, hstar₂⟩ := hF
  obtain ⟨-, hU₁, -⟩ := projCut_execution O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨-, hU₂, -⟩ := projCut_execution O K hinh true hA₂ hC hg hgne hG₂
  have hσ₁ : (projLoc A B).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁ : (projLoc A B).sortAt (rootSite 1) = some B := union_single_sortAt_right (by decide)
  have hσ₁' : (projLoc A C).sortAt (rootSite 5) = some (.prod A A) := union_single_sortAt_left
  have hτ₁' : (projLoc A C).sortAt (rootSite 1) = some C := union_single_sortAt_right (by decide)
  have hσ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 5) = some (.prod A A) :=
    union_single_sortAt_left
  have hτ₂ : (prodOfLoc A (.prod B C)).sortAt (rootSite 1) = some (.prod B C) :=
    union_single_sortAt_right (by decide)
  have per₂ := jointRefinement_star_two O K hinh (L₂ := prodOfLoc A (.prod B C)) hσ₁ hτ₁ hσ₁'
    hτ₁' (Or.inl rfl) hσ₂ (Or.inr rfl) hτ₂ hU₁.1 hU₂.1 hstar₂
  obtain ⟨key₁, hinj₁, hon₁, hper₁⟩ := projCut_execution_keys O K hinh false hA₁ hB hf hfne hG₁
  obtain ⟨key₁', hinj₁', hon₁', hper₁'⟩ :=
    projCut_execution_keys O K hinh true hA₂ hC hg hgne hG₂
  have hF3 : ∀ o, (F (key₃ o)).isSome = true := fun o => by
    obtain ⟨s, hs, -⟩ := hper₃ o
    rw [hs]
    rfl
  have hf1 : ∀ o₁, (f (key₁ o₁)).isSome = true := fun o₁ => by
    obtain ⟨s, hs, -⟩ := hper₁ o₁
    rw [hs]
    rfl
  have hg1 : ∀ o₂, (g (key₁' o₂)).isSome = true := fun o₂ => by
    obtain ⟨s, hs, -⟩ := hper₁' o₂
    rw [hs]
    rfl
  let c₃ : E.Occurrence → F.Occurrence := fun o => ⟨key₃ o, hF3 o⟩
  let fw : E.Occurrence → f.Occurrence × g.Occurrence := fun o =>
    (⟨key₁ (key₂ (c₃ o)).1, hf1 _⟩, ⟨key₁' (key₂ (c₃ o)).2, hg1 _⟩)
  have hvalf : ∀ {s : RawStar signature} {k : Nat} {x e₁ : Term signature}, f k = some s →
      StarJointRel S (arrowLocation κ₁ a b) (rootSite 0) [rootSite 1] s (pairValues x e₁) →
      IsValue S A x := fun {s k x e₁} hs h =>
    (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hA₁)
      (arrowLocation_sortAt_output.trans hB)
      ((jointRel_singleton_iff (arrowShape_of_rcShaped hA₁ hB hf) (pairValues x e₁)).mp
        ⟨k, s, hs, h⟩)).1
  -- the relation of each occurrence, through the three keys
  have hrelE : ∀ o v, StarJointRel S (arrowLocation κ a b) (rootSite 0) [rootSite 1]
      (E.starAt o) v ↔ PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
        (f.starAt (fw o).1) (g.starAt (fw o).2) v := by
    intro o v
    obtain ⟨s₃, hs₃, -, hrel₃⟩ := hper₃ o
    have hFs : F.starAt (c₃ o) = s₃ := starAt_eq_of_eq_some hs₃
    obtain ⟨-, -, hrel₂⟩ := per₂ (c₃ o)
    obtain ⟨sf, hsf, -, hrel₁⟩ := hper₁ (key₂ (c₃ o)).1
    obtain ⟨sg, hsg, -, hrel₁'⟩ := hper₁' (key₂ (c₃ o)).2
    have hfs : f.starAt (fw o).1 = sf := starAt_eq_of_eq_some hsf
    have hgs : g.starAt (fw o).2 = sg := starAt_eq_of_eq_some hsg
    rw [hrel₃, ← hFs, hrel₂]
    unfold PairStarRel
    rw [hfs, hgs]
    constructor
    · rintro ⟨-, e₁, e₂, hv1, hG₁, hG₂⟩
      obtain ⟨c, d, -, hcd, hc⟩ := (hrel₁ _).mp hG₁
      obtain ⟨c', d', -, hcd', hc'⟩ := (hrel₁' _).mp hG₂
      have hcd₁ : pairTerm (v 0) (v 0) = pairTerm c d := hcd
      have hcd₂ : pairTerm (v 0) (v 0) = pairTerm d' c' := hcd'
      obtain ⟨rfl, -⟩ := pairTerm_inj hcd₁
      obtain ⟨-, rfl⟩ := pairTerm_inj hcd₂
      exact ⟨e₁, e₂, hv1, hc, hc'⟩
    · rintro ⟨e₁, e₂, hv1, hf', hg'⟩
      have hv0 : IsValue S A (v 0) := hvalf hsf hf'
      exact ⟨hv0, e₁, e₂, hv1, (hrel₁ _).mpr ⟨v 0, v 0, hv0, rfl, hf'⟩,
        (hrel₁' _).mpr ⟨v 0, v 0, hv0, rfl, hg'⟩⟩
  -- every occurrence names a compatible pair
  have hcompat : ∀ o, ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b)
      (f.starAt (fw o).1) (g.starAt (fw o).2) v := fun o => by
    obtain ⟨-, -, hsh, -⟩ := hper₃ o
    obtain ⟨Γ, hΓ⟩ := hEU.1 o.val (E.starAt o) (Option.some_get o.property).symm
    obtain ⟨w, hw, -⟩ := hsh.exists_starJointRel S (RayTyped.restrictCtx hΓ)
      (O.closedSorted_sortedGrounding (fun x s hx => sortInhabited_of_restrictCtx hΓ hx) Term.var)
    exact ⟨w, (hrelE o w).mp hw⟩
  have hinj : Function.Injective fun o => (⟨fw o, hcompat o⟩ : {kl : f.Occurrence × g.Occurrence //
      ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
        (g.starAt kl.2) v}) := by
    intro o o' h
    have h' : fw o = fw o' := congrArg Subtype.val h
    have e₁ : (key₂ (c₃ o)).1 = (key₂ (c₃ o')).1 :=
      hinj₁ _ _ (congrArg Subtype.val (congrArg Prod.fst h'))
    have e₂ : (key₂ (c₃ o)).2 = (key₂ (c₃ o')).2 :=
      hinj₁' _ _ (congrArg Subtype.val (congrArg Prod.snd h'))
    have e₃ : c₃ o = c₃ o' := hinj₂ _ _ (Prod.ext e₁ e₂)
    exact hinj₃ o o' (congrArg Subtype.val e₃)
  have hsurj : ∀ kl : {kl : f.Occurrence × g.Occurrence //
      ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
        (g.starAt kl.2) v}, ∃ o, (⟨fw o, hcompat o⟩ : {kl : f.Occurrence × g.Occurrence //
      ∃ v, PairStarRel S (arrowLocation κ₁ a b) (arrowLocation κ₂ a b) (f.starAt kl.1)
        (g.starAt kl.2) v}) = kl := by
    rintro ⟨⟨k, l⟩, v, e₁, e₂, -, hfk, hgl⟩
    obtain ⟨o₁, ho₁⟩ := hon₁ k.val k.property
    obtain ⟨o₂, ho₂⟩ := hon₁' l.val l.property
    obtain ⟨sf, hsf, -, hrel₁⟩ := hper₁ o₁
    obtain ⟨sg, hsg, -, hrel₁'⟩ := hper₁' o₂
    rw [ho₁] at hsf
    rw [ho₂] at hsg
    have hfk' : StarJointRel S (arrowLocation κ₁ a b) (rootSite 0) [rootSite 1] sf
        (pairValues (v 0) e₁) := by
      rw [← starAt_eq_of_eq_some hsf]
      exact hfk
    have hgl' : StarJointRel S (arrowLocation κ₂ a b) (rootSite 0) [rootSite 1] sg
        (pairValues (v 0) e₂) := by
      rw [← starAt_eq_of_eq_some hsg]
      exact hgl
    have hx : IsValue S A (v 0) := hvalf hsf hfk'
    have hG₁ : StarJointRel S (projLoc A B) (rootSite 5) [rootSite 1] (G₁.starAt o₁)
        (pairValues (pairTerm (v 0) (v 0)) e₁) := (hrel₁ _).mpr ⟨v 0, v 0, hx, rfl, hfk'⟩
    have hG₂ : StarJointRel S (projLoc A C) (rootSite 5) [rootSite 1] (G₂.starAt o₂)
        (pairValues (pairTerm (v 0) (v 0)) e₂) := (hrel₁' _).mpr ⟨v 0, v 0, hx, rfl, hgl'⟩
    obtain ⟨π₁, t₁, ha₁⟩ := h₁ o₁
    obtain ⟨π₂, t₂, ha₂⟩ := h₂ o₂
    obtain ⟨-, -, α₁, -, hα₁, -⟩ := (starJointRel_arrowStar_iff ha₁ _).mp hG₁
    obtain ⟨-, -, α₂, -, hα₂, -⟩ := (starJointRel_arrowStar_iff ha₂ _).mp hG₂
    obtain ⟨c, hc⟩ := hcov₂ o₁ o₂ π₁ t₁ π₂ t₂ ha₁ ha₂ ⟨α₁, α₂, hα₁.trans hα₂.symm⟩
    obtain ⟨-, -, hrel₂⟩ := per₂ c
    have hFc : StarJointRel S (prodOfLoc A (.prod B C)) (rootSite 5) [rootSite 1] (F.starAt c)
        (pairValues (pairTerm (v 0) (v 0)) (pairTerm e₁ e₂)) :=
      (hrel₂ _).mpr ⟨e₁, e₂, rfl, by rw [hc]; exact hG₁, by rw [hc]; exact hG₂⟩
    obtain ⟨o, ho⟩ := hon₃ c.val (F.starAt c) (v 0) (pairTerm e₁ e₂)
      (Option.some_get c.property).symm hFc
    have hco : c₃ o = c := Subtype.ext ho
    refine ⟨o, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
    · show key₁ (key₂ (c₃ o)).1 = k.val
      rw [hco, hc]
      exact ho₁
    · show key₁' (key₂ (c₃ o)).2 = l.val
      rw [hco, hc]
      exact ho₂
  refine ⟨IndexBijection.ofBijective (fun o => ⟨fw o, hcompat o⟩) hinj hsurj,
    fun o => ⟨hrelE o, fun kl => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · subst h
    exact hrelE o
  · obtain ⟨v, e₁, e₂, hv1, hfk, hgl⟩ := kl.2
    obtain ⟨e₁', e₂', -, hfk', hgl'⟩ := (hrelE o v).mp ((h v).mpr ⟨e₁, e₂, hv1, hfk, hgl⟩)
    have hk : (fw o).1 = kl.1.1 := Subtype.ext (eq_of_starJointRel_input hA₁ hf
      (Option.some_get (fw o).1.property).symm (Option.some_get kl.1.1.property).symm hfk' hfk
      rfl)
    have hl : (fw o).2 = kl.1.2 := Subtype.ext (eq_of_starJointRel_input hA₂ hg
      (Option.some_get (fw o).2.property).symm (Option.some_get kl.1.2.property).symm hgl' hgl
      rfl)
    exact Subtype.ext (Prod.ext hk hl)

end Correspondence

end TranscendentalSyntax.MLL.CaseTyped
