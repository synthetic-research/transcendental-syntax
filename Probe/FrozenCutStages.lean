import Probe.FrozenCut
import Probe.TreeExecutionFreeze

/-!
# Probe (#58, C3), task C6: contraction in stages

Research probe, never merged. Contracting a constellation `R` for the sites of `L₁`, and then its
contraction for the sites of `L₂`, against contracting `R` once for `L₁ ∪ L₂` (`siteOr L₁ L₂`), for
`L₁` and `L₂` apart. Here `contracted R L` abbreviates `contracted hMGU R (siteColours L)` of C1,
under `hMGU`.

**C6, for solvable forests** (`contracted_stages`): `R` located, a solvable forest for the colours
of `L₁` and of `L₁ ∪ L₂`, and its first contraction `contracted R L₁` a solvable forest for the
colours of `L₂`. Then `contracted (contracted R L₁) L₂` and `contracted R (L₁ ∪ L₂)` are equivalent
presentations. On one-class trees these forests are available (`exists_forests_of_tree`), which
gives `contracted_stages_of_tree`: `R ⊎ u` at most one partner per ray, acyclic, connected, exactly
one class (for `selectStable`), `R` and `u` located, `u` without rays at `L₁`'s sites (nothing is
asked of `u` at `L₂`'s).

**Frozen in between** (`contracted_stages_frozen`): freezing `L₁` after the first stage changes the
result only by the frozen rays of `L₁`, `contracted (freeze L₁ (contracted R L₁)) L₂ ≅
freeze L₁ (contracted R (L₁ ∪ L₂))`; and up to freezing both site sets at the end
(`contracted_stages_frozen_both`), `freeze (L₁ ∪ L₂) (contracted (freeze L₁ (contracted R L₁)) L₂) ≅
freeze (L₁ ∪ L₂) (contracted R (L₁ ∪ L₂))`. Both follow from one theorem about the first contraction
seen through a ray map `g` that keeps the second stage's linked rays (`RayMap`: the identity, or
freezing at sites apart from the second stage's, `rayMap_freeze`).

The proof.
- **No link is lost at the second stage** (`phi_linked`): a solution of all the joined links factors
  through the first stage's principal solutions (`theta_factor`), so two free rays of `R` that link
  at `L₂` have linked instances in `contracted R L₁`. Conversely, a link of the instances is a link
  of the rays (`linked_of_phi`). So the second-stage components are the joined components
  (`phi_reach_of_reach`, `reach_of_phi_reach`, `classPhi_eq_iff`, `classBijection`), and their free
  rays the joined ones (`exists_origin`, `exists_port_of_free`).
- **Composing the two stages' principal substitutions is most general** (`comp_solves`,
  `comp_principal`): they solve the joined links, the first stage's and, on the instances, the second
  stage's; and every solution of the joined links factors through the composite, as on each
  first-stage class it factors through that class's principal solution, and the factors solve the
  second stage, hence factor through its principal solution.
- So corresponding output stars have the same rays under two most general substitutions, each the
  instance of the other, and are variants (`rawStar_variant_of_mutual`, the library's uniqueness
  argument for principal solutions, at one scope; `star_variant`), which a family equivalence
  assembles (`stages_core`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutStages

open SourceStellar
open TreeExecution

/-! ## Mutual instances of two families of terms are variant stars -/

section Variant

variable {σ : Signature}

/-- A substitution of scoped terms, scoped at one place, is the scoped term of the substitution. -/
theorem substAcross_fromTerm {V W : Type} (v : V) (w : W) (τ : Nat → Term σ) (t : Term σ) :
    ScopedTerm.substAcross (fun (_ : V) x => ScopedTerm.fromTerm w (τ x)) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm w (Term.subst τ t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross _
          (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm w (Term.subst τ (args i)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **Two families of terms, each the instance of the other by one substitution, are variant
stars**: one renaming of the variables and a bijection of the rays carry one to the other. The
library's uniqueness argument for most general solutions (`OutputEquivalent.variant`), at one
scope. -/
theorem rawStar_variant_of_mutual {n m : Nat} {a : Fin n → Term σ} {b : Fin m → Term σ}
    (π : IndexBijection (Fin n) (Fin m)) {τ τ' : Nat → Term σ}
    (h : ∀ i, Term.subst τ (a i) = b (π.forward i))
    (h' : ∀ j, Term.subst τ' (b j) = a (π.backward j)) :
    RawStar.Variant (⟨n, a⟩ : RawStar σ) ⟨m, b⟩ := by
  let f : Fin n → ScopedTerm σ (Fin 1) := fun i => ScopedTerm.fromTerm 0 (a i)
  let g : Fin m → ScopedTerm σ (Fin 1) := fun j => ScopedTerm.fromTerm 0 (b j)
  have hOE : OutputEquivalent f g := by
    refine ⟨π, ⟨fun _ x => ScopedTerm.fromTerm 0 (τ x), fun i => ?_⟩,
      ⟨fun _ x => ScopedTerm.fromTerm 0 (τ' x), fun j => ?_⟩⟩
    · show ScopedTerm.substAcross _ (ScopedTerm.fromTerm 0 (a i)) = ScopedTerm.fromTerm 0 _
      rw [substAcross_fromTerm, h i]
    · show ScopedTerm.substAcross _ (ScopedTerm.fromTerm 0 (b j)) = ScopedTerm.fromTerm 0 _
      rw [substAcross_fromTerm, h' j]
  have hv := hOE.variant.outputRawStar_variant (IndexBijection.identity (Fin n))
    (IndexBijection.identity (Fin m)) (ScopeCode.forFin 1) (ScopeCode.forFin 1)
  have hcode : (ScopeCode.forFin 1).encode (0 : Fin 1) = id := funext fun x => by
    show 1 * x + 0 = x
    omega
  have hstar : ∀ {k : Nat} (c : Fin k → Term σ),
      outputRawStar (IndexBijection.identity (Fin k)) (ScopeCode.forFin 1)
        (fun i => ScopedTerm.fromTerm (0 : Fin 1) (c i)) = (⟨k, c⟩ : RawStar σ) := fun c =>
    congrArg (Sigma.mk _) (funext fun i =>
      (ScopedTerm.toSource_fromTerm (ScopeCode.forFin 1) (0 : Fin 1) (c i)).trans
        (by rw [hcode, Term.rename_id]))
  rw [hstar a, hstar b] at hv
  exact hv

end Variant

/-! ## The principal substitution of a star -/

section Theta

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat} (H : SolvableForest R B N)

/-- **The principal substitution of a star** of a solvable forest: its class's principal solution at
its vertex (and the identity where there is no star). -/
noncomputable def theta (i : Nat) : Nat → Term σ :=
  if h : (R i).isSome then vertexSubst hMGU (classOf H ⟨i, h⟩) (vertexOf H ⟨i, h⟩) else Term.var

/-- **The substitution at a vertex is the principal substitution of its star.** -/
theorem vertexSubst_eq_theta {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B}
    {w : Fin d.onRaw.presentation.graph.vertexCount} {o : R.Occurrence}
    (hw : d.onRaw.presentation.map.vertex w = o.val) :
    vertexSubst hMGU d w = theta hMGU H o.val := by
  unfold theta
  rw [dite_eq_left o.property]
  exact eq_vertexOf H (fun d w => vertexSubst hMGU d w) hw

theorem theta_plain (i z : Nat) : PlainTerm (theta hMGU H i z) := by
  unfold theta
  split
  · exact plainTerm_vertexSubst hMGU _ _ _
  · exact PlainTerm.var z

/-- **The principal substitutions solve the links of `B`**: a ray and a partner of it have one
colour-erased term under the substitutions of their stars. -/
theorem theta_solves {a b : Nat × Nat} {x y : Term σ} (ha : R.rayRef a.1 a.2 = some x)
    (hb : R.rayRef b.1 b.2 = some y) (hd : Dual B x y) :
    Term.subst (theta hMGU H a.1) (Term.underlying x) =
      Term.subst (theta hMGU H b.1) (Term.underlying y) := by
  let oa : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩
  let ob : R.Occurrence := ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩
  have hx : R.rayRef ((classOf H oa).onRaw.presentation.map.vertex (vertexOf H oa)) a.2 = some x := by
    rw [vertexOf_spec H oa]
    exact ha
  obtain ⟨w, hw, he⟩ := vertexSubst_solves hMGU H.partner (classOf H oa) hx hb hd
  rw [vertexSubst_eq_theta hMGU H (o := oa) (vertexOf_spec H oa)] at he
  rw [he, vertexSubst_eq_theta hMGU H (o := ob) hw]

/-- **The principal substitutions factor every solution**: for a solution of the links of `B`, the
substitutions of the stars of one class compose with one further substitution to it. -/
theorem theta_factor {κ : Nat → Nat → Term σ} (hκ : R.LinksSolvedBySubstitutions B κ)
    (o : R.Occurrence) : ∃ τ : Nat → Term σ, ∀ o' : R.Occurrence, classOf H o' = classOf H o →
      ∀ z, Term.subst τ (theta hMGU H o'.val z) = κ o'.val z := by
  obtain ⟨τ, hτ⟩ := exists_factor hMGU (classOf H o) hκ
  refine ⟨τ, fun o' hcl z => ?_⟩
  have hv : (classOf H o).HasVertexAt o'.val := by
    rw [← hcl]
    exact classOf_hasVertexAt H o'
  obtain ⟨w, hw⟩ : ∃ w, (classOf H o).onRaw.presentation.map.vertex w = o'.val :=
    hv.of_class (presentedDiagramOver (classOf H o).onRaw) (classOf H o).onRaw_class
  rw [← vertexSubst_eq_theta hMGU H (o := o') hw, hτ w z, hw]

end Theta

/-! ## The rays of the contracted constellation, under the principal substitutions -/

section Rays

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat} (H : SolvableForest R B N)

/-- **The contracted ray of a free port** is its ray of `R` under the principal substitution of its
star. -/
theorem contracted_ray_portRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freeCount d)) {x : Term σ}
    (hx : R.rayRef (portRef d q).1 (portRef d q).2 = some x) :
    (contracted hMGU R B).rayRef d.val.val.natCode q.val =
      some (Term.subst (theta hMGU H (portRef d q).1) x) := by
  have hval : (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q) = x := by
    have := rayRef_portRef d q
    rw [hx] at this
    exact (Option.some.inj this).symm
  have hocc : (R (portRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
  have hθ : vertexSubst hMGU d (freePortAt d q).val.vertex = theta hMGU H (portRef d q).1 :=
    vertexSubst_eq_theta hMGU H (o := ⟨(portRef d q).1, hocc⟩) rfl
  rw [(contracted_rayRef_iff hMGU).mpr ⟨d, q, rfl, rfl, rfl⟩, hval, hθ]

/-- **The ray of a class's star in the contracted constellation**, at its free port: the ray of `R`
there under its star's principal substitution. -/
theorem contractedStar_theta (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freeCount d)) {x : Term σ}
    (hx : R.rayRef (portRef d q).1 (portRef d q).2 = some x) :
    (contractedStar hMGU d).2 q = Term.subst (theta hMGU H (portRef d q).1) x := by
  have hval : (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q) = x := by
    have := rayRef_portRef d q
    rw [hx] at this
    exact (Option.some.inj this).symm
  have hocc : (R (portRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
  have hθ : vertexSubst hMGU d (freePortAt d q).val.vertex = theta hMGU H (portRef d q).1 :=
    vertexSubst_eq_theta hMGU H (o := ⟨(portRef d q).1, hocc⟩) rfl
  rw [contractedStar_ray, hval, hθ]

include H in
/-- **Each ray of the contracted constellation is the principal instance of a ray of `R` with no
partner.** -/
theorem contracted_ray_origin {k p : Nat} {y : Term σ}
    (hy : (contracted hMGU R B).rayRef k p = some y) :
    ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freeCount d))
      (x : Term σ), d.val.val.natCode = k ∧ q.val = p ∧
        R.rayRef (portRef d q).1 (portRef d q).2 = some x ∧
        y = Term.subst (theta hMGU H (portRef d q).1) x ∧
        ∀ (b : Nat × Nat) (z : Term σ), R.rayRef b.1 b.2 = some z → ¬ Dual B x z := by
  obtain ⟨d, q, hk, hp, rfl⟩ := (contracted_rayRef_iff hMGU).mp hy
  have hx := rayRef_portRef d q
  refine ⟨d, q, _, hk, hp, hx, ?_, fun b z hz => noPartner_portRef d q hx hz⟩
  have hocc : (R (portRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
  rw [vertexSubst_eq_theta hMGU H (o := ⟨(portRef d q).1, hocc⟩) rfl]

/-- **A ray of `R` with no partner has its principal instance in the contracted constellation**, at
the code of its star's class and the position of its free port. -/
theorem contracted_ray_of_free {a : Nat × Nat} {x : Term σ} (hx : R.rayRef a.1 a.2 = some x)
    (hfree : ∀ (b : Nat × Nat) (z : Term σ), R.rayRef b.1 b.2 = some z → ¬ Dual B x z) :
    ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freeCount d)),
      portRef d q = a ∧ d = classOf H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩ ∧
        (contracted hMGU R B).rayRef d.val.val.natCode q.val =
          some (Term.subst (theta hMGU H a.1) x) := by
  obtain ⟨q, hq⟩ := exists_portRef H hx hfree
  refine ⟨_, q, hq, rfl, ?_⟩
  have hx' : R.rayRef (portRef _ q).1 (portRef _ q).2 = some x := by
    rw [hq]; exact hx
  rw [contracted_ray_portRef hMGU H _ q hx', hq]

end Rays

/-! ## The colours of two sets of sites apart -/

section Colours

variable {L₁ L₂ L : StableSite → Prop}

/-- The colours of the sites of `L₁` or of `L₂`. -/
abbrev siteOr (L₁ L₂ : StableSite → Prop) : StableSite → Prop := fun ℓ => L₁ ℓ ∨ L₂ ℓ

theorem siteColours_le_left : ∀ b f, siteColours L₁ b f → siteColours (siteOr L₁ L₂) b f :=
  fun _ _ ⟨ℓ, h, e⟩ => ⟨ℓ, .inl h, e⟩

theorem siteColours_le_right : ∀ b f, siteColours L₂ b f → siteColours (siteOr L₁ L₂) b f :=
  fun _ _ ⟨ℓ, h, e⟩ => ⟨ℓ, .inr h, e⟩

/-- **A link for the colours of `L₁` or `L₂` is a link for one of them**: linked located rays share
their site. -/
theorem dual_or_of_siteOr {x z : Term signature} {L' : StableSite → Prop}
    (hx : LocatedRay L x) (hz : LocatedRay L' z) (hd : Dual (siteColours (siteOr L₁ L₂)) x z) :
    Dual (siteColours L₁) x z ∨ Dual (siteColours L₂) x z := by
  have hd' : Dual selectStable x z := Dual.mono (siteColours_le _) hd
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, -⟩ := dual_located hx hz hd'
  rcases (hasSelectedColour_siteRay ht).mp hd.1 with h | h
  · exact .inl ⟨(hasSelectedColour_siteRay ht).mpr h, (hasSelectedColour_siteRay hs).mpr h, hd.2.2⟩
  · exact .inr ⟨(hasSelectedColour_siteRay ht).mpr h, (hasSelectedColour_siteRay hs).mpr h, hd.2.2⟩

/-- **A located ray with a colour of `L₂`, at sites apart from `L₁`, has no partner for `L₁`.** -/
theorem not_dual_of_apart (hap : Apart L₁ L₂) {x z : Term signature} (hx : LocatedRay L x)
    (h : HasSelectedColour (siteColours L₂) x) : ¬ Dual (siteColours L₁) x z := by
  intro hd
  rcases hx with ⟨b, ℓ, t, -, ht, rfl⟩ | hp
  · exact hap ℓ ((hasSelectedColour_siteRay ht).mp hd.1) ((hasSelectedColour_siteRay ht).mp h)
  · exact PlainTerm.not_hasSelectedColour hp h

/-- **A link for `L₂`**, at selected colours of `L₂` on both sides, is a link for `selectStable`. -/
theorem dual_selectStable_of_site {x z : Term signature}
    (hd : Dual (siteColours L₂) x z) : Dual selectStable x z := Dual.mono (siteColours_le _) hd

end Colours

/-! ## The first stage, its rays, and the links of the second stage -/

section FirstStage

/-- **A ray map that the second stage does not see**, for rays located at `L` and the second stage's
colours `B`: it keeps rays with a colour of `B` (and adds none), commutes with plain substitutions
on rays located at `L`, and with renamings. The identity is one, and freezing the sites of `L₁` is
one, when `L₁` is apart from the second stage's sites (`rayMap_freeze`). -/
structure RayMap (L : StableSite → Prop) (g : Term signature → Term signature)
    (B : Bool → Nat → Prop) : Prop where
  keeps : ∀ t, LocatedRay L t → HasSelectedColour B t → g t = t
  noColour : ∀ t, LocatedRay L t → HasSelectedColour B (g t) → HasSelectedColour B t
  subst : ∀ (α : Nat → Term signature), (∀ z, PlainTerm (α z)) → ∀ t, LocatedRay L t →
    g (Term.subst α t) = Term.subst α (g t)
  rename : ∀ (ρ : Nat → Nat) (t : Term signature), Term.rename ρ (g t) = g (Term.rename ρ t)

theorem rayMap_id {L : StableSite → Prop} {B : Bool → Nat → Prop} : RayMap L id B where
  keeps _ _ _ := rfl
  noColour _ _ h := h
  subst _ _ _ _ := rfl
  rename _ _ := rfl

/-- **Freezing the sites of `L₁` is a ray map for the colours of `L₂`**, when `L₁` and `L₂` are
apart. -/
theorem rayMap_freeze {L L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂) :
    RayMap L (freezeRay L₁) (siteColours L₂) where
  keeps t ht h := by
    refine freezeRay_of_not fun h₁ => ?_
    rcases ht with ⟨b, ℓ, t, -, ht, rfl⟩ | hp
    · exact hap ℓ ((hasSelectedColour_siteRay ht).mp h₁) ((hasSelectedColour_siteRay ht).mp h)
    · exact PlainTerm.not_hasSelectedColour hp h
  noColour t _ h := by
    by_cases h₁ : HasSelectedColour (siteColours L₁) t
    · exact absurd h (not_hasSelectedColour_freezeRay h₁)
    · rwa [freezeRay_of_not h₁] at h
  subst α hα t _ := by
    by_cases h : HasSelectedColour (siteColours L₁) t
    · rw [freezeRay_of_sel h, freezeRay_of_sel (h.subst α), underlying_subst_plain hα]
    · rw [freezeRay_of_not h, freezeRay_of_not fun h' => h (HasSelectedColour.of_subst_plain hα h')]
  rename ρ t := (FrozenCutChecks.freezeRay_rename L₁ ρ t)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L₁ L₂ : StableSite → Prop} {R : RawConstellation signature} (hR : Located L R)
  (hap : Apart L₁ L₂) {N₁ N₂ : Nat} (H₁ : SolvableForest R (siteColours L₁) N₁)
  (H₁₂ : SolvableForest R (siteColours (siteOr L₁ L₂)) N₂)
  {g : Term signature → Term signature} (hg : RayMap L g (siteColours L₂))

/-- **A ray of the contracted constellation, seen through `g`.** -/
theorem phi_rayRef_of_psi {c : Nat × Nat} {y : Term signature}
    (h : (contracted hMGU R (siteColours L₁)).rayRef c.1 c.2 = some y) :
    ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some (g y) := by
  rw [rayRef_mapRays, h]
  rfl

theorem psi_of_phi_rayRef {c : Nat × Nat} {v : Term signature}
    (h : ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some v) :
    ∃ y, (contracted hMGU R (siteColours L₁)).rayRef c.1 c.2 = some y ∧ v = g y := by
  rw [rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨y, hy, rfl⟩

include hR H₁₂ hg in
/-- **No link is lost at the second stage**: two rays of `R` with no partner for `L₁`, linked for
`L₂`, have linked principal instances, seen through `g`. A solution of the joined links of `R`
factors through the first stage's principal solutions, so the instances unify, and they keep their
colours. -/
theorem phi_linked {a b : Nat × Nat} {x z : Term signature} (hx : R.rayRef a.1 a.2 = some x)
    (hz : R.rayRef b.1 b.2 = some z) (hd : Dual (siteColours L₂) x z) :
    Dual (siteColours L₂) (g (Term.subst (theta hMGU H₁ a.1) x))
      (g (Term.subst (theta hMGU H₁ b.1) z)) := by
  obtain ⟨κ, hκ⟩ := H₁₂.solvable
  have hκ₁ : R.LinksSolvedBySubstitutions (siteColours L₁) κ :=
    fun s s' hd => hκ s s' (Dual.mono siteColours_le_left hd)
  let oa : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩
  let ob : R.Occurrence := ⟨b.1, RawConstellation.isSome_of_rayRef hz⟩
  obtain ⟨τa, hτa⟩ := theta_factor hMGU H₁ hκ₁ oa
  obtain ⟨τb, hτb⟩ := theta_factor hMGU H₁ hκ₁ ob
  have hxL := hR _ _ _ hx
  have hzL := hR _ _ _ hz
  -- the two instances, with their variables read by `τa`, `τb`, agree on their underlying terms
  have hcomp : ∀ (o : R.Occurrence) {τ : Nat → Term signature}
      (h : ∀ o' : R.Occurrence, classOf H₁ o' = classOf H₁ o → ∀ w,
        Term.subst τ (theta hMGU H₁ o'.val w) = κ o'.val w) (t : Term signature),
      Term.subst τ (Term.underlying (Term.subst (theta hMGU H₁ o.val) t)) =
        Term.subst (κ o.val) (Term.underlying t) := fun o τ h t => by
    rw [underlying_subst_plain (theta_plain hMGU H₁ o.val), SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact h o rfl w
  have he : Term.subst τa (Term.underlying (Term.subst (theta hMGU H₁ a.1) x)) =
      Term.subst τb (Term.underlying (Term.subst (theta hMGU H₁ b.1) z)) := by
    rw [show theta hMGU H₁ a.1 = theta hMGU H₁ oa.val from rfl,
      show theta hMGU H₁ b.1 = theta hMGU H₁ ob.val from rfl, hcomp oa hτa x, hcomp ob hτb z]
    exact LinksSolved.refs hκ hx hz (Dual.mono siteColours_le_right hd)
  have hsel := dual_subst_of_unify hxL hzL (dual_selectStable_of_site hd)
    (theta_plain hMGU H₁ a.1) (theta_plain hMGU H₁ b.1) he
  have hya := hd.1.subst (theta hMGU H₁ a.1)
  have hyb := hd.2.1.subst (theta hMGU H₁ b.1)
  rw [hg.keeps _ (LocatedRay.subst_plain hxL (theta_plain hMGU H₁ a.1)) hya,
    hg.keeps _ (LocatedRay.subst_plain hzL (theta_plain hMGU H₁ b.1)) hyb]
  exact ⟨hya, hyb, hsel.2.2⟩

include hR hg in
/-- **A link between the instances, seen through `g`, is a link between the rays.** -/
theorem linked_of_phi {a b : Nat × Nat} {x z : Term signature} (hx : R.rayRef a.1 a.2 = some x)
    (hz : R.rayRef b.1 b.2 = some z)
    (hd : Dual (siteColours L₂) (g (Term.subst (theta hMGU H₁ a.1) x))
      (g (Term.subst (theta hMGU H₁ b.1) z))) : Dual (siteColours L₂) x z := by
  have hxL := hR _ _ _ hx
  have hzL := hR _ _ _ hz
  have hxL' := LocatedRay.subst_plain hxL (theta_plain hMGU H₁ a.1)
  have hzL' := LocatedRay.subst_plain hzL (theta_plain hMGU H₁ b.1)
  have hx' := hg.noColour _ hxL' hd.1
  have hz' := hg.noColour _ hzL' hd.2.1
  rw [hg.keeps _ hxL' hx', hg.keeps _ hzL' hz'] at hd
  exact dual_of_subst_plain (theta_plain hMGU H₁ a.1) (theta_plain hMGU H₁ b.1) hd

include hR hg in
/-- **A ray without a partner for `L₂` in `R` has, in `Φ`, a principal instance without a partner for
`L₂`.** -/
theorem phi_noPartner_of_noPartner {a : Nat × Nat} {x : Term signature}
    (hx : R.rayRef a.1 a.2 = some x)
    (hno : ∀ (b : Nat × Nat) (z : Term signature), R.rayRef b.1 b.2 = some z →
      ¬ Dual (siteColours L₂) x z) {c : Nat × Nat} {v : Term signature}
    (hv : ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some v) :
    ¬ Dual (siteColours L₂) (g (Term.subst (theta hMGU H₁ a.1) x)) v := by
  intro hd
  obtain ⟨y, hy, rfl⟩ := psi_of_phi_rayRef hMGU hv
  obtain ⟨d, q, z, -, -, hz, rfl, -⟩ := contracted_ray_origin hMGU H₁ hy
  exact hno _ z hz (linked_of_phi hMGU hR H₁ hg hx hz hd)

include hR hap H₁₂ hg in
/-- **A ray whose principal instance, seen through `g`, has no partner for `L₂` in `Φ` has no partner
for `L₂` in `R`.** -/
theorem noPartner_of_phi {a : Nat × Nat} {x : Term signature} (hx : R.rayRef a.1 a.2 = some x)
    (hno : ∀ (c : Nat × Nat) (v : Term signature),
      ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some v →
      ¬ Dual (siteColours L₂) (g (Term.subst (theta hMGU H₁ a.1) x)) v) (b : Nat × Nat)
    {z : Term signature} (hz : R.rayRef b.1 b.2 = some z) : ¬ Dual (siteColours L₂) x z := by
  intro hd
  obtain ⟨d, q, -, -, hψ⟩ := contracted_ray_of_free hMGU H₁ hz fun b' z' hz' hd' =>
    not_dual_of_apart hap (hR _ _ _ hz) hd.2.1 hd'
  exact hno _ _ (phi_rayRef_of_psi hMGU (c := (d.val.val.natCode, q.val)) hψ)
    (phi_linked hMGU hR H₁ H₁₂ hg hx hz hd)

/-- **A link reaches for every larger selection.** -/
theorem linkReach_mono {σ : Signature} {Φ : RawConstellation σ} {B B' : Bool → Nat → Prop}
    (hB : ∀ p f, B p f → B' p f) {i j : Nat} (h : Φ.LinkReach B i j) : Φ.LinkReach B' i j := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      exact ih.tail ⟨r, s, Dual.mono hB hd⟩

/-- **The star of the contracted constellation at the class of a star** of `R`. -/
noncomputable def codeOf (H : SolvableForest R (siteColours L₁) N₁) (o : R.Occurrence) : Nat :=
  (classOf H o).val.val.natCode

include hR hap H₁₂ hg in
/-- **Joined reachability in `R` is second-stage reachability in `Φ`, class by class**: the
components of `Φ` for `L₂` are the images of the components of `R` for `L₁ ∪ L₂`. -/
theorem phi_reach_of_reach {i j : Nat} (h : R.LinkReach (siteColours (siteOr L₁ L₂)) i j)
    (hi : (R i).isSome) (hj : (R j).isSome) :
    ((contracted hMGU R (siteColours L₁)).mapRays g).LinkReach (siteColours L₂)
      (codeOf H₁ ⟨i, hi⟩) (codeOf H₁ ⟨j, hj⟩) := by
  induction h with
  | refl => exact .refl
  | @tail m j _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      have hm : (R m).isSome := r.isSome
      have hrL := hR _ _ _ r.rayRef_eq
      have hsL := hR _ _ _ s.rayRef_eq
      refine (ih hm).trans ?_
      rcases dual_or_of_siteOr hrL hsL hd with hd₁ | hd₂
      · have : classOf H₁ ⟨m, hm⟩ = classOf H₁ ⟨j, hj⟩ :=
          (classOf_eq_iff H₁ _ _).mpr (RawConstellation.LinkReach.single ⟨r, s, hd₁⟩)
        rw [show codeOf H₁ ⟨m, hm⟩ = codeOf H₁ ⟨j, hj⟩ from
          congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) _ =>
            d.val.val.natCode) this]
        exact .refl
      · obtain ⟨da, qa, hqa, hda, hya⟩ := contracted_ray_of_free hMGU H₁ (a := (m, r.index.val))
          r.rayRef_eq fun b z hz hd' => not_dual_of_apart hap hrL hd₂.1 hd'
        obtain ⟨db, qb, hqb, hdb, hyb⟩ := contracted_ray_of_free hMGU H₁ (a := (j, s.index.val))
          s.rayRef_eq fun b z hz hd' => not_dual_of_apart hap hsL hd₂.2.1 hd'
        have hlinked : ((contracted hMGU R (siteColours L₁)).mapRays g).Linked (siteColours L₂)
            da.val.val.natCode db.val.val.natCode :=
          linked_of_refs (a := (da.val.val.natCode, qa.val)) (b := (db.val.val.natCode, qb.val))
            (phi_rayRef_of_psi hMGU (c := (da.val.val.natCode, qa.val)) hya)
            (phi_rayRef_of_psi hMGU (c := (db.val.val.natCode, qb.val)) hyb)
            (phi_linked hMGU hR H₁ H₁₂ hg (a := (m, r.index.val)) (b := (j, s.index.val))
              r.rayRef_eq s.rayRef_eq hd₂)
        rw [hda, hdb] at hlinked
        exact RawConstellation.LinkReach.single hlinked

include hR hg in
/-- **Second-stage reachability in `Φ` is joined reachability in `R`**, between the stars of the
classes the stars of `Φ` come from. -/
theorem reach_of_phi_reach {k k' : Nat}
    (h : ((contracted hMGU R (siteColours L₁)).mapRays g).LinkReach (siteColours L₂) k k')
    {o : R.Occurrence} (ho : codeOf H₁ o = k) {o' : R.Occurrence} (ho' : codeOf H₁ o' = k') :
    R.LinkReach (siteColours (siteOr L₁ L₂)) o.val o'.val := by
  induction h generalizing o' with
  | refl =>
      have : classOf H₁ o = classOf H₁ o' :=
        RayInjectiveCorrectSaturatedDiagram.natCode_injective (ho.trans ho'.symm)
      exact linkReach_mono siteColours_le_left ((classOf_eq_iff H₁ o o').mp this)
  | @tail m n _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      obtain ⟨y, hy, hyv⟩ := psi_of_phi_rayRef hMGU (c := (m, r.index.val)) r.rayRef_eq
      obtain ⟨y', hy', hyv'⟩ := psi_of_phi_rayRef hMGU (c := (n, s.index.val)) s.rayRef_eq
      obtain ⟨da, qa, x, hka, -, hx, hya, -⟩ := contracted_ray_origin hMGU H₁ hy
      obtain ⟨db, qb, z, hkb, -, hz, hyb, -⟩ := contracted_ray_origin hMGU H₁ hy'
      -- the stars of `R` the linked rays come from
      have hocca : (R (portRef da qa).1).isSome := da.onRaw.presentation.map.vertexDefined _
      have hoccb : (R (portRef db qb).1).isSome := db.onRaw.presentation.map.vertexDefined _
      have hca : classOf H₁ ⟨_, hocca⟩ = da := (eq_classOf H₁ (d := da) ⟨presentedDiagramOver da.onRaw,
        da.onRaw_class, (freePortAt da qa).val.vertex, rfl⟩).symm
      have hcb : classOf H₁ ⟨_, hoccb⟩ = db := (eq_classOf H₁ (d := db) ⟨presentedDiagramOver db.onRaw,
        db.onRaw_class, (freePortAt db qb).val.vertex, rfl⟩).symm
      have ha : codeOf H₁ ⟨_, hocca⟩ = m := by
        unfold codeOf; rw [hca]; exact hka
      have hb : codeOf H₁ ⟨_, hoccb⟩ = n := by
        unfold codeOf; rw [hcb]; exact hkb
      have hdR : Dual (siteColours L₂) x z := by
        rw [hyv, hyv', hya, hyb] at hd
        exact linked_of_phi hMGU hR H₁ hg hx hz hd
      have h₁ := ih ha
      have h₂ : R.LinkReach (siteColours (siteOr L₁ L₂)) (portRef da qa).1 (portRef db qb).1 :=
        RawConstellation.LinkReach.single (linked_of_refs hx hz (Dual.mono siteColours_le_right hdR))
      have h₃ : R.LinkReach (siteColours (siteOr L₁ L₂)) (portRef db qb).1 o'.val := by
        have : classOf H₁ ⟨_, hoccb⟩ = classOf H₁ o' :=
          RayInjectiveCorrectSaturatedDiagram.natCode_injective (hb.trans ho'.symm)
        exact linkReach_mono siteColours_le_left ((classOf_eq_iff H₁ _ _).mp this)
      exact (h₁.trans h₂).trans h₃

end FirstStage

/-! ## The classes of the second stage are the joined classes of `R` -/

section SecondStage

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L₁ L₂ : StableSite → Prop} {R : RawConstellation signature} (hR : Located L R)
  (hap : Apart L₁ L₂) {N₁ N₂ N₃ : Nat} (H₁ : SolvableForest R (siteColours L₁) N₁)
  (H₁₂ : SolvableForest R (siteColours (siteOr L₁ L₂)) N₂)
  {g : Term signature → Term signature} (hg : RayMap L g (siteColours L₂))
  (H₂ : SolvableForest ((contracted hMGU R (siteColours L₁)).mapRays g) (siteColours L₂) N₃)

/-- **The star of `Φ` of a star of `R`**: the star of its first-stage class. -/
theorem isSome_codeOf (o : R.Occurrence) :
    (((contracted hMGU R (siteColours L₁)).mapRays g) (codeOf H₁ o)).isSome := by
  rw [isSome_mapRays, show contracted hMGU R (siteColours L₁) (codeOf H₁ o) =
    some (contractedStar hMGU (classOf H₁ o)) from contracted_code hMGU _]
  rfl

/-- The occurrence of `Φ` of a star of `R`. -/
noncomputable abbrev phiOcc (o : R.Occurrence) :
    ((contracted hMGU R (siteColours L₁)).mapRays g).Occurrence :=
  ⟨codeOf H₁ o, isSome_codeOf hMGU H₁ o⟩

include H₁ in
/-- **Every star of `Φ` is the star of a first-stage class of `R`.** -/
theorem exists_codeOf
    (k : ((contracted hMGU R (siteColours L₁)).mapRays g).Occurrence) :
    ∃ o : R.Occurrence, codeOf H₁ o = k.val := by
  have hk := k.property
  rw [isSome_mapRays] at hk
  obtain ⟨d, hd⟩ := isSome_ofFamily_iff.mp hk
  obtain ⟨o, rfl⟩ := exists_eq_classOf H₁ d
  exact ⟨o, hd⟩

include hR hap H₁₂ hg in
/-- **The second-stage classes are the joined classes**: the stars of one component of `Φ` for `L₂`
come from one component of `R` for `L₁ ∪ L₂`, and back. -/
theorem classPhi_eq_iff (o o' : R.Occurrence) :
    classOf H₂ (phiOcc hMGU H₁ o) = classOf H₂ (phiOcc hMGU H₁ o') ↔
      classOf H₁₂ o = classOf H₁₂ o' := by
  rw [classOf_eq_iff H₂, classOf_eq_iff H₁₂]
  exact ⟨fun h => reach_of_phi_reach hMGU hR H₁ hg h rfl rfl,
    fun h => phi_reach_of_reach hMGU hR hap H₁ H₁₂ hg h o.property o'.property⟩

/-- **The composite principal substitution** of a star of `R`: the first stage's principal
substitution, followed by the second stage's principal substitution of its class's star. -/
noncomputable def comp (i : Nat) : Nat → Term signature :=
  if h : (R i).isSome then
    fun w => Term.subst (theta hMGU H₂ (codeOf H₁ ⟨i, h⟩)) (theta hMGU H₁ i w)
  else Term.var

theorem comp_apply (o : R.Occurrence) (w : Nat) :
    comp hMGU H₁ H₂ o.val w = Term.subst (theta hMGU H₂ (codeOf H₁ o)) (theta hMGU H₁ o.val w) := by
  unfold comp
  rw [dite_eq_left o.property]

/-- Substituting the composite substitution is substituting the two stages in turn. -/
theorem subst_comp (o : R.Occurrence) (t : Term signature) :
    Term.subst (comp hMGU H₁ H₂ o.val) t =
      Term.subst (theta hMGU H₂ (codeOf H₁ o)) (Term.subst (theta hMGU H₁ o.val) t) := by
  rw [SourceDualDescent.subst_subst]
  congr 1
  funext w
  exact comp_apply hMGU H₁ H₂ o w

include hR hap H₁₂ hg in
/-- **The composite substitution solves the joined links of `R`**: a link for `L₁` is solved by the
first stage, one for `L₂` by the second, on the instances (which no link is lost). -/
theorem comp_solves :
    R.LinksSolvedBySubstitutions (siteColours (siteOr L₁ L₂)) (comp hMGU H₁ H₂) := by
  refine LinksSolved.of_refs fun a b x z hx hz hd => ?_
  have hxL := hR _ _ _ hx
  have hzL := hR _ _ _ hz
  let oa : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩
  let ob : R.Occurrence := ⟨b.1, RawConstellation.isSome_of_rayRef hz⟩
  rw [show a.1 = oa.val from rfl, show b.1 = ob.val from rfl, subst_comp, subst_comp]
  rcases dual_or_of_siteOr hxL hzL hd with hd₁ | hd₂
  · -- one class of the first stage
    have hcl : classOf H₁ oa = classOf H₁ ob :=
      (classOf_eq_iff H₁ oa ob).mpr (RawConstellation.LinkReach.single (linked_of_refs hx hz hd₁))
    have hcode : codeOf H₁ oa = codeOf H₁ ob :=
      congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) _ => d.val.val.natCode) hcl
    rw [hcode]
    congr 1
    exact theta_solves hMGU H₁ hx hz hd₁
  · -- a link of the second stage, on the instances
    obtain ⟨da, qa, -, hda, hya⟩ := contracted_ray_of_free hMGU H₁ hx fun b' z' hz' hd' =>
      not_dual_of_apart hap hxL hd₂.1 hd'
    obtain ⟨db, qb, -, hdb, hyb⟩ := contracted_ray_of_free hMGU H₁ hz fun b' z' hz' hd' =>
      not_dual_of_apart hap hzL hd₂.2.1 hd'
    have hl := phi_linked hMGU hR H₁ H₁₂ hg hx hz hd₂
    have hcoa : da.val.val.natCode = codeOf H₁ oa := by rw [hda]; rfl
    have hcob : db.val.val.natCode = codeOf H₁ ob := by rw [hdb]; rfl
    have hs := theta_solves hMGU H₂ (a := (da.val.val.natCode, qa.val))
      (b := (db.val.val.natCode, qb.val)) (phi_rayRef_of_psi hMGU (c := (_, _)) hya)
      (phi_rayRef_of_psi hMGU (c := (_, _)) hyb) hl
    rw [hg.keeps _ (LocatedRay.subst_plain hxL (theta_plain hMGU H₁ a.1)) (hd₂.1.subst _),
      hg.keeps _ (LocatedRay.subst_plain hzL (theta_plain hMGU H₁ b.1)) (hd₂.2.1.subst _),
      underlying_subst_plain (theta_plain hMGU H₁ a.1),
      underlying_subst_plain (theta_plain hMGU H₁ b.1)] at hs
    rw [← hcoa, ← hcob]
    exact hs

include hR hap H₁₂ hg in
/-- **The composite substitution is most general**: any solution of the joined links of `R` is, on
the stars of one joined class, a substitution of the composite substitution. On each first-stage
class it factors through the principal solution of that class; those factors, at the stars of `Φ`,
solve the links of `Φ` for `L₂`, so they factor through the second stage's principal solution. -/
theorem comp_principal {κ : Nat → Nat → Term signature}
    (hκ : R.LinksSolvedBySubstitutions (siteColours (siteOr L₁ L₂)) κ) (o₀ : R.Occurrence) :
    ∃ τ : Nat → Term signature, ∀ o : R.Occurrence, classOf H₁₂ o = classOf H₁₂ o₀ →
      ∀ w, Term.subst τ (comp hMGU H₁ H₂ o.val w) = κ o.val w := by
  have hκ₁ : R.LinksSolvedBySubstitutions (siteColours L₁) κ :=
    fun s s' hd => hκ s s' (Dual.mono siteColours_le_left hd)
  have hA : ∀ o : R.Occurrence, ∃ τ : Nat → Term signature, ∀ o' : R.Occurrence,
      classOf H₁ o' = classOf H₁ o → ∀ w, Term.subst τ (theta hMGU H₁ o'.val w) = κ o'.val w :=
    fun o => theta_factor hMGU H₁ hκ₁ o
  classical
  let κΦ : Nat → Nat → Term signature := fun k =>
    if h : ∃ o : R.Occurrence, codeOf H₁ o = k then Classical.choose (hA (Classical.choose h))
    else Term.var
  have hκΦ : ∀ (o : R.Occurrence) (w : Nat),
      Term.subst (κΦ (codeOf H₁ o)) (theta hMGU H₁ o.val w) = κ o.val w := by
    intro o w
    have h : ∃ o' : R.Occurrence, codeOf H₁ o' = codeOf H₁ o := ⟨o, rfl⟩
    have hk : κΦ (codeOf H₁ o) = Classical.choose (hA (Classical.choose h)) := by
      simp only [κΦ]
      rw [dite_eq_left h]
    have hc : classOf H₁ o = classOf H₁ (Classical.choose h) :=
      RayInjectiveCorrectSaturatedDiagram.natCode_injective (Classical.choose_spec h).symm
    rw [hk]
    exact Classical.choose_spec (hA (Classical.choose h)) o hc w
  have hκΦs : ∀ (o : R.Occurrence) (t : Term signature),
      Term.subst (κΦ (codeOf H₁ o)) (Term.subst (theta hMGU H₁ o.val) t) =
        Term.subst (κ o.val) t := fun o t => by
    rw [SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact hκΦ o w
  -- those factors solve the links of `Φ` for `L₂`
  have hsolves : ((contracted hMGU R (siteColours L₁)).mapRays g).LinksSolvedBySubstitutions
      (siteColours L₂) κΦ := by
    refine LinksSolved.of_refs fun c c' v v' hv hv' hd => ?_
    obtain ⟨y, hy, rfl⟩ := psi_of_phi_rayRef hMGU hv
    obtain ⟨y', hy', rfl⟩ := psi_of_phi_rayRef hMGU hv'
    obtain ⟨d, q, x, hk, -, hx, rfl, -⟩ := contracted_ray_origin hMGU H₁ hy
    obtain ⟨d', q', z, hk', -, hz, rfl, -⟩ := contracted_ray_origin hMGU H₁ hy'
    have hdR : Dual (siteColours L₂) x z := linked_of_phi hMGU hR H₁ hg hx hz hd
    have hocca : (R (portRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
    have hoccb : (R (portRef d' q').1).isSome := d'.onRaw.presentation.map.vertexDefined _
    let oa : R.Occurrence := ⟨_, hocca⟩
    let ob : R.Occurrence := ⟨_, hoccb⟩
    have hcoa : codeOf H₁ oa = c.1 := by
      have : classOf H₁ oa = d := (eq_classOf H₁ (d := d) ⟨presentedDiagramOver d.onRaw,
        d.onRaw_class, (freePortAt d q).val.vertex, rfl⟩).symm
      unfold codeOf
      rw [this]
      exact hk
    have hcob : codeOf H₁ ob = c'.1 := by
      have : classOf H₁ ob = d' := (eq_classOf H₁ (d := d') ⟨presentedDiagramOver d'.onRaw,
        d'.onRaw_class, (freePortAt d' q').val.vertex, rfl⟩).symm
      unfold codeOf
      rw [this]
      exact hk'
    have hgx : g (Term.subst (theta hMGU H₁ (portRef d q).1) x) =
        Term.subst (theta hMGU H₁ (portRef d q).1) x :=
      hg.keeps _ (LocatedRay.subst_plain (hR _ _ _ hx) (theta_plain hMGU H₁ _))
        (hg.noColour _ (LocatedRay.subst_plain (hR _ _ _ hx) (theta_plain hMGU H₁ _)) hd.1)
    have hgz : g (Term.subst (theta hMGU H₁ (portRef d' q').1) z) =
        Term.subst (theta hMGU H₁ (portRef d' q').1) z :=
      hg.keeps _ (LocatedRay.subst_plain (hR _ _ _ hz) (theta_plain hMGU H₁ _))
        (hg.noColour _ (LocatedRay.subst_plain (hR _ _ _ hz) (theta_plain hMGU H₁ _)) hd.2.1)
    have hkey := LinksSolved.refs hκ hx hz (Dual.mono siteColours_le_right hdR)
    rw [hgx, hgz, underlying_subst_plain (theta_plain hMGU H₁ _),
      underlying_subst_plain (theta_plain hMGU H₁ _), ← hcoa, ← hcob,
      show (portRef d q).1 = oa.val from rfl, show (portRef d' q').1 = ob.val from rfl,
      hκΦs oa, hκΦs ob]
    exact hkey
  obtain ⟨τ, hτ⟩ := theta_factor hMGU H₂ hsolves (phiOcc hMGU H₁ o₀)
  refine ⟨τ, fun o hcl w => ?_⟩
  have hc : classOf H₂ (phiOcc hMGU H₁ o) = classOf H₂ (phiOcc hMGU H₁ o₀) :=
    (classPhi_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ o o₀).mpr hcl
  rw [comp_apply, SourceDualDescent.subst_subst,
    show (fun u => Term.subst τ (theta hMGU H₂ (codeOf H₁ o) u)) = κΦ (codeOf H₁ o) from
      funext fun u => hτ (phiOcc hMGU H₁ o) hc u]
  exact hκΦ o w

include hMGU H₁ in
/-- **Every second-stage class is the class of a star of `R`.** -/
theorem exists_star_of_class
    (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂)) :
    ∃ o : R.Occurrence, classOf H₂ (phiOcc hMGU H₁ o) = d₂ := by
  obtain ⟨p, rfl⟩ := exists_eq_classOf H₂ d₂
  obtain ⟨o, ho⟩ := exists_codeOf hMGU H₁ p
  refine ⟨o, ?_⟩
  have : (phiOcc hMGU H₁ o : ((contracted hMGU R (siteColours L₁)).mapRays g).Occurrence) = p :=
    Subtype.ext ho
  rw [this]

/-- **The joined class of a second-stage class.** -/
noncomputable def joinedClass
    (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂)) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours (siteOr L₁ L₂)) :=
  classOf H₁₂ (Classical.choose (exists_star_of_class hMGU H₁ H₂ d₂))

include hR hap hg in
theorem joinedClass_classOf (o : R.Occurrence) :
    joinedClass hMGU H₁ H₁₂ H₂ (classOf H₂ (phiOcc hMGU H₁ o)) = classOf H₁₂ o := by
  unfold joinedClass
  exact (classPhi_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ _ _).mp
    (Classical.choose_spec (exists_star_of_class hMGU H₁ H₂ (classOf H₂ (phiOcc hMGU H₁ o))))

include hR hap hg in
theorem joinedClass_injective :
    Function.Injective (joinedClass hMGU H₁ H₁₂ H₂) := by
  intro d₂ d₂' h
  obtain ⟨o, rfl⟩ := exists_star_of_class hMGU H₁ H₂ d₂
  obtain ⟨o', rfl⟩ := exists_star_of_class hMGU H₁ H₂ d₂'
  rw [joinedClass_classOf hMGU hR hap H₁ H₁₂ hg H₂, joinedClass_classOf hMGU hR hap H₁ H₁₂ hg H₂] at h
  exact (classPhi_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ _ _).mpr h

include hR hap hg in
theorem joinedClass_surjective
    (d₁₂ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours (siteOr L₁ L₂))) :
    ∃ d₂, joinedClass hMGU H₁ H₁₂ H₂ d₂ = d₁₂ := by
  obtain ⟨o, rfl⟩ := exists_eq_classOf H₁₂ d₁₂
  exact ⟨_, joinedClass_classOf hMGU hR hap H₁ H₁₂ hg H₂ o⟩

/-- **The second-stage classes are the joined classes**, as a bijection. -/
noncomputable def classBijection :
    IndexBijection
      (RayInjectiveCorrectSaturatedDiagram
        (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂))
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours (siteOr L₁ L₂))) :=
  IndexBijection.ofBijective (joinedClass hMGU H₁ H₁₂ H₂)
    (joinedClass_injective hMGU hR hap H₁ H₁₂ hg H₂) (joinedClass_surjective hMGU hR hap H₁ H₁₂ hg H₂)

include hR hap H₁₂ hg in
/-- **A free ray of a second-stage class is the instance of one free ray of a joined class of `R`**:
its star is the star of a first-stage class, its ray is the instance, seen through `g`, of a ray of
`R` with no partner for `L₁ ∪ L₂`. -/
theorem exists_origin
    (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂))
    (q' : Fin (freeCount d₂)) :
    ∃ (a : Nat × Nat) (x : Term signature) (o : R.Occurrence)
      (da : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁))
      (qa : Fin (freeCount da)),
      o.val = a.1 ∧ R.rayRef a.1 a.2 = some x ∧ portRef da qa = a ∧
        portRef d₂ q' = (da.val.val.natCode, qa.val) ∧
        classOf H₂ (phiOcc hMGU H₁ o) = d₂ ∧ codeOf H₁ o = (portRef d₂ q').1 ∧
        ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef (portRef d₂ q').1
          (portRef d₂ q').2 = some (g (Term.subst (theta hMGU H₁ a.1) x)) ∧
        ∀ (b : Nat × Nat) (z : Term signature), R.rayRef b.1 b.2 = some z →
          ¬ Dual (siteColours (siteOr L₁ L₂)) x z := by
  have hΦ := rayRef_portRef d₂ q'
  obtain ⟨y, hy, hv⟩ := psi_of_phi_rayRef hMGU hΦ
  obtain ⟨da, qa, x, hk, hp, hx, rfl, hfree⟩ := contracted_ray_origin hMGU H₁ hy
  have hocc : (R (portRef da qa).1).isSome := da.onRaw.presentation.map.vertexDefined _
  let o : R.Occurrence := ⟨(portRef da qa).1, hocc⟩
  have hcl : classOf H₁ o = da := (eq_classOf H₁ (d := da) ⟨presentedDiagramOver da.onRaw,
    da.onRaw_class, (freePortAt da qa).val.vertex, rfl⟩).symm
  have hco : codeOf H₁ o = (portRef d₂ q').1 := by
    unfold codeOf
    rw [hcl]
    exact hk
  have hΦ' : ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef (portRef d₂ q').1
      (portRef d₂ q').2 = some (g (Term.subst (theta hMGU H₁ (portRef da qa).1) x)) := by
    rw [hΦ, hv]
  refine ⟨portRef da qa, x, o, da, qa, rfl, hx, rfl, Prod.ext hk.symm hp.symm, ?_, hco, hΦ', ?_⟩
  · have h₂ : d₂ = classOf H₂ ⟨(portRef d₂ q').1, RawConstellation.isSome_of_rayRef hΦ⟩ :=
      eq_classOf H₂ (d := d₂) ⟨presentedDiagramOver d₂.onRaw, d₂.onRaw_class,
        (freePortAt d₂ q').val.vertex, rfl⟩
    rw [h₂]
    congr 1
    exact Subtype.ext hco
  · intro b z hz hd
    rcases dual_or_of_siteOr (hR _ _ _ hx) (hR _ _ _ hz) hd with hd₁ | hd₂
    · exact hfree b z hz hd₁
    · exact noPartner_of_phi hMGU hR hap H₁ H₁₂ hg hx
        (fun c v hc => noPartner_portRef d₂ q' hΦ' hc) b hz hd₂

include hR hg in
/-- **The other way**: a ray of `R` with no partner for `L₁ ∪ L₂` is a free ray of the second-stage
class of its star. -/
theorem exists_port_of_free {a : Nat × Nat} {x : Term signature} (hx : R.rayRef a.1 a.2 = some x)
    (hfree : ∀ (b : Nat × Nat) (z : Term signature), R.rayRef b.1 b.2 = some z →
      ¬ Dual (siteColours (siteOr L₁ L₂)) x z) :
    ∃ (da : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁))
      (qa : Fin (freeCount da)), portRef da qa = a ∧
      ∃ q' : Fin (freeCount (classOf H₂ (phiOcc hMGU H₁
          ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩))),
        portRef (classOf H₂ (phiOcc hMGU H₁ ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩)) q' =
          (da.val.val.natCode, qa.val) := by
  obtain ⟨da, qa, hqa, hda, hya⟩ := contracted_ray_of_free hMGU H₁ hx fun b z hz hd =>
    hfree b z hz (Dual.mono siteColours_le_left hd)
  refine ⟨da, qa, hqa, ?_⟩
  have hcode : da.val.val.natCode = codeOf H₁ ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩ := by
    rw [hda]; rfl
  have hno : ∀ (c : Nat × Nat) (v : Term signature),
      ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some v →
      ¬ Dual (siteColours L₂) (g (Term.subst (theta hMGU H₁ a.1) x)) v := fun c v hc =>
    phi_noPartner_of_noPartner hMGU hR H₁ hg hx (fun b z hz hd =>
      hfree b z hz (Dual.mono siteColours_le_right hd)) hc
  have hv := phi_rayRef_of_psi (g := g) hMGU (c := (da.val.val.natCode, qa.val)) hya
  have hd : (classOf H₂ (phiOcc hMGU H₁ ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩)).HasVertexAt
      da.val.val.natCode := by
    rw [hcode]
    exact classOf_hasVertexAt H₂ (phiOcc hMGU H₁ ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩)
  obtain ⟨q', hq'⟩ := exists_portRef_of_hasVertexAt H₂ (a := (da.val.val.natCode, qa.val)) hv hd hno
  exact ⟨q', hq'⟩

/-- **The data of one free ray of a second-stage class**: its star `o` of `R`, the reference `a` of
its ray `x` of `R`, and its place in the first stage. -/
structure Origin (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂))
    (q' : Fin (freeCount d₂)) where
  /-- The reference of `R`. -/
  a : Nat × Nat
  /-- Its ray. -/
  x : Term signature
  /-- Its star. -/
  o : R.Occurrence
  /-- Its first-stage class. -/
  da : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁)
  /-- Its place in it. -/
  qa : Fin (freeCount da)
  ho : o.val = a.1
  hx : R.rayRef a.1 a.2 = some x
  hport : portRef da qa = a
  hphi : portRef d₂ q' = (da.val.val.natCode, qa.val)
  hclass : classOf H₂ (phiOcc hMGU H₁ o) = d₂
  hcode : codeOf H₁ o = (portRef d₂ q').1
  hval : ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef (portRef d₂ q').1
    (portRef d₂ q').2 = some (g (Term.subst (theta hMGU H₁ a.1) x))
  hfree : ∀ (b : Nat × Nat) (z : Term signature), R.rayRef b.1 b.2 = some z →
    ¬ Dual (siteColours (siteOr L₁ L₂)) x z

include hR hap H₁₂ hg in
theorem nonempty_origin (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂))
    (q' : Fin (freeCount d₂)) : Nonempty (Origin hMGU H₁ H₂ d₂ q') := by
  obtain ⟨a, x, o, da, qa, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    exists_origin hMGU hR hap H₁ H₁₂ hg H₂ d₂ q'
  exact ⟨⟨a, x, o, da, qa, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩

/-- The origin of a free ray of a second-stage class, chosen. -/
noncomputable def originOf (hR : Located L R) (hap : Apart L₁ L₂)
    (H₁ : SolvableForest R (siteColours L₁) N₁)
    (H₁₂ : SolvableForest R (siteColours (siteOr L₁ L₂)) N₂) (hg : RayMap L g (siteColours L₂))
    (H₂ : SolvableForest ((contracted hMGU R (siteColours L₁)).mapRays g) (siteColours L₂) N₃)
    (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂))
    (q' : Fin (freeCount d₂)) : Origin hMGU H₁ H₂ d₂ q' :=
  Classical.choice (nonempty_origin hMGU hR hap H₁ H₁₂ hg H₂ d₂ q')

/-- The joined class of a star of `R`, seen from the second stage. -/
theorem theta_solvesRefs {σ : Signature}
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {R : RawConstellation σ}
    {B : Bool → Nat → Prop} {N : Nat} (H : SolvableForest R B N) :
    R.LinksSolvedBySubstitutions B (theta hMGU H) :=
  LinksSolved.of_refs fun a b _ _ hx hz hd => theta_solves hMGU H (a := a) (b := b) hx hz hd

include hR hap H₁₂ hg in
/-- **The two stars of corresponding classes are variants**: the star of a second-stage class and the
star of its joined class in the joined contraction, with the rays seen through `g`. Their rays are
the same unconsumed rays of `R`, under the composite and under the joined principal substitutions,
each of them most general; so each is a substitution of the other, and they are variants
(`rawStar_variant_of_mutual`). -/
theorem star_variant (o₀ : R.Occurrence) :
    (contractedStar hMGU (classOf H₂ (phiOcc hMGU H₁ o₀))).Variant
      (RawStar.mapRays g (contractedStar hMGU (classOf H₁₂ o₀))) := by
  let d₂ := classOf H₂ (phiOcc hMGU H₁ o₀)
  let d₁₂ := classOf H₁₂ o₀
  let D : ∀ q' : Fin (freeCount d₂), Origin hMGU H₁ H₂ d₂ q' := fun q' =>
    originOf hMGU hR hap H₁ H₁₂ hg H₂ d₂ q'
  have hcl : ∀ q', classOf H₁₂ (D q').o = d₁₂ := fun q' =>
    (classPhi_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ _ _).mp (D q').hclass
  have hF : ∀ q' : Fin (freeCount d₂), ∃ q : Fin (freeCount d₁₂), portRef d₁₂ q = (D q').a := by
    intro q'
    have hv : d₁₂.HasVertexAt (D q').a.1 := by
      rw [← (D q').ho, ← hcl q']
      exact classOf_hasVertexAt H₁₂ (D q').o
    exact exists_portRef_of_hasVertexAt H₁₂ (D q').hx hv (D q').hfree
  let F : Fin (freeCount d₂) → Fin (freeCount d₁₂) := fun q' => Classical.choose (hF q')
  have hFs : ∀ q', portRef d₁₂ (F q') = (D q').a := fun q' => Classical.choose_spec (hF q')
  have hFinj : Function.Injective F := by
    intro q₁ q₂ h
    have ha : (D q₁).a = (D q₂).a := by rw [← hFs q₁, ← hFs q₂, h]
    have e := portRef_inj H₁ ((D q₁).hport.trans (ha.trans (D q₂).hport.symm))
    have e' : portRef d₂ q₁ = portRef d₂ q₂ := by
      rw [(D q₁).hphi, (D q₂).hphi]
      exact Prod.ext (congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) _ =>
        d.val.val.natCode) e.1) e.2
    exact Fin.ext (portRef_inj H₂ e').2
  have hFsurj : ∀ q : Fin (freeCount d₁₂), ∃ q', F q' = q := by
    intro q
    have hx := rayRef_portRef d₁₂ q
    have hfree : ∀ (b : Nat × Nat) (z : Term signature), R.rayRef b.1 b.2 = some z →
        ¬ Dual (siteColours (siteOr L₁ L₂))
          ((presentedDiagramOver d₁₂.onRaw).freeRayValue (freePortAt d₁₂ q)) z :=
      fun b z hz => noPartner_portRef d₁₂ q hx hz
    have hocc : (R (portRef d₁₂ q).1).isSome := d₁₂.onRaw.presentation.map.vertexDefined _
    let oa : R.Occurrence := ⟨(portRef d₁₂ q).1, hocc⟩
    have hcloa : classOf H₁₂ oa = d₁₂ := (eq_classOf H₁₂ (d := d₁₂) ⟨presentedDiagramOver d₁₂.onRaw,
      d₁₂.onRaw_class, (freePortAt d₁₂ q).val.vertex, rfl⟩).symm
    have hd₂ : classOf H₂ (phiOcc hMGU H₁ oa) = d₂ :=
      (classPhi_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ _ _).mpr hcloa
    obtain ⟨da, qa, hqa, hex⟩ := exists_port_of_free hMGU hR H₁ hg H₂ hx hfree
    obtain ⟨q'', hq''⟩ : ∃ q' : Fin (freeCount d₂), portRef d₂ q' = (da.val.val.natCode, qa.val) :=
      hd₂ ▸ hex
    refine ⟨q'', ?_⟩
    have hphi := (D q'').hphi
    rw [hq''] at hphi
    simp only [Prod.mk.injEq] at hphi
    have hda : da = (D q'').da := RayInjectiveCorrectSaturatedDiagram.natCode_injective hphi.1
    subst hda
    have hqa' : qa = (D q'').qa := Fin.ext hphi.2
    subst hqa'
    have ha : (D q'').a = portRef d₁₂ q := (D q'').hport.symm.trans hqa
    exact Fin.ext (portRef_inj H₁₂ ((hFs q'').trans ha)).2
  let π : IndexBijection (Fin (freeCount d₂)) (Fin (freeCount d₁₂)) :=
    IndexBijection.ofBijective F hFinj hFsurj
  let A : Fin (freeCount d₂) → Term signature := fun q' =>
    Term.subst (comp hMGU H₁ H₂ (D q').o.val) (D q').x
  let B : Fin (freeCount d₁₂) → Term signature := fun q => (contractedStar hMGU d₁₂).2 q
  -- the rays of the second-stage star are the composite instances, seen through `g`
  have hA : ∀ q', (contractedStar hMGU d₂).2 q' = g (A q') := by
    intro q'
    rw [contractedStar_theta hMGU H₂ d₂ q' (D q').hval]
    have hloc := LocatedRay.subst_plain (hR _ _ _ (D q').hx) (theta_plain hMGU H₁ (D q').a.1)
    rw [← hg.subst _ (theta_plain hMGU H₂ _) _ hloc, ← (D q').hcode, ← (D q').ho, ← subst_comp]
  -- the rays of the joined star at corresponding places
  have hB : ∀ q', B (F q') = Term.subst (theta hMGU H₁₂ (D q').o.val) (D q').x := by
    intro q'
    have hx : R.rayRef (portRef d₁₂ (F q')).1 (portRef d₁₂ (F q')).2 = some (D q').x := by
      rw [hFs q']
      exact (D q').hx
    show (contractedStar hMGU d₁₂).2 (F q') = _
    rw [contractedStar_theta hMGU H₁₂ d₁₂ (F q') hx, hFs q', ← (D q').ho]
  obtain ⟨τ₁, hτ₁⟩ := theta_factor hMGU H₁₂ (comp_solves hMGU hR hap H₁ H₁₂ hg H₂) o₀
  obtain ⟨τ₂, hτ₂⟩ := comp_principal hMGU hR hap H₁ H₁₂ hg H₂ (theta_solvesRefs hMGU H₁₂) o₀
  have h : ∀ q', Term.subst τ₂ (A q') = B (π.forward q') := by
    intro q'
    show Term.subst τ₂ (A q') = B (F q')
    rw [hB q', SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact hτ₂ (D q').o (hcl q') w
  have h' : ∀ q, Term.subst τ₁ (B q) = A (π.backward q) := by
    intro q
    obtain ⟨q', rfl⟩ := hFsurj q
    rw [show π.backward (F q') = q' from π.leftInv q', hB q', SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact hτ₁ (D q').o (hcl q') w
  obtain ⟨π', ρ, hρ⟩ := rawStar_variant_of_mutual π h h'
  have hstar : contractedStar hMGU d₂ =
      (⟨freeCount d₂, fun q' => g (A q')⟩ : RawStar signature) :=
    congrArg (Sigma.mk (freeCount d₂)) (funext hA)
  show (contractedStar hMGU d₂).Variant (RawStar.mapRays g (contractedStar hMGU d₁₂))
  rw [hstar]
  refine ⟨π', ρ, fun i => ?_⟩
  show Term.rename ρ.forward (g (A i)) = g (B (π'.forward i))
  rw [hg.rename, hρ i]

/-- **Mapping the rays of a family of stars is the family of the mapped stars.** -/
theorem mapRays_ofFamily {σ : Signature} {ι : Type} {code : ι → Nat} {star : ι → RawStar σ}
    (f : Term σ → Term σ) :
    (RawConstellation.ofFamily code star).mapRays f =
      RawConstellation.ofFamily code fun i => RawStar.mapRays f (star i) := by
  funext k
  unfold RawConstellation.mapRays RawConstellation.ofFamily
  split <;> rfl

include hR hap H₁ H₁₂ hg H₂ in
/-- **The two-stage contraction, at the level of presentations.** `R` is a solvable forest for the
colours of `L₁` and of `L₁ ∪ L₂`; `Φ`, the first contraction of `R` seen through a ray map `g` that
does not change the rays the second stage links, is a solvable forest for the colours of `L₂`. Then
contracting `Φ` for `L₂` is, up to the choice of presentation, contracting `R` for `L₁ ∪ L₂` and
mapping its rays by `g`. The classes correspond (`classBijection`), and corresponding stars are
variants (`star_variant`). -/
theorem stages_core :
    (contracted hMGU ((contracted hMGU R (siteColours L₁)).mapRays g)
        (siteColours L₂)).PresentationEquivalent
      ((contracted hMGU R (siteColours (siteOr L₁ L₂))).mapRays g) := by
  rw [show (contracted hMGU R (siteColours (siteOr L₁ L₂))).mapRays g =
    RawConstellation.ofFamily
      (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours (siteOr L₁ L₂)) =>
        d.val.val.natCode) (fun d => RawStar.mapRays g (contractedStar hMGU d)) from
    mapRays_ofFamily g]
  refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (classBijection hMGU hR hap H₁ H₁₂ hg H₂) fun d₂ => ?_⟩
  obtain ⟨o₀, rfl⟩ := exists_star_of_class hMGU H₁ H₂ d₂
  rw [show (classBijection hMGU hR hap H₁ H₁₂ hg H₂).forward
    (classOf H₂ (phiOcc hMGU H₁ o₀)) = classOf H₁₂ o₀ from
    joinedClass_classOf hMGU hR hap H₁ H₁₂ hg H₂ o₀]
  exact star_variant hMGU hR hap H₁ H₁₂ hg H₂ o₀

end SecondStage

/-! ## Ray maps and forests -/

section ForestMap

variable {L₁ L₂ L : StableSite → Prop} {Ψ : RawConstellation signature}
  {g : Term signature → Term signature} {B : Bool → Nat → Prop}

/-- **A link of the mapped constellation is a link of the constellation**, for a ray map that keeps
the rays of `B` and adds none. -/
theorem linkedRefs_of_mapRays (hΨ : Located L Ψ) (hg : RayMap L g B) {a b : Nat × Nat}
    (h : (Ψ.mapRays g).LinkedRefs B a b) : Ψ.LinkedRefs B a b := by
  obtain ⟨v, w, hv, hw, hd⟩ := h
  rw [rayRef_mapRays] at hv hw
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hyL := hΨ _ _ _ hy
  have hzL := hΨ _ _ _ hz
  have hy' := hg.noColour _ hyL hd.1
  have hz' := hg.noColour _ hzL hd.2.1
  rw [hg.keeps _ hyL hy', hg.keeps _ hzL hz'] at hd
  exact ⟨y, z, hy, hz, hd⟩

/-- **A solvable forest stays one, seen through a ray map** that keeps its linked rays. -/
theorem SolvableForest.mapRays (hΨ : Located L Ψ) (hg : RayMap L g B) {N : Nat}
    (H : SolvableForest Ψ B N) : SolvableForest (Ψ.mapRays g) B N := by
  obtain ⟨κ, hκ⟩ := H.solvable
  refine ⟨fun i hi => H.support i (by rwa [isSome_mapRays] at hi),
    atMostOnePartner_of_linkedRefs (fun a b h => linkedRefs_of_mapRays hΨ hg h) H.partner,
    dependencyAcyclic_of_linkedRefs (fun a b h => linkedRefs_of_mapRays hΨ hg h) H.acyclic,
    κ, LinksSolved.of_refs fun a b v w hv hw hd => ?_⟩
  rw [rayRef_mapRays] at hv hw
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hyL := hΨ _ _ _ hy
  have hzL := hΨ _ _ _ hz
  have hy' := hg.noColour _ hyL hd.1
  have hz' := hg.noColour _ hzL hd.2.1
  rw [hg.keeps _ hyL hy', hg.keeps _ hzL hz'] at hd ⊢
  exact LinksSolved.refs hκ hy hz hd

end ForestMap

/-! ## Freezing in stages -/

section FreezeComposition

variable {L₁ L₂ : StableSite → Prop}

/-- **Freezing `L₁` and then `L₁ ∪ L₂` is freezing `L₁ ∪ L₂`**, ray by ray. -/
theorem freezeRay_siteOr_freezeRay (t : Term signature) :
    freezeRay (siteOr L₁ L₂) (freezeRay L₁ t) = freezeRay (siteOr L₁ L₂) t := by
  by_cases h : HasSelectedColour (siteColours L₁) t
  · have hno : ¬ HasSelectedColour (siteColours (siteOr L₁ L₂)) (freezeRay L₁ t) :=
      not_hasSelectedColour_freezeRay h
    rw [freezeRay_of_not hno, freezeRay_of_sel h,
      freezeRay_of_sel (HasSelectedColour.mono siteColours_le_left h)]
  · rw [freezeRay_of_not h]

theorem freeze_siteOr_freeze (Ψ : RawConstellation signature) :
    freeze (siteOr L₁ L₂) (freeze L₁ Ψ) = freeze (siteOr L₁ L₂) Ψ := by
  funext i
  unfold freeze RawConstellation.mapRays
  cases Ψ i with
  | none => rfl
  | some s =>
      show some (RawStar.mapRays _ (RawStar.mapRays _ s)) = some (RawStar.mapRays _ s)
      obtain ⟨n, f⟩ := s
      show (some ⟨n, fun k => freezeRay (siteOr L₁ L₂) (freezeRay L₁ (f k))⟩ : Option (RawStar signature))
        = some ⟨n, fun k => freezeRay (siteOr L₁ L₂) (f k)⟩
      congr 2
      funext k
      exact freezeRay_siteOr_freezeRay (f k)

end FreezeComposition

/-! ## C6: contraction in stages -/

section Stages

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L' L₁ L₂ : StableSite → Prop} {R u : RawConstellation signature}

/-- **C6, for solvable forests**: `R` located, a solvable forest for the colours of `L₁` and of
`L₁ ∪ L₂` (`L₁` and `L₂` apart), and its first contraction a solvable forest for the colours of
`L₂`. Then contracting for `L₂` the contraction for `L₁` is, up to the choice of presentation,
contracting for `L₁ ∪ L₂`. -/
theorem contracted_stages (hR : Located L R) (hap : Apart L₁ L₂) {N₁ N₂ N₃ : Nat}
    (H₁ : SolvableForest R (siteColours L₁) N₁)
    (H₁₂ : SolvableForest R (siteColours (siteOr L₁ L₂)) N₂)
    (H₂ : SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) N₃) :
    (contracted hMGU (contracted hMGU R (siteColours L₁)) (siteColours L₂)).PresentationEquivalent
      (contracted hMGU R (siteColours (siteOr L₁ L₂))) := by
  have hid : ∀ Ψ : RawConstellation signature, Ψ.mapRays id = Ψ := fun Ψ =>
    TreeExecution.mapRays_eq_self fun _ _ _ _ => rfl
  have H₂' : SolvableForest ((contracted hMGU R (siteColours L₁)).mapRays id) (siteColours L₂) N₃ := by
    rw [hid]; exact H₂
  have h := stages_core hMGU hR hap H₁ H₁₂ (rayMap_id (L := L) (B := siteColours L₂)) H₂'
  rw [hid, hid] at h
  exact h

/-- **C6, for solvable forests, frozen in between**: the same with the sites of `L₁` frozen after the
first stage; the result is the joined contraction with the sites of `L₁` frozen. -/
theorem contracted_stages_frozen (hR : Located L R) (hap : Apart L₁ L₂) {N₁ N₂ N₃ : Nat}
    (H₁ : SolvableForest R (siteColours L₁) N₁)
    (H₁₂ : SolvableForest R (siteColours (siteOr L₁ L₂)) N₂)
    (H₂ : SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) N₃) :
    (contracted hMGU (freeze L₁ (contracted hMGU R (siteColours L₁)))
        (siteColours L₂)).PresentationEquivalent
      (freeze L₁ (contracted hMGU R (siteColours (siteOr L₁ L₂)))) :=
  stages_core hMGU hR hap H₁ H₁₂ (rayMap_freeze hap)
    (SolvableForest.mapRays (contracted_located hMGU hR) (rayMap_freeze hap) H₂)

/-- **C6, for solvable forests, frozen in between, up to freezing both site sets at the end.** -/
theorem contracted_stages_frozen_both (hR : Located L R) (hap : Apart L₁ L₂) {N₁ N₂ N₃ : Nat}
    (H₁ : SolvableForest R (siteColours L₁) N₁)
    (H₁₂ : SolvableForest R (siteColours (siteOr L₁ L₂)) N₂)
    (H₂ : SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) N₃) :
    (freeze (siteOr L₁ L₂) (contracted hMGU (freeze L₁ (contracted hMGU R (siteColours L₁)))
        (siteColours L₂))).PresentationEquivalent
      (freeze (siteOr L₁ L₂) (contracted hMGU R (siteColours (siteOr L₁ L₂)))) := by
  obtain ⟨e⟩ := contracted_stages_frozen hMGU hR hap H₁ H₁₂ H₂
  have e' := FrozenCutChecks.freeze_equiv (siteOr L₁ L₂) e
  rw [freeze_siteOr_freeze] at e'
  exact ⟨e'⟩

/-- **The three forests of a one-class tree**: if `R ⊎ u` is a one-class tree for `selectStable`
(at most one partner per ray, acyclic, connected, exactly one class), `R` and `u` are located, and
`u` has no ray at the sites of `L₁`, then `R` is a solvable forest for the colours of `L₁` and of
`L₁ ∪ L₂`, and its first contraction is one for the colours of `L₂`. -/
theorem exists_forests_of_tree (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (R.disjointUnion u).SingleClass selectStable) :
    (∃ N, SolvableForest R (siteColours L₁) N) ∧ (∃ N, SolvableForest R (siteColours (siteOr L₁ L₂)) N) ∧
      ∃ N, SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) N := by
  obtain ⟨N, hN⟩ := supportBelow_of_singleClass hone hsc hconn
  obtain ⟨κ, hκ⟩ := hone.exists_linksSolvedBySubstitutions_of_singleClass hN hacyc hsc hconn
  obtain ⟨hGone, hGacyc, hGconn, -, hGsc⟩ :=
    preservation_contracted hMGU hR hu hu₁ hone hacyc hconn hsc
  obtain ⟨M, hM⟩ := supportBelow_of_singleClass hGone hGsc hGconn
  obtain ⟨κG, hκG⟩ := hGone.exists_linksSolvedBySubstitutions_of_singleClass hM hGacyc hGsc hGconn
  exact ⟨⟨N, solvableForest_of_tree hN hone hacyc hκ⟩,
    ⟨N, solvableForest_of_tree hN hone hacyc hκ⟩, ⟨M, solvableForest_of_tree hM hGone hGacyc hκG⟩⟩

/-- **C6 on one-class trees.** Let `R ⊎ u` be a one-class tree for `selectStable` (at most one
partner per ray, acyclic, every two stars reaching each other, exactly one class), `R`, `u` located,
`L₁` and `L₂` apart, and `u` without rays at the sites of `L₁`. Then contracting `R` for `L₁` and then
for `L₂` is, up to the choice of presentation, contracting it for `L₁ ∪ L₂`. -/
theorem contracted_stages_of_tree (hR : Located L R) (hu : Located L' u) (hap : Apart L₁ L₂)
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (R.disjointUnion u).SingleClass selectStable) :
    (contracted hMGU (contracted hMGU R (siteColours L₁)) (siteColours L₂)).PresentationEquivalent
      (contracted hMGU R (siteColours (siteOr L₁ L₂))) := by
  obtain ⟨⟨_, H₁⟩, ⟨_, H₁₂⟩, ⟨_, H₂⟩⟩ := exists_forests_of_tree hMGU hR hu hu₁ hone hacyc hconn hsc
  exact contracted_stages hMGU hR hap H₁ H₁₂ H₂

/-- **C6 on one-class trees, frozen in between.** -/
theorem contracted_stages_frozen_of_tree (hR : Located L R) (hu : Located L' u) (hap : Apart L₁ L₂)
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (R.disjointUnion u).SingleClass selectStable) :
    (contracted hMGU (freeze L₁ (contracted hMGU R (siteColours L₁)))
        (siteColours L₂)).PresentationEquivalent
      (freeze L₁ (contracted hMGU R (siteColours (siteOr L₁ L₂)))) ∧
    (freeze (siteOr L₁ L₂) (contracted hMGU (freeze L₁ (contracted hMGU R (siteColours L₁)))
        (siteColours L₂))).PresentationEquivalent
      (freeze (siteOr L₁ L₂) (contracted hMGU R (siteColours (siteOr L₁ L₂)))) := by
  obtain ⟨⟨_, H₁⟩, ⟨_, H₁₂⟩, ⟨_, H₂⟩⟩ := exists_forests_of_tree hMGU hR hu hu₁ hone hacyc hconn hsc
  exact ⟨contracted_stages_frozen hMGU hR hap H₁ H₁₂ H₂,
    contracted_stages_frozen_both hMGU hR hap H₁ H₁₂ H₂⟩

end Stages

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutStages
