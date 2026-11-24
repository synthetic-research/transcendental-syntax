import Experiments.LocalisedStellar.ForestExecution
import Experiments.LocalisedStellar.Freezing
import TranscendentalSyntax.SharedVariables

/-!
# The localised stellar model: contraction in stages

Executing a constellation for the colours of the sites of `L₁`, and then for those of `L₂`, is
executing it for both at once, up to the choice of presentation, in the localised stellar model
((V0) in #58, C3). This holds for solvable forests, so for one side of a one-class tree whose other
side has no ray at `L₁`, and with the sites of `L₁` frozen in between. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**What it proves.** Let `R` be located, and `L₁` and `L₂` apart.
- *For solvable forests.* If `R` is a solvable forest for the colours of `L₁` and for those of
  `L₁ ∪ L₂`, and its contraction for `L₁` is one for the colours of `L₂`:
  ```lean
  theorem contracted_stages (hR : Located L R) (hap : Apart L₁ L₂) {N₁ N₂ N₃ : Nat}
      (H₁ : SolvableForest R (siteColours L₁) N₁)
      (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N₂)
      (H₂ : SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) N₃) :
      (contracted hMGU (contracted hMGU R (siteColours L₁))
          (siteColours L₂)).PresentationEquivalent
        (contracted hMGU R (siteColours (sitesUnion L₁ L₂)))
  ```
- *Frozen.* With the sites of `L₁` frozen after the first stage, the second gives the joined
  contraction with the sites of `L₁` frozen (`contracted_stages_frozen`). With both site sets frozen
  at the end, as freezing `L₁` and then `L₁ ∪ L₂` is freezing `L₁ ∪ L₂`
  (`freeze_sitesUnion_freeze`), both ways give the same (`contracted_stages_frozen_both`).
- *On one-class trees* (`contracted_stages_of_tree`, `contracted_stages_frozen_of_tree`). If `R ⊎ u`
  has at most one partner per ray, no cycle, every star reaching every star and exactly one class,
  for `selectStable`, `u` is located and has no ray at the sites of `L₁`, the forests are there
  (`exists_forests_of_tree`), and the stages compose. The context `u` may have rays at `L₂`.
- *With a map of the rays in between* (`contracted_firstStage_equiv`). The common form: the *first
  stage* is the contraction for `L₁` with its rays mapped by a `g` that keeps the rays with a colour
  of `L₂`, adds none, and commutes with renamings and plain substitutions (`UnselectedRayMap`);
  contracting it for `L₂` is the joined contraction with its rays mapped by `g`. The identity and
  freezing at `L₁` are such maps (`unselectedRayMap_id`, `unselectedRayMap_freezeRay`).

**The proof** (#58 issuecomment-7129047558).
- *No link is lost at the second stage* (`firstStage_dual`). Every solution of the joined links of
  `R` factors through the first stage's principal solutions, so linked rays at `L₂` have instances
  that unify.
- *The classes correspond* (`secondStageClassBijection`). Reach for `L₁ ∪ L₂` in `R` is reach for
  `L₂` between the stars that the stars of `R` are contracted to (`firstStage_linkReach`,
  `linkReach_of_firstStage`), so the classes of the second stage are the joined classes of `R`
  (`secondStage_forestClass_eq_iff`).
- *The stars correspond* (`secondStage_star_variant`). The rays of both are the instances of the
  same free rays of `R` (`SecondStageOrigin`), under the composite of the two stages' principal
  substitutions (`compositeSubst`) and under the joined one. Both solve the joined links of `R` and
  are most general (`compositeSubst_solves`, `exists_factor_compositeSubst`), so each star is an
  instance of the other, and the two are variants (`rawStar_variant_of_mutual_instances`, by the
  main library's uniqueness argument for principal solutions, `OutputEquivalent.variant`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, and the
  dependency graph, its acyclicity and its reach.
- Item 2 [H4]: located rays and their links, through `LocalisedStellar.SiteColours`.
No universe, orthogonality, behaviour or test enters. Most general unifiers (`hMGU`, as in the
library's execution) are used wherever a contraction is mentioned.

**Changes from the research proofs.** The statements are those of the probe, with these renamings:
`rawStar_variant_of_mutual_instances` (the probe's `rawStar_variant_of_mutual`), `UnselectedRayMap`,
`unselectedRayMap_id` and `unselectedRayMap_freezeRay` (`RayMap`, `rayMap_id` and `rayMap_freeze`),
`firstStage_rayRef` and `exists_of_firstStage_rayRef` (`phi_rayRef_of_psi` and
`psi_of_phi_rayRef`), `firstStage_dual` and `dual_of_firstStage` (`phi_linked` and
`linked_of_phi`), `firstStage_not_dual` and `not_dual_of_firstStage` (`phi_noPartner_of_noPartner`
and `noPartner_of_phi`), `firstStage_linkReach` and `linkReach_of_firstStage` (`phi_reach_of_reach`
and `reach_of_phi_reach`), `firstStage_isSome`, `firstStageOccurrence` and
`exists_classCode_of_firstStage` (`isSome_codeOf`, `phiOcc` and `exists_codeOf`),
`secondStage_forestClass_eq_iff` (`classPhi_eq_iff`), `compositeSubst`, `compositeSubst_apply`,
`subst_compositeSubst` and `compositeSubst_solves` (`comp`, `comp_apply`, `subst_comp` and
`comp_solves`), `exists_factor_compositeSubst` (`comp_principal`),
`exists_star_of_secondStage_class` (`exists_star_of_class`), `joinedClass_forestClass`
(`joinedClass_classOf`), `secondStageClassBijection` (`classBijection`), `SecondStageOrigin`,
`nonempty_secondStageOrigin` and `secondStageOrigin` (`Origin`, `nonempty_origin` and `originOf`),
`exists_secondStage_freePort` (`exists_port_of_free`), `secondStage_star_variant`
(`star_variant`), `contracted_firstStage_equiv` (`stages_core`),
`freezeRay_sitesUnion_freezeRay` and `freeze_sitesUnion_freeze` (`freezeRay_siteOr_freezeRay` and
`freeze_siteOr_freeze`). The fields of `SecondStageOrigin` are renamed, and the probe's existential
form of it, `exists_origin`, is `nonempty_secondStageOrigin` itself. The probe's `siteOr` is the
main library's `sitesUnion`, and its `linkReach_mono` the main library's
`RawConstellation.LinkReach.monoSelection`.

**Scope.** Located constellations of `LocalisedStellar.Core`, under the library's ray-injective
execution. Not ES2022 as printed, and no equivalence with ES2022's semantics is claimed. For
solvable forests, that the first contraction is one for `L₂` is a hypothesis here;
`LocalisedStellar.CutCoherence` derives it from the joined forest (`exists_secondStage_forest`).
Equality up to presentation is equality up to the order of the stars and variants of them
(`RawConstellation.PresentationEquivalent`).

**Not here.** Two constellations contracted side by side (`LocalisedStellar.ContractionLocality`),
and the composition of two cuts into one statement (`LocalisedStellar.CutCoherence`). Statements of
the research probe `Probe/FrozenCutStages.lean` (branch `research/c3-v0-formula-associativity`,
unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Mutual instances of two families of terms are variant stars -/

section Variant

variable {σ : Signature}

/-- A substitution of scoped terms, scoped at one place, is the scoped term of the substitution. -/
theorem substAcross_fromTerm {V W : Type} (v : V) (w : W) (τ : Nat → Term σ) (t : Term σ) :
    ScopedTerm.substAcross (fun (_ : V) x => ScopedTerm.fromTerm w (τ x))
      (ScopedTerm.fromTerm v t) = ScopedTerm.fromTerm w (Term.subst τ t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross _
          (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm w (Term.subst τ (args i)))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- **Two families of terms, each the instance of the other by one substitution, are variant
stars**: one renaming of the variables and a bijection of the rays carry one to the other. This is
the main library's uniqueness argument for principal solutions (`OutputEquivalent.variant`), at one
scope. -/
theorem rawStar_variant_of_mutual_instances {n m : Nat} {a : Fin n → Term σ} {b : Fin m → Term σ}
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

/-! ## Maps of the rays that the second stage does not see -/

section RayMaps

/-- **A map of the rays that keeps those of the selection `B`**, for rays located at `L`: it keeps
rays with a colour of `B` and adds none, and commutes with plain substitutions on rays located at
`L`, and with renamings. The identity is one, and freezing at sites apart from those of `B` is one
(`unselectedRayMap_freezeRay`). -/
structure UnselectedRayMap (L : StableSite → Prop) (g : Term signature → Term signature)
    (B : Bool → Nat → Prop) : Prop where
  keeps : ∀ t, LocatedRay L t → HasSelectedColour B t → g t = t
  noColour : ∀ t, LocatedRay L t → HasSelectedColour B (g t) → HasSelectedColour B t
  subst : ∀ (α : Nat → Term signature), (∀ z, PlainTerm (α z)) → ∀ t, LocatedRay L t →
    g (Term.subst α t) = Term.subst α (g t)
  rename : ∀ (ρ : Nat → Nat) (t : Term signature), Term.rename ρ (g t) = g (Term.rename ρ t)

theorem unselectedRayMap_id {L : StableSite → Prop} {B : Bool → Nat → Prop} :
    UnselectedRayMap L id B where
  keeps _ _ _ := rfl
  noColour _ _ h := h
  subst _ _ _ _ := rfl
  rename _ _ := rfl

/-- **Freezing at the sites of `L₁` keeps the rays of `L₂`**, when `L₁` and `L₂` are apart. -/
theorem unselectedRayMap_freezeRay {L L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂) :
    UnselectedRayMap L (freezeRay L₁) (siteColours L₂) where
  keeps t ht h := by
    refine freezeRay_of_not_selected fun h₁ => ?_
    rcases ht with ⟨b, ℓ, t, -, ht, rfl⟩ | hp
    · exact hap ℓ ((hasSelectedColour_siteRay_iff ht).mp h₁)
        ((hasSelectedColour_siteRay_iff ht).mp h)
    · exact PlainTerm.not_hasSelectedColour hp h
  noColour t _ h := by
    by_cases h₁ : HasSelectedColour (siteColours L₁) t
    · exact absurd h (not_hasSelectedColour_freezeRay h₁)
    · rwa [freezeRay_of_not_selected h₁] at h
  subst α hα t _ := by
    by_cases h : HasSelectedColour (siteColours L₁) t
    · rw [freezeRay_of_selected h, freezeRay_of_selected (h.subst α), underlying_subst_plain hα]
    · rw [freezeRay_of_not_selected h,
        freezeRay_of_not_selected fun h' => h (HasSelectedColour.of_subst_plain hα h')]
  rename ρ t := rename_freezeRay L₁ ρ t

variable {L : StableSite → Prop} {Ψ : RawConstellation signature}
  {g : Term signature → Term signature} {B : Bool → Nat → Prop}

/-- **A link of the mapped constellation is a link of the constellation.** -/
theorem linkedRefs_of_mapRays (hΨ : Located L Ψ) (hg : UnselectedRayMap L g B) {a b : Nat × Nat}
    (h : (Ψ.mapRays g).LinkedRefs B a b) : Ψ.LinkedRefs B a b := by
  obtain ⟨v, w, hv, hw, hd⟩ := h
  rw [RawConstellation.rayRef_mapRays] at hv hw
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hyL := hΨ _ _ _ hy
  have hzL := hΨ _ _ _ hz
  have hy' := hg.noColour _ hyL hd.1
  have hz' := hg.noColour _ hzL hd.2.1
  rw [hg.keeps _ hyL hy', hg.keeps _ hzL hz'] at hd
  exact ⟨y, z, hy, hz, hd⟩

/-- **A solvable forest stays one, with its rays mapped.** -/
theorem SolvableForest.mapRays (hΨ : Located L Ψ) (hg : UnselectedRayMap L g B) {N : Nat}
    (H : SolvableForest Ψ B N) : SolvableForest (Ψ.mapRays g) B N := by
  obtain ⟨κ, hκ⟩ := H.solvable
  have hl := fun a b (h : (Ψ.mapRays g).LinkedRefs B a b) => linkedRefs_of_mapRays hΨ hg h
  refine ⟨fun i hi => H.support i (by rwa [isSome_mapRays] at hi),
    atMostOnePartner_of_linkedRefs hl H.partner,
    DependencyAcyclic.of_linkedRefs (fun a b v w ha hb hd => hl a b ⟨v, w, ha, hb, hd⟩) H.acyclic,
    κ, linksSolvedBySubstitutions_of_refs fun a b v w hv hw hd => ?_⟩
  rw [RawConstellation.rayRef_mapRays] at hv hw
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hyL := hΨ _ _ _ hy
  have hzL := hΨ _ _ _ hz
  have hy' := hg.noColour _ hyL hd.1
  have hz' := hg.noColour _ hzL hd.2.1
  rw [hg.keeps _ hyL hy', hg.keeps _ hzL hz'] at hd ⊢
  exact linksSolvedBySubstitutions_refs hκ hy hz hd

end RayMaps

/-! ## The links of the second stage

The *first stage* is `(contracted hMGU R (siteColours L₁)).mapRays g`: the contraction of `R` for
the colours of `L₁`, with its rays mapped by `g`, which the docstrings call *seen through `g`*. The
second stage contracts it for the colours of `L₂`. -/

section FirstStage

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L₁ L₂ : StableSite → Prop} {R : RawConstellation signature} (hR : Located L R)
  (hap : Apart L₁ L₂) {N₁ N₂ : Nat} (H₁ : SolvableForest R (siteColours L₁) N₁)
  (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N₂)
  {g : Term signature → Term signature} (hg : UnselectedRayMap L g (siteColours L₂))

/-- **A ray of the contracted constellation, seen through `g`, is a ray of the first stage.** -/
theorem firstStage_rayRef {c : Nat × Nat} {y : Term signature}
    (h : (contracted hMGU R (siteColours L₁)).rayRef c.1 c.2 = some y) :
    ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some (g y) := by
  rw [RawConstellation.rayRef_mapRays, h]
  rfl

/-- **Every ray of the first stage is one of these.** -/
theorem exists_of_firstStage_rayRef {c : Nat × Nat} {v : Term signature}
    (h : ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some v) :
    ∃ y, (contracted hMGU R (siteColours L₁)).rayRef c.1 c.2 = some y ∧ v = g y := by
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨y, hy, rfl⟩

include hR H₁₂ hg in
/-- **No link is lost at the second stage**: two rays of `R` linked for `L₂` have linked principal
instances, seen through `g`. A solution of the joined links of `R` factors through the first stage's
principal solutions, so the instances unify, and they keep their colours. -/
theorem firstStage_dual {a b : Nat × Nat} {x z : Term signature} (hx : R.rayRef a.1 a.2 = some x)
    (hz : R.rayRef b.1 b.2 = some z) (hd : Dual (siteColours L₂) x z) :
    Dual (siteColours L₂) (g (Term.subst (principalSubst hMGU H₁ a.1) x))
      (g (Term.subst (principalSubst hMGU H₁ b.1) z)) := by
  obtain ⟨κ, hκ⟩ := H₁₂.solvable
  have hκ₁ : R.LinksSolvedBySubstitutions (siteColours L₁) κ :=
    fun s s' hd => hκ s s' (Dual.mono siteColours_le_sitesUnion_left hd)
  let oa : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩
  let ob : R.Occurrence := ⟨b.1, RawConstellation.isSome_of_rayRef hz⟩
  obtain ⟨τa, hτa⟩ := exists_factor_principalSubst hMGU H₁ hκ₁ oa
  obtain ⟨τb, hτb⟩ := exists_factor_principalSubst hMGU H₁ hκ₁ ob
  have hxL := hR _ _ _ hx
  have hzL := hR _ _ _ hz
  -- the two instances, with their variables read by `τa`, `τb`, have one colour-erased term
  have hcomp : ∀ (o : R.Occurrence) {τ : Nat → Term signature}
      (h : ∀ o' : R.Occurrence, forestClass H₁ o' = forestClass H₁ o → ∀ w,
        Term.subst τ (principalSubst hMGU H₁ o'.val w) = κ o'.val w) (t : Term signature),
      Term.subst τ (Term.underlying (Term.subst (principalSubst hMGU H₁ o.val) t)) =
        Term.subst (κ o.val) (Term.underlying t) := fun o τ h t => by
    rw [underlying_subst_plain (plainTerm_principalSubst hMGU H₁ o.val),
      SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact h o rfl w
  have he : Term.subst τa (Term.underlying (Term.subst (principalSubst hMGU H₁ a.1) x)) =
      Term.subst τb (Term.underlying (Term.subst (principalSubst hMGU H₁ b.1) z)) := by
    rw [show principalSubst hMGU H₁ a.1 = principalSubst hMGU H₁ oa.val from rfl,
      show principalSubst hMGU H₁ b.1 = principalSubst hMGU H₁ ob.val from rfl, hcomp oa hτa x,
      hcomp ob hτb z]
    exact linksSolvedBySubstitutions_refs hκ hx hz (Dual.mono siteColours_le_sitesUnion_right hd)
  have hsel := dual_subst_of_unify hxL hzL (Dual.mono (siteColours_le_selectStable _) hd)
    (plainTerm_principalSubst hMGU H₁ a.1) (plainTerm_principalSubst hMGU H₁ b.1) he
  have hya := hd.1.subst (principalSubst hMGU H₁ a.1)
  have hyb := hd.2.1.subst (principalSubst hMGU H₁ b.1)
  rw [hg.keeps _ (LocatedRay.subst_plain hxL (plainTerm_principalSubst hMGU H₁ a.1)) hya,
    hg.keeps _ (LocatedRay.subst_plain hzL (plainTerm_principalSubst hMGU H₁ b.1)) hyb]
  exact ⟨hya, hyb, hsel.2.2⟩

include hR hg in
/-- **A link between the instances, seen through `g`, is a link between the rays.** -/
theorem dual_of_firstStage {a b : Nat × Nat} {x z : Term signature}
    (hx : R.rayRef a.1 a.2 = some x) (hz : R.rayRef b.1 b.2 = some z)
    (hd : Dual (siteColours L₂) (g (Term.subst (principalSubst hMGU H₁ a.1) x))
      (g (Term.subst (principalSubst hMGU H₁ b.1) z))) : Dual (siteColours L₂) x z := by
  have hxL := hR _ _ _ hx
  have hzL := hR _ _ _ hz
  have hxL' := LocatedRay.subst_plain hxL (plainTerm_principalSubst hMGU H₁ a.1)
  have hzL' := LocatedRay.subst_plain hzL (plainTerm_principalSubst hMGU H₁ b.1)
  have hx' := hg.noColour _ hxL' hd.1
  have hz' := hg.noColour _ hzL' hd.2.1
  rw [hg.keeps _ hxL' hx', hg.keeps _ hzL' hz'] at hd
  exact dual_of_subst_plain (plainTerm_principalSubst hMGU H₁ a.1)
    (plainTerm_principalSubst hMGU H₁ b.1) hd

include hR hg in
/-- **The principal instance, seen through `g`, of a ray of `R` with no partner for `L₂` has no
partner for `L₂` in the first stage.** -/
theorem firstStage_not_dual {a : Nat × Nat} {x : Term signature}
    (hx : R.rayRef a.1 a.2 = some x)
    (hno : ∀ (b : Nat × Nat) (z : Term signature), R.rayRef b.1 b.2 = some z →
      ¬ Dual (siteColours L₂) x z) {c : Nat × Nat} {v : Term signature}
    (hv : ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some v) :
    ¬ Dual (siteColours L₂) (g (Term.subst (principalSubst hMGU H₁ a.1) x)) v := by
  intro hd
  obtain ⟨y, hy, rfl⟩ := exists_of_firstStage_rayRef hMGU hv
  obtain ⟨d, q, z, -, -, hz, rfl, -⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H₁ hy
  exact hno _ z hz (dual_of_firstStage hMGU hR H₁ hg hx hz hd)

include hR hap H₁₂ hg in
/-- **A ray of `R` whose principal instance, seen through `g`, has no partner for `L₂` in the first
stage has no partner for `L₂` in `R`.** -/
theorem not_dual_of_firstStage {a : Nat × Nat} {x : Term signature}
    (hx : R.rayRef a.1 a.2 = some x)
    (hno : ∀ (c : Nat × Nat) (v : Term signature),
      ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some v →
      ¬ Dual (siteColours L₂) (g (Term.subst (principalSubst hMGU H₁ a.1) x)) v) (b : Nat × Nat)
    {z : Term signature} (hz : R.rayRef b.1 b.2 = some z) : ¬ Dual (siteColours L₂) x z := by
  intro hd
  obtain ⟨d, q, -, -, hψ⟩ := contracted_rayRef_of_free hMGU H₁ hz fun b' z' hz' hd' =>
    not_dual_of_apart hap (hR _ _ _ hz) hd.2.1 hd'
  exact hno _ _ (firstStage_rayRef hMGU (c := (d.val.val.natCode, q.val)) hψ)
    (firstStage_dual hMGU hR H₁ H₁₂ hg hx hz hd)

include hR hap H₁₂ hg in
/-- **Joined reach in `R` is reach for `L₂` in the first stage**, between the stars that the stars
of `R` are contracted to: a link for `L₁` stays at one star, and a link for `L₂` is not lost. -/
theorem firstStage_linkReach {i j : Nat} (h : R.LinkReach (siteColours (sitesUnion L₁ L₂)) i j)
    (hi : (R i).isSome) (hj : (R j).isSome) :
    ((contracted hMGU R (siteColours L₁)).mapRays g).LinkReach (siteColours L₂)
      (classCode H₁ ⟨i, hi⟩) (classCode H₁ ⟨j, hj⟩) := by
  induction h with
  | refl => exact .refl
  | @tail m j _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      have hm : (R m).isSome := r.isSome
      have hrL := hR _ _ _ r.rayRef_eq
      have hsL := hR _ _ _ s.rayRef_eq
      refine (ih hm).trans ?_
      rcases dual_or_of_sitesUnion hrL hsL hd with hd₁ | hd₂
      · have : forestClass H₁ ⟨m, hm⟩ = forestClass H₁ ⟨j, hj⟩ :=
          (forestClass_eq_iff H₁ _ _).mpr (RawConstellation.LinkReach.single ⟨r, s, hd₁⟩)
        rw [show classCode H₁ ⟨m, hm⟩ = classCode H₁ ⟨j, hj⟩ from
          congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) _ =>
            d.val.val.natCode) this]
        exact .refl
      · obtain ⟨da, qa, hqa, hda, hya⟩ :=
          contracted_rayRef_of_free hMGU H₁ (a := (m, r.index.val)) r.rayRef_eq
            fun b z hz hd' => not_dual_of_apart hap hrL hd₂.1 hd'
        obtain ⟨db, qb, hqb, hdb, hyb⟩ :=
          contracted_rayRef_of_free hMGU H₁ (a := (j, s.index.val)) s.rayRef_eq
            fun b z hz hd' => not_dual_of_apart hap hsL hd₂.2.1 hd'
        have hlinked : ((contracted hMGU R (siteColours L₁)).mapRays g).Linked (siteColours L₂)
            da.val.val.natCode db.val.val.natCode :=
          RawConstellation.linked_of_rayRef (a := (da.val.val.natCode, qa.val))
            (b := (db.val.val.natCode, qb.val))
            (firstStage_rayRef hMGU (c := (da.val.val.natCode, qa.val)) hya)
            (firstStage_rayRef hMGU (c := (db.val.val.natCode, qb.val)) hyb)
            (firstStage_dual hMGU hR H₁ H₁₂ hg (a := (m, r.index.val)) (b := (j, s.index.val))
              r.rayRef_eq s.rayRef_eq hd₂)
        rw [hda, hdb] at hlinked
        exact RawConstellation.LinkReach.single hlinked

include hR hg in
/-- **Reach for `L₂` in the first stage is joined reach in `R`**, between the stars of the classes
that the stars of the first stage come from. -/
theorem linkReach_of_firstStage {k k' : Nat}
    (h : ((contracted hMGU R (siteColours L₁)).mapRays g).LinkReach (siteColours L₂) k k')
    {o : R.Occurrence} (ho : classCode H₁ o = k) {o' : R.Occurrence} (ho' : classCode H₁ o' = k') :
    R.LinkReach (siteColours (sitesUnion L₁ L₂)) o.val o'.val := by
  have hmono : ∀ {p p' : R.Occurrence}, forestClass H₁ p = forestClass H₁ p' →
      R.LinkReach (siteColours (sitesUnion L₁ L₂)) p.val p'.val := fun e =>
    RawConstellation.LinkReach.monoSelection siteColours_le_sitesUnion_left
      ((forestClass_eq_iff H₁ _ _).mp e)
  induction h generalizing o' with
  | refl =>
      exact hmono (RayInjectiveCorrectSaturatedDiagram.natCode_injective (ho.trans ho'.symm))
  | @tail m n _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      obtain ⟨y, hy, hyv⟩ := exists_of_firstStage_rayRef hMGU (c := (m, r.index.val)) r.rayRef_eq
      obtain ⟨y', hy', hyv'⟩ :=
        exists_of_firstStage_rayRef hMGU (c := (n, s.index.val)) s.rayRef_eq
      obtain ⟨da, qa, x, hka, -, hx, hya, -⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H₁ hy
      obtain ⟨db, qb, z, hkb, -, hz, hyb, -⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H₁ hy'
      -- the stars of `R` that the linked rays come from
      have hocca : (R (freeRayRef da qa).1).isSome := da.onRaw.presentation.map.vertexDefined _
      have hoccb : (R (freeRayRef db qb).1).isSome := db.onRaw.presentation.map.vertexDefined _
      have hca : forestClass H₁ ⟨_, hocca⟩ = da :=
        (eq_forestClass H₁ (d := da) ⟨presentedDiagramOver da.onRaw, da.onRaw_class,
          (freePortAt da qa).val.vertex, rfl⟩).symm
      have hcb : forestClass H₁ ⟨_, hoccb⟩ = db :=
        (eq_forestClass H₁ (d := db) ⟨presentedDiagramOver db.onRaw, db.onRaw_class,
          (freePortAt db qb).val.vertex, rfl⟩).symm
      have ha : classCode H₁ ⟨_, hocca⟩ = m := by
        unfold classCode; rw [hca]; exact hka
      have hb : classCode H₁ ⟨_, hoccb⟩ = n := by
        unfold classCode; rw [hcb]; exact hkb
      have hdR : Dual (siteColours L₂) x z := by
        rw [hyv, hyv', hya, hyb] at hd
        exact dual_of_firstStage hMGU hR H₁ hg hx hz hd
      have h₁ := ih ha
      have h₂ : R.LinkReach (siteColours (sitesUnion L₁ L₂)) (freeRayRef da qa).1
          (freeRayRef db qb).1 :=
        RawConstellation.LinkReach.single (RawConstellation.linked_of_rayRef hx hz
          (Dual.mono siteColours_le_sitesUnion_right hdR))
      have h₃ : R.LinkReach (siteColours (sitesUnion L₁ L₂)) (freeRayRef db qb).1 o'.val :=
        hmono (p := ⟨_, hoccb⟩)
          (RayInjectiveCorrectSaturatedDiagram.natCode_injective (hb.trans ho'.symm))
      exact (h₁.trans h₂).trans h₃

end FirstStage

/-! ## The classes of the second stage are the joined classes of `R` -/

section SecondStage

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L₁ L₂ : StableSite → Prop} {R : RawConstellation signature} (hR : Located L R)
  (hap : Apart L₁ L₂) {N₁ N₂ N₃ : Nat} (H₁ : SolvableForest R (siteColours L₁) N₁)
  (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N₂)
  {g : Term signature → Term signature} (hg : UnselectedRayMap L g (siteColours L₂))
  (H₂ : SolvableForest ((contracted hMGU R (siteColours L₁)).mapRays g) (siteColours L₂) N₃)

/-- The first stage has a star at the code of each class of `R` for `L₁`. -/
theorem firstStage_isSome (o : R.Occurrence) :
    (((contracted hMGU R (siteColours L₁)).mapRays g) (classCode H₁ o)).isSome := by
  rw [isSome_mapRays, show contracted hMGU R (siteColours L₁) (classCode H₁ o) =
    some (contractedStar hMGU (forestClass H₁ o)) from contracted_code hMGU _]
  rfl

/-- **The star of the first stage that a star of `R` is contracted to**: the star of its class. -/
noncomputable abbrev firstStageOccurrence (o : R.Occurrence) :
    ((contracted hMGU R (siteColours L₁)).mapRays g).Occurrence :=
  ⟨classCode H₁ o, firstStage_isSome hMGU H₁ o⟩

include H₁ in
/-- **Every star of the first stage is the star of a class of `R`.** -/
theorem exists_classCode_of_firstStage
    (k : ((contracted hMGU R (siteColours L₁)).mapRays g).Occurrence) :
    ∃ o : R.Occurrence, classCode H₁ o = k.val := by
  have hk := k.property
  rw [isSome_mapRays] at hk
  obtain ⟨d, hd⟩ := ofFamily_isSome_iff.mp hk
  obtain ⟨o, rfl⟩ := exists_eq_forestClass H₁ d
  exact ⟨o, hd⟩

include hR hap H₁₂ hg in
/-- **The classes of the second stage are the joined classes**: two stars of `R` are contracted to
stars of one class of the first stage for `L₂` exactly when they are in one class of `R` for
`L₁ ∪ L₂`. -/
theorem secondStage_forestClass_eq_iff (o o' : R.Occurrence) :
    forestClass H₂ (firstStageOccurrence hMGU H₁ o) =
        forestClass H₂ (firstStageOccurrence hMGU H₁ o') ↔
      forestClass H₁₂ o = forestClass H₁₂ o' := by
  rw [forestClass_eq_iff H₂, forestClass_eq_iff H₁₂]
  exact ⟨fun h => linkReach_of_firstStage hMGU hR H₁ hg h rfl rfl,
    fun h => firstStage_linkReach hMGU hR hap H₁ H₁₂ hg h o.property o'.property⟩

/-- **The composite principal substitution** of a star of `R`: the principal substitution of the
first stage, then the one of the second stage at the star it is contracted to. -/
noncomputable def compositeSubst (i : Nat) : Nat → Term signature :=
  if h : (R i).isSome then
    fun w => Term.subst (principalSubst hMGU H₂ (classCode H₁ ⟨i, h⟩)) (principalSubst hMGU H₁ i w)
  else Term.var

theorem compositeSubst_apply (o : R.Occurrence) (w : Nat) :
    compositeSubst hMGU H₁ H₂ o.val w =
      Term.subst (principalSubst hMGU H₂ (classCode H₁ o)) (principalSubst hMGU H₁ o.val w) := by
  unfold compositeSubst
  rw [dite_eq_left o.property]

/-- Substituting the composite substitution is substituting the two stages in turn. -/
theorem subst_compositeSubst (o : R.Occurrence) (t : Term signature) :
    Term.subst (compositeSubst hMGU H₁ H₂ o.val) t =
      Term.subst (principalSubst hMGU H₂ (classCode H₁ o))
        (Term.subst (principalSubst hMGU H₁ o.val) t) := by
  rw [SourceDualDescent.subst_subst]
  congr 1
  funext w
  exact compositeSubst_apply hMGU H₁ H₂ o w

include hR hap H₁₂ hg in
/-- **The composite substitution solves the joined links of `R`**: a link for `L₁` is solved by the
first stage, a link for `L₂` by the second, on the instances, where it is not lost. -/
theorem compositeSubst_solves :
    R.LinksSolvedBySubstitutions (siteColours (sitesUnion L₁ L₂))
      (compositeSubst hMGU H₁ H₂) := by
  refine linksSolvedBySubstitutions_of_refs fun a b x z hx hz hd => ?_
  have hxL := hR _ _ _ hx
  have hzL := hR _ _ _ hz
  let oa : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩
  let ob : R.Occurrence := ⟨b.1, RawConstellation.isSome_of_rayRef hz⟩
  rw [show a.1 = oa.val from rfl, show b.1 = ob.val from rfl, subst_compositeSubst,
    subst_compositeSubst]
  rcases dual_or_of_sitesUnion hxL hzL hd with hd₁ | hd₂
  · -- one class of the first stage
    have hcl : forestClass H₁ oa = forestClass H₁ ob :=
      (forestClass_eq_iff H₁ oa ob).mpr
        (RawConstellation.LinkReach.single (RawConstellation.linked_of_rayRef hx hz hd₁))
    have hcode : classCode H₁ oa = classCode H₁ ob :=
      congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) _ =>
        d.val.val.natCode) hcl
    rw [hcode]
    congr 1
    exact principalSubst_solves hMGU H₁ hx hz hd₁
  · -- a link of the second stage, on the instances
    obtain ⟨da, qa, -, hda, hya⟩ := contracted_rayRef_of_free hMGU H₁ hx fun b' z' hz' hd' =>
      not_dual_of_apart hap hxL hd₂.1 hd'
    obtain ⟨db, qb, -, hdb, hyb⟩ := contracted_rayRef_of_free hMGU H₁ hz fun b' z' hz' hd' =>
      not_dual_of_apart hap hzL hd₂.2.1 hd'
    have hl := firstStage_dual hMGU hR H₁ H₁₂ hg hx hz hd₂
    have hcoa : da.val.val.natCode = classCode H₁ oa := by rw [hda]; rfl
    have hcob : db.val.val.natCode = classCode H₁ ob := by rw [hdb]; rfl
    have hs := principalSubst_solves hMGU H₂ (a := (da.val.val.natCode, qa.val))
      (b := (db.val.val.natCode, qb.val)) (firstStage_rayRef hMGU (c := (_, _)) hya)
      (firstStage_rayRef hMGU (c := (_, _)) hyb) hl
    rw [hg.keeps _ (LocatedRay.subst_plain hxL (plainTerm_principalSubst hMGU H₁ a.1))
        (hd₂.1.subst _),
      hg.keeps _ (LocatedRay.subst_plain hzL (plainTerm_principalSubst hMGU H₁ b.1))
        (hd₂.2.1.subst _),
      underlying_subst_plain (plainTerm_principalSubst hMGU H₁ a.1),
      underlying_subst_plain (plainTerm_principalSubst hMGU H₁ b.1)] at hs
    rw [← hcoa, ← hcob]
    exact hs

include hR hap H₁₂ hg in
/-- **The composite substitution is most general**: a solution of the joined links of `R` is, on the
stars of one joined class, an instance of the composite substitution. On each class of `R` for `L₁`
it factors through the principal solution of the class; the factors, at the stars of the first
stage, solve its links for `L₂`, so they factor through the second stage's principal solution. -/
theorem exists_factor_compositeSubst {κ : Nat → Nat → Term signature}
    (hκ : R.LinksSolvedBySubstitutions (siteColours (sitesUnion L₁ L₂)) κ) (o₀ : R.Occurrence) :
    ∃ τ : Nat → Term signature, ∀ o : R.Occurrence, forestClass H₁₂ o = forestClass H₁₂ o₀ →
      ∀ w, Term.subst τ (compositeSubst hMGU H₁ H₂ o.val w) = κ o.val w := by
  have hκ₁ : R.LinksSolvedBySubstitutions (siteColours L₁) κ :=
    fun s s' hd => hκ s s' (Dual.mono siteColours_le_sitesUnion_left hd)
  have hA : ∀ o : R.Occurrence, ∃ τ : Nat → Term signature, ∀ o' : R.Occurrence,
      forestClass H₁ o' = forestClass H₁ o →
        ∀ w, Term.subst τ (principalSubst hMGU H₁ o'.val w) = κ o'.val w :=
    fun o => exists_factor_principalSubst hMGU H₁ hκ₁ o
  classical
  -- the factor at each star of the first stage
  let κ' : Nat → Nat → Term signature := fun k =>
    if h : ∃ o : R.Occurrence, classCode H₁ o = k then Classical.choose (hA (Classical.choose h))
    else Term.var
  have hκ' : ∀ (o : R.Occurrence) (w : Nat),
      Term.subst (κ' (classCode H₁ o)) (principalSubst hMGU H₁ o.val w) = κ o.val w := by
    intro o w
    have h : ∃ o' : R.Occurrence, classCode H₁ o' = classCode H₁ o := ⟨o, rfl⟩
    have hk : κ' (classCode H₁ o) = Classical.choose (hA (Classical.choose h)) := by
      simp only [κ']
      rw [dite_eq_left h]
    have hc : forestClass H₁ o = forestClass H₁ (Classical.choose h) :=
      RayInjectiveCorrectSaturatedDiagram.natCode_injective (Classical.choose_spec h).symm
    rw [hk]
    exact Classical.choose_spec (hA (Classical.choose h)) o hc w
  have hκs : ∀ (o : R.Occurrence) (t : Term signature),
      Term.subst (κ' (classCode H₁ o)) (Term.subst (principalSubst hMGU H₁ o.val) t) =
        Term.subst (κ o.val) t := fun o t => by
    rw [SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact hκ' o w
  -- the factors solve the links of the first stage for `L₂`
  have hsolves : ((contracted hMGU R (siteColours L₁)).mapRays g).LinksSolvedBySubstitutions
      (siteColours L₂) κ' := by
    refine linksSolvedBySubstitutions_of_refs fun c c' v v' hv hv' hd => ?_
    obtain ⟨y, hy, rfl⟩ := exists_of_firstStage_rayRef hMGU hv
    obtain ⟨y', hy', rfl⟩ := exists_of_firstStage_rayRef hMGU hv'
    obtain ⟨d, q, x, hk, -, hx, rfl, -⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H₁ hy
    obtain ⟨d', q', z, hk', -, hz, rfl, -⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H₁ hy'
    have hdR : Dual (siteColours L₂) x z := dual_of_firstStage hMGU hR H₁ hg hx hz hd
    have hocca : (R (freeRayRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
    have hoccb : (R (freeRayRef d' q').1).isSome := d'.onRaw.presentation.map.vertexDefined _
    let oa : R.Occurrence := ⟨_, hocca⟩
    let ob : R.Occurrence := ⟨_, hoccb⟩
    have hcoa : classCode H₁ oa = c.1 := by
      have : forestClass H₁ oa = d := (eq_forestClass H₁ (d := d) ⟨presentedDiagramOver d.onRaw,
        d.onRaw_class, (freePortAt d q).val.vertex, rfl⟩).symm
      unfold classCode
      rw [this]
      exact hk
    have hcob : classCode H₁ ob = c'.1 := by
      have : forestClass H₁ ob = d' := (eq_forestClass H₁ (d := d') ⟨presentedDiagramOver d'.onRaw,
        d'.onRaw_class, (freePortAt d' q').val.vertex, rfl⟩).symm
      unfold classCode
      rw [this]
      exact hk'
    have hxL := LocatedRay.subst_plain (hR _ _ _ hx)
      (plainTerm_principalSubst hMGU H₁ (freeRayRef d q).1)
    have hzL := LocatedRay.subst_plain (hR _ _ _ hz)
      (plainTerm_principalSubst hMGU H₁ (freeRayRef d' q').1)
    have hgx : g (Term.subst (principalSubst hMGU H₁ (freeRayRef d q).1) x) =
        Term.subst (principalSubst hMGU H₁ (freeRayRef d q).1) x :=
      hg.keeps _ hxL (hg.noColour _ hxL hd.1)
    have hgz : g (Term.subst (principalSubst hMGU H₁ (freeRayRef d' q').1) z) =
        Term.subst (principalSubst hMGU H₁ (freeRayRef d' q').1) z :=
      hg.keeps _ hzL (hg.noColour _ hzL hd.2.1)
    have hkey := linksSolvedBySubstitutions_refs hκ hx hz
      (Dual.mono siteColours_le_sitesUnion_right hdR)
    rw [hgx, hgz, underlying_subst_plain (plainTerm_principalSubst hMGU H₁ _),
      underlying_subst_plain (plainTerm_principalSubst hMGU H₁ _), ← hcoa, ← hcob,
      show (freeRayRef d q).1 = oa.val from rfl, show (freeRayRef d' q').1 = ob.val from rfl,
      hκs oa, hκs ob]
    exact hkey
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H₂ hsolves (firstStageOccurrence hMGU H₁ o₀)
  refine ⟨τ, fun o hcl w => ?_⟩
  have hc : forestClass H₂ (firstStageOccurrence hMGU H₁ o) =
      forestClass H₂ (firstStageOccurrence hMGU H₁ o₀) :=
    (secondStage_forestClass_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ o o₀).mpr hcl
  rw [compositeSubst_apply, SourceDualDescent.subst_subst,
    show (fun u => Term.subst τ (principalSubst hMGU H₂ (classCode H₁ o) u)) =
        κ' (classCode H₁ o) from
      funext fun u => hτ (firstStageOccurrence hMGU H₁ o) hc u]
  exact hκ' o w

include hMGU H₁ in
/-- **Every class of the second stage is the class of a star of `R`.** -/
theorem exists_star_of_secondStage_class
    (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂)) :
    ∃ o : R.Occurrence, forestClass H₂ (firstStageOccurrence hMGU H₁ o) = d₂ := by
  obtain ⟨p, rfl⟩ := exists_eq_forestClass H₂ d₂
  obtain ⟨o, ho⟩ := exists_classCode_of_firstStage hMGU H₁ p
  refine ⟨o, ?_⟩
  have : (firstStageOccurrence hMGU H₁ o :
      ((contracted hMGU R (siteColours L₁)).mapRays g).Occurrence) = p :=
    Subtype.ext ho
  rw [this]

/-- **The joined class of a class of the second stage.** -/
noncomputable def joinedClass
    (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂)) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours (sitesUnion L₁ L₂)) :=
  forestClass H₁₂ (Classical.choose (exists_star_of_secondStage_class hMGU H₁ H₂ d₂))

include hR hap hg in
theorem joinedClass_forestClass (o : R.Occurrence) :
    joinedClass hMGU H₁ H₁₂ H₂ (forestClass H₂ (firstStageOccurrence hMGU H₁ o)) =
      forestClass H₁₂ o := by
  unfold joinedClass
  exact (secondStage_forestClass_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ _ _).mp
    (Classical.choose_spec (exists_star_of_secondStage_class hMGU H₁ H₂
      (forestClass H₂ (firstStageOccurrence hMGU H₁ o))))

include hR hap hg in
theorem joinedClass_injective : Function.Injective (joinedClass hMGU H₁ H₁₂ H₂) := by
  intro d₂ d₂' h
  obtain ⟨o, rfl⟩ := exists_star_of_secondStage_class hMGU H₁ H₂ d₂
  obtain ⟨o', rfl⟩ := exists_star_of_secondStage_class hMGU H₁ H₂ d₂'
  rw [joinedClass_forestClass hMGU hR hap H₁ H₁₂ hg H₂,
    joinedClass_forestClass hMGU hR hap H₁ H₁₂ hg H₂] at h
  exact (secondStage_forestClass_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ _ _).mpr h

include hR hap hg in
theorem joinedClass_surjective
    (d₁₂ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R)
      (siteColours (sitesUnion L₁ L₂))) :
    ∃ d₂, joinedClass hMGU H₁ H₁₂ H₂ d₂ = d₁₂ := by
  obtain ⟨o, rfl⟩ := exists_eq_forestClass H₁₂ d₁₂
  exact ⟨_, joinedClass_forestClass hMGU hR hap H₁ H₁₂ hg H₂ o⟩

/-- **The classes of the second stage are the joined classes**, as a bijection. -/
noncomputable def secondStageClassBijection :
    IndexBijection
      (RayInjectiveCorrectSaturatedDiagram
        (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂))
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours (sitesUnion L₁ L₂))) :=
  IndexBijection.ofBijective (joinedClass hMGU H₁ H₁₂ H₂)
    (joinedClass_injective hMGU hR hap H₁ H₁₂ hg H₂)
    (joinedClass_surjective hMGU hR hap H₁ H₁₂ hg H₂)

/-! ## The free rays of the second stage, and its stars -/

/-- **Where a free ray of a class of the second stage comes from**: a free ray of `R` for
`L₁ ∪ L₂`, its star, and its place in the first stage. -/
structure SecondStageOrigin (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂))
    (q : Fin (freePortCount d₂)) where
  /-- The reference of the ray of `R`. -/
  ref : Nat × Nat
  /-- The ray of `R`. -/
  ray : Term signature
  /-- The star of the ray. -/
  star : R.Occurrence
  /-- The class of the star for `L₁`. -/
  firstClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁)
  /-- The place of the ray among the free rays of that class. -/
  firstPort : Fin (freePortCount firstClass)
  star_val : star.val = ref.1
  rayRef_ref : R.rayRef ref.1 ref.2 = some ray
  freeRayRef_firstPort : freeRayRef firstClass firstPort = ref
  freeRayRef_port : freeRayRef d₂ q = (firstClass.val.val.natCode, firstPort.val)
  forestClass_star : forestClass H₂ (firstStageOccurrence hMGU H₁ star) = d₂
  classCode_star : classCode H₁ star = (freeRayRef d₂ q).1
  rayRef_port : ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef (freeRayRef d₂ q).1
    (freeRayRef d₂ q).2 = some (g (Term.subst (principalSubst hMGU H₁ ref.1) ray))
  free : ∀ (b : Nat × Nat) (z : Term signature), R.rayRef b.1 b.2 = some z →
    ¬ Dual (siteColours (sitesUnion L₁ L₂)) ray z

include hR hap H₁₂ hg in
/-- **A free ray of a class of the second stage comes from a free ray of `R` for `L₁ ∪ L₂`**: its
star is the star of a class for `L₁`, and it is the principal instance, seen through `g`, of a ray
of `R` with no partner for `L₁ ∪ L₂`. -/
theorem nonempty_secondStageOrigin
    (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂))
    (q : Fin (freePortCount d₂)) : Nonempty (SecondStageOrigin hMGU H₁ H₂ d₂ q) := by
  have hv := rayRef_freeRayRef d₂ q
  obtain ⟨y, hy, hvy⟩ := exists_of_firstStage_rayRef hMGU hv
  obtain ⟨da, qa, x, hk, hp, hx, rfl, hfree⟩ := exists_freeRayRef_of_contracted_rayRef hMGU H₁ hy
  have hocc : (R (freeRayRef da qa).1).isSome := da.onRaw.presentation.map.vertexDefined _
  let o : R.Occurrence := ⟨(freeRayRef da qa).1, hocc⟩
  have hcl : forestClass H₁ o = da := (eq_forestClass H₁ (d := da) ⟨presentedDiagramOver da.onRaw,
    da.onRaw_class, (freePortAt da qa).val.vertex, rfl⟩).symm
  have hco : classCode H₁ o = (freeRayRef d₂ q).1 := by
    unfold classCode
    rw [hcl]
    exact hk
  have hv' : ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef (freeRayRef d₂ q).1
      (freeRayRef d₂ q).2 =
        some (g (Term.subst (principalSubst hMGU H₁ (freeRayRef da qa).1) x)) := by
    rw [hv, hvy]
  refine ⟨⟨freeRayRef da qa, x, o, da, qa, rfl, hx, rfl, Prod.ext hk.symm hp.symm, ?_, hco, hv',
    ?_⟩⟩
  · have h₂ : d₂ = forestClass H₂ ⟨(freeRayRef d₂ q).1, RawConstellation.isSome_of_rayRef hv⟩ :=
      eq_forestClass H₂ (d := d₂) ⟨presentedDiagramOver d₂.onRaw, d₂.onRaw_class,
        (freePortAt d₂ q).val.vertex, rfl⟩
    rw [h₂]
    congr 1
    exact Subtype.ext hco
  · intro b z hz hd
    rcases dual_or_of_sitesUnion (hR _ _ _ hx) (hR _ _ _ hz) hd with hd₁ | hd₂
    · exact hfree b z hz hd₁
    · exact not_dual_of_firstStage hMGU hR hap H₁ H₁₂ hg hx
        (fun c v hc => not_dual_freeRayRef d₂ q hv' hc) b hz hd₂

include hR hg in
/-- **A ray of `R` with no partner for `L₁ ∪ L₂` is a free ray of the second stage**, in the class
of the star it is contracted to. -/
theorem exists_secondStage_freePort {a : Nat × Nat} {x : Term signature}
    (hx : R.rayRef a.1 a.2 = some x)
    (hfree : ∀ (b : Nat × Nat) (z : Term signature), R.rayRef b.1 b.2 = some z →
      ¬ Dual (siteColours (sitesUnion L₁ L₂)) x z) :
    ∃ (da : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁))
      (qa : Fin (freePortCount da)), freeRayRef da qa = a ∧
      ∃ q : Fin (freePortCount (forestClass H₂ (firstStageOccurrence hMGU H₁
          ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩))),
        freeRayRef (forestClass H₂ (firstStageOccurrence hMGU H₁
            ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩)) q =
          (da.val.val.natCode, qa.val) := by
  obtain ⟨da, qa, hqa, hda, hya⟩ := contracted_rayRef_of_free hMGU H₁ hx fun b z hz hd =>
    hfree b z hz (Dual.mono siteColours_le_sitesUnion_left hd)
  refine ⟨da, qa, hqa, ?_⟩
  have hcode : da.val.val.natCode = classCode H₁ ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩ := by
    rw [hda]; rfl
  have hno : ∀ (c : Nat × Nat) (v : Term signature),
      ((contracted hMGU R (siteColours L₁)).mapRays g).rayRef c.1 c.2 = some v →
      ¬ Dual (siteColours L₂) (g (Term.subst (principalSubst hMGU H₁ a.1) x)) v := fun c v hc =>
    firstStage_not_dual hMGU hR H₁ hg hx (fun b z hz hd =>
      hfree b z hz (Dual.mono siteColours_le_sitesUnion_right hd)) hc
  have hv := firstStage_rayRef (g := g) hMGU (c := (da.val.val.natCode, qa.val)) hya
  have hd : (forestClass H₂ (firstStageOccurrence hMGU H₁
      ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩)).HasVertexAt da.val.val.natCode := by
    rw [hcode]
    exact forestClass_hasVertexAt H₂
      (firstStageOccurrence hMGU H₁ ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩)
  obtain ⟨q, hq⟩ :=
    exists_freeRayRef_of_hasVertexAt H₂ (a := (da.val.val.natCode, qa.val)) hv hd hno
  exact ⟨q, hq⟩

/-- The origin of a free ray of a class of the second stage, chosen. -/
noncomputable def secondStageOrigin (hR : Located L R) (hap : Apart L₁ L₂)
    (H₁ : SolvableForest R (siteColours L₁) N₁)
    (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N₂)
    (hg : UnselectedRayMap L g (siteColours L₂))
    (H₂ : SolvableForest ((contracted hMGU R (siteColours L₁)).mapRays g) (siteColours L₂) N₃)
    (d₂ : RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw ((contracted hMGU R (siteColours L₁)).mapRays g)) (siteColours L₂))
    (q : Fin (freePortCount d₂)) : SecondStageOrigin hMGU H₁ H₂ d₂ q :=
  Classical.choice (nonempty_secondStageOrigin hMGU hR hap H₁ H₁₂ hg H₂ d₂ q)

include hR hap H₁₂ hg in
/-- **The stars of corresponding classes are variants**: the star of a class of the second stage and
the star of its joined class in the joined contraction, with its rays seen through `g`. Their rays
are the instances of the same free rays of `R` under the composite and under the joined principal
substitution, each of them most general, so each star is an instance of the other
(`rawStar_variant_of_mutual_instances`). -/
theorem secondStage_star_variant (o₀ : R.Occurrence) :
    (contractedStar hMGU (forestClass H₂ (firstStageOccurrence hMGU H₁ o₀))).Variant
      (RawStar.mapRays g (contractedStar hMGU (forestClass H₁₂ o₀))) := by
  let d₂ := forestClass H₂ (firstStageOccurrence hMGU H₁ o₀)
  let d₁₂ := forestClass H₁₂ o₀
  let D : ∀ q : Fin (freePortCount d₂), SecondStageOrigin hMGU H₁ H₂ d₂ q := fun q =>
    secondStageOrigin hMGU hR hap H₁ H₁₂ hg H₂ d₂ q
  have hcl : ∀ q, forestClass H₁₂ (D q).star = d₁₂ := fun q =>
    (secondStage_forestClass_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ _ _).mp (D q).forestClass_star
  -- the bijection of the free rays
  have hF : ∀ q : Fin (freePortCount d₂),
      ∃ q' : Fin (freePortCount d₁₂), freeRayRef d₁₂ q' = (D q).ref := by
    intro q
    have hv : d₁₂.HasVertexAt (D q).ref.1 := by
      rw [← (D q).star_val, ← hcl q]
      exact forestClass_hasVertexAt H₁₂ (D q).star
    exact exists_freeRayRef_of_hasVertexAt H₁₂ (D q).rayRef_ref hv (D q).free
  let F : Fin (freePortCount d₂) → Fin (freePortCount d₁₂) := fun q => Classical.choose (hF q)
  have hFs : ∀ q, freeRayRef d₁₂ (F q) = (D q).ref := fun q => Classical.choose_spec (hF q)
  have hFinj : Function.Injective F := by
    intro q₁ q₂ h
    have ha : (D q₁).ref = (D q₂).ref := by rw [← hFs q₁, ← hFs q₂, h]
    have e := freeRayRef_inj H₁
      ((D q₁).freeRayRef_firstPort.trans (ha.trans (D q₂).freeRayRef_firstPort.symm))
    have e' : freeRayRef d₂ q₁ = freeRayRef d₂ q₂ := by
      rw [(D q₁).freeRayRef_port, (D q₂).freeRayRef_port]
      exact Prod.ext (congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) _ =>
        d.val.val.natCode) e.1) e.2
    exact Fin.ext (freeRayRef_inj H₂ e').2
  have hFsurj : ∀ q' : Fin (freePortCount d₁₂), ∃ q, F q = q' := by
    intro q'
    have hx := rayRef_freeRayRef d₁₂ q'
    have hfree : ∀ (b : Nat × Nat) (z : Term signature), R.rayRef b.1 b.2 = some z →
        ¬ Dual (siteColours (sitesUnion L₁ L₂))
          ((presentedDiagramOver d₁₂.onRaw).freeRayValue (freePortAt d₁₂ q')) z :=
      fun b z hz => not_dual_freeRayRef d₁₂ q' hx hz
    have hocc : (R (freeRayRef d₁₂ q').1).isSome := d₁₂.onRaw.presentation.map.vertexDefined _
    let oa : R.Occurrence := ⟨(freeRayRef d₁₂ q').1, hocc⟩
    have hcloa : forestClass H₁₂ oa = d₁₂ :=
      (eq_forestClass H₁₂ (d := d₁₂) ⟨presentedDiagramOver d₁₂.onRaw, d₁₂.onRaw_class,
        (freePortAt d₁₂ q').val.vertex, rfl⟩).symm
    have hd₂ : forestClass H₂ (firstStageOccurrence hMGU H₁ oa) = d₂ :=
      (secondStage_forestClass_eq_iff hMGU hR hap H₁ H₁₂ hg H₂ _ _).mpr hcloa
    obtain ⟨da, qa, hqa, hex⟩ := exists_secondStage_freePort hMGU hR H₁ hg H₂ hx hfree
    obtain ⟨q, hq⟩ : ∃ q : Fin (freePortCount d₂),
        freeRayRef d₂ q = (da.val.val.natCode, qa.val) := hd₂ ▸ hex
    refine ⟨q, ?_⟩
    have hp := (D q).freeRayRef_port
    rw [hq] at hp
    simp only [Prod.mk.injEq] at hp
    have hda : da = (D q).firstClass := RayInjectiveCorrectSaturatedDiagram.natCode_injective hp.1
    subst hda
    have hqa' : qa = (D q).firstPort := Fin.ext hp.2
    subst hqa'
    have ha : (D q).ref = freeRayRef d₁₂ q' := (D q).freeRayRef_firstPort.symm.trans hqa
    exact Fin.ext (freeRayRef_inj H₁₂ ((hFs q).trans ha)).2
  let π : IndexBijection (Fin (freePortCount d₂)) (Fin (freePortCount d₁₂)) :=
    IndexBijection.ofBijective F hFinj hFsurj
  let A : Fin (freePortCount d₂) → Term signature := fun q =>
    Term.subst (compositeSubst hMGU H₁ H₂ (D q).star.val) (D q).ray
  let B : Fin (freePortCount d₁₂) → Term signature := fun q' => (contractedStar hMGU d₁₂).2 q'
  -- the rays of the second stage's star are the composite instances, seen through `g`
  have hA : ∀ q, (contractedStar hMGU d₂).2 q = g (A q) := by
    intro q
    rw [contractedStar_freeRayRef hMGU H₂ d₂ q (D q).rayRef_port]
    have hloc := LocatedRay.subst_plain (hR _ _ _ (D q).rayRef_ref)
      (plainTerm_principalSubst hMGU H₁ (D q).ref.1)
    rw [← hg.subst _ (plainTerm_principalSubst hMGU H₂ _) _ hloc, ← (D q).classCode_star,
      ← (D q).star_val, ← subst_compositeSubst]
  -- the rays of the joined star are the joined principal instances
  have hB : ∀ q, B (F q) = Term.subst (principalSubst hMGU H₁₂ (D q).star.val) (D q).ray := by
    intro q
    have hx : R.rayRef (freeRayRef d₁₂ (F q)).1 (freeRayRef d₁₂ (F q)).2 = some (D q).ray := by
      rw [hFs q]
      exact (D q).rayRef_ref
    show (contractedStar hMGU d₁₂).2 (F q) = _
    rw [contractedStar_freeRayRef hMGU H₁₂ d₁₂ (F q) hx, hFs q, ← (D q).star_val]
  obtain ⟨τ₁, hτ₁⟩ := exists_factor_principalSubst hMGU H₁₂
    (compositeSubst_solves hMGU hR hap H₁ H₁₂ hg H₂) o₀
  obtain ⟨τ₂, hτ₂⟩ := exists_factor_compositeSubst hMGU hR hap H₁ H₁₂ hg H₂
    (principalSubst_linksSolved hMGU H₁₂) o₀
  have h : ∀ q, Term.subst τ₂ (A q) = B (π.forward q) := by
    intro q
    show Term.subst τ₂ (A q) = B (F q)
    rw [hB q, SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact hτ₂ (D q).star (hcl q) w
  have h' : ∀ q', Term.subst τ₁ (B q') = A (π.backward q') := by
    intro q'
    obtain ⟨q, rfl⟩ := hFsurj q'
    rw [show π.backward (F q) = q from π.leftInv q, hB q, SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact hτ₁ (D q).star (hcl q) w
  obtain ⟨π', ρ, hρ⟩ := rawStar_variant_of_mutual_instances π h h'
  have hstar : contractedStar hMGU d₂ =
      (⟨freePortCount d₂, fun q => g (A q)⟩ : RawStar signature) :=
    congrArg (Sigma.mk (freePortCount d₂)) (funext hA)
  show (contractedStar hMGU d₂).Variant (RawStar.mapRays g (contractedStar hMGU d₁₂))
  rw [hstar]
  refine ⟨π', ρ, fun i => ?_⟩
  show Term.rename ρ.forward (g (A i)) = g (B (π'.forward i))
  rw [hg.rename, hρ i]

include hR hap H₁ H₁₂ hg H₂ in
/-- **Contraction in two stages, with the rays mapped in between.** Let `R` be a solvable forest for
the colours of `L₁` and for those of `L₁ ∪ L₂`, and let the first stage (`R` contracted for `L₁`,
with its rays mapped by a map that keeps those of `L₂`) be one for the colours of `L₂`. Then
contracting the first stage for `L₂` is, up to the choice of presentation, contracting `R` for
`L₁ ∪ L₂` and mapping the rays: the classes correspond (`secondStageClassBijection`) and the stars
of corresponding classes are variants (`secondStage_star_variant`). -/
theorem contracted_firstStage_equiv :
    (contracted hMGU ((contracted hMGU R (siteColours L₁)).mapRays g)
        (siteColours L₂)).PresentationEquivalent
      ((contracted hMGU R (siteColours (sitesUnion L₁ L₂))).mapRays g) := by
  rw [show (contracted hMGU R (siteColours (sitesUnion L₁ L₂))).mapRays g =
    RawConstellation.ofFamily
      (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R)
        (siteColours (sitesUnion L₁ L₂)) => d.val.val.natCode)
      (fun d => RawStar.mapRays g (contractedStar hMGU d)) from mapRays_ofFamily g]
  refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (secondStageClassBijection hMGU hR hap H₁ H₁₂ hg H₂) fun d₂ => ?_⟩
  obtain ⟨o₀, rfl⟩ := exists_star_of_secondStage_class hMGU H₁ H₂ d₂
  rw [show (secondStageClassBijection hMGU hR hap H₁ H₁₂ hg H₂).forward
    (forestClass H₂ (firstStageOccurrence hMGU H₁ o₀)) = forestClass H₁₂ o₀ from
    joinedClass_forestClass hMGU hR hap H₁ H₁₂ hg H₂ o₀]
  exact secondStage_star_variant hMGU hR hap H₁ H₁₂ hg H₂ o₀

end SecondStage

/-! ## Freezing in stages -/

section FreezeStages

variable {L₁ L₂ : StableSite → Prop}

/-- **Freezing at `L₁` and then at `L₁ ∪ L₂` is freezing at `L₁ ∪ L₂`**, ray by ray. -/
theorem freezeRay_sitesUnion_freezeRay (t : Term signature) :
    freezeRay (sitesUnion L₁ L₂) (freezeRay L₁ t) = freezeRay (sitesUnion L₁ L₂) t := by
  by_cases h : HasSelectedColour (siteColours L₁) t
  · have hno : ¬ HasSelectedColour (siteColours (sitesUnion L₁ L₂)) (freezeRay L₁ t) :=
      not_hasSelectedColour_freezeRay h
    rw [freezeRay_of_not_selected hno, freezeRay_of_selected h,
      freezeRay_of_selected (HasSelectedColour.mono siteColours_le_sitesUnion_left h)]
  · rw [freezeRay_of_not_selected h]

/-- **Freezing at `L₁` and then at `L₁ ∪ L₂` is freezing at `L₁ ∪ L₂`.** -/
theorem freeze_sitesUnion_freeze (Ψ : RawConstellation signature) :
    freeze (sitesUnion L₁ L₂) (freeze L₁ Ψ) = freeze (sitesUnion L₁ L₂) Ψ := by
  funext i
  unfold freeze RawConstellation.mapRays
  cases Ψ i with
  | none => rfl
  | some s =>
      show some (RawStar.mapRays _ (RawStar.mapRays _ s)) = some (RawStar.mapRays _ s)
      obtain ⟨n, f⟩ := s
      show (some ⟨n, fun k => freezeRay (sitesUnion L₁ L₂) (freezeRay L₁ (f k))⟩ :
        Option (RawStar signature)) = some ⟨n, fun k => freezeRay (sitesUnion L₁ L₂) (f k)⟩
      congr 2
      funext k
      exact freezeRay_sitesUnion_freezeRay (f k)

end FreezeStages

/-! ## Contraction in stages -/

section Stages

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L' L₁ L₂ : StableSite → Prop} {R u : RawConstellation signature}

/-- **Contraction in stages, for solvable forests**: let `R` be located and a solvable forest for
the colours of `L₁` and for those of `L₁ ∪ L₂`, with `L₁` and `L₂` apart, and let its contraction
for `L₁` be a solvable forest for the colours of `L₂`. Then contracting for `L₁` and then for `L₂`
is, up to the choice of presentation, contracting for `L₁ ∪ L₂`. -/
theorem contracted_stages (hR : Located L R) (hap : Apart L₁ L₂) {N₁ N₂ N₃ : Nat}
    (H₁ : SolvableForest R (siteColours L₁) N₁)
    (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N₂)
    (H₂ : SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) N₃) :
    (contracted hMGU (contracted hMGU R (siteColours L₁)) (siteColours L₂)).PresentationEquivalent
      (contracted hMGU R (siteColours (sitesUnion L₁ L₂))) := by
  have hid : ∀ Ψ : RawConstellation signature, Ψ.mapRays id = Ψ := fun Ψ =>
    RawConstellation.mapRays_eq_self fun _ => rfl
  have H₂' : SolvableForest ((contracted hMGU R (siteColours L₁)).mapRays id) (siteColours L₂)
      N₃ := by
    rw [hid]; exact H₂
  have h := contracted_firstStage_equiv hMGU hR hap H₁ H₁₂
    (unselectedRayMap_id (L := L) (B := siteColours L₂)) H₂'
  rw [hid, hid] at h
  exact h

/-- **Contraction in stages, frozen in between**: the same with the sites of `L₁` frozen after the
first stage; the result is the joined contraction with the sites of `L₁` frozen. -/
theorem contracted_stages_frozen (hR : Located L R) (hap : Apart L₁ L₂) {N₁ N₂ N₃ : Nat}
    (H₁ : SolvableForest R (siteColours L₁) N₁)
    (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N₂)
    (H₂ : SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) N₃) :
    (contracted hMGU (freeze L₁ (contracted hMGU R (siteColours L₁)))
        (siteColours L₂)).PresentationEquivalent
      (freeze L₁ (contracted hMGU R (siteColours (sitesUnion L₁ L₂)))) :=
  contracted_firstStage_equiv hMGU hR hap H₁ H₁₂ (unselectedRayMap_freezeRay hap)
    (SolvableForest.mapRays (contracted_located hMGU hR) (unselectedRayMap_freezeRay hap) H₂)

/-- **Contraction in stages, with both site sets frozen at the end.** -/
theorem contracted_stages_frozen_both (hR : Located L R) (hap : Apart L₁ L₂) {N₁ N₂ N₃ : Nat}
    (H₁ : SolvableForest R (siteColours L₁) N₁)
    (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N₂)
    (H₂ : SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) N₃) :
    (freeze (sitesUnion L₁ L₂) (contracted hMGU (freeze L₁ (contracted hMGU R (siteColours L₁)))
        (siteColours L₂))).PresentationEquivalent
      (freeze (sitesUnion L₁ L₂) (contracted hMGU R (siteColours (sitesUnion L₁ L₂)))) := by
  obtain ⟨e⟩ := contracted_stages_frozen hMGU hR hap H₁ H₁₂ H₂
  have e' := freeze_presentationEquiv (sitesUnion L₁ L₂) e
  rw [freeze_sitesUnion_freeze] at e'
  exact ⟨e'⟩

/-- **The three forests of a one-class tree**: if `R ⊎ u` has at most one partner per ray, no cycle,
every star reaching every star, and exactly one class for `selectStable`, `R` and `u` are located,
and `u` has no ray at the sites of `L₁`, then `R` is a solvable forest for the colours of `L₁` and
for those of `L₁ ∪ L₂`, and its contraction for `L₁` is one for the colours of `L₂`. -/
theorem exists_forests_of_tree (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (R.disjointUnion u).SingleClass selectStable) :
    (∃ N, SolvableForest R (siteColours L₁) N) ∧
      (∃ N, SolvableForest R (siteColours (sitesUnion L₁ L₂)) N) ∧
      ∃ N, SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) N := by
  obtain ⟨N, hN⟩ := supportBelow_of_singleClass hone hsc hconn
  obtain ⟨κ, hκ⟩ := hone.exists_linksSolvedBySubstitutions_of_singleClass hN hacyc hsc hconn
  obtain ⟨hGone, hGacyc, hGconn, -, hGsc⟩ :=
    preservation_contracted hMGU hR hu hu₁ hone hacyc hconn hsc
  obtain ⟨M, hM⟩ := supportBelow_of_singleClass hGone hGsc hGconn
  obtain ⟨κG, hκG⟩ := hGone.exists_linksSolvedBySubstitutions_of_singleClass hM hGacyc hGsc hGconn
  exact ⟨⟨N, solvableForest_of_tree hN hone hacyc hκ⟩,
    ⟨N, solvableForest_of_tree hN hone hacyc hκ⟩, ⟨M, solvableForest_of_tree hM hGone hGacyc hκG⟩⟩

/-- **Contraction in stages, on one-class trees.** Let `R ⊎ u` have at most one partner per ray, no
cycle, every star reaching every star, and exactly one class for `selectStable`, with `R` and `u`
located, `L₁` and `L₂` apart, and `u` without rays at the sites of `L₁`. Then contracting `R` for
`L₁` and then for `L₂` is, up to the choice of presentation, contracting it for `L₁ ∪ L₂`. -/
theorem contracted_stages_of_tree (hR : Located L R) (hu : Located L' u) (hap : Apart L₁ L₂)
    (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (R.disjointUnion u).SingleClass selectStable) :
    (contracted hMGU (contracted hMGU R (siteColours L₁)) (siteColours L₂)).PresentationEquivalent
      (contracted hMGU R (siteColours (sitesUnion L₁ L₂))) := by
  obtain ⟨⟨_, H₁⟩, ⟨_, H₁₂⟩, ⟨_, H₂⟩⟩ := exists_forests_of_tree hMGU hR hu hu₁ hone hacyc hconn hsc
  exact contracted_stages hMGU hR hap H₁ H₁₂ H₂

/-- **Contraction in stages, on one-class trees, frozen in between**: with the sites of `L₁` frozen
after the first stage, the result is the joined contraction with the sites of `L₁` frozen; and with
both site sets frozen at the end, the results agree too. -/
theorem contracted_stages_frozen_of_tree (hR : Located L R) (hu : Located L' u)
    (hap : Apart L₁ L₂) (hu₁ : u.NoSelectedRay (siteColours L₁))
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (R.disjointUnion u).SingleClass selectStable) :
    (contracted hMGU (freeze L₁ (contracted hMGU R (siteColours L₁)))
        (siteColours L₂)).PresentationEquivalent
      (freeze L₁ (contracted hMGU R (siteColours (sitesUnion L₁ L₂)))) ∧
    (freeze (sitesUnion L₁ L₂) (contracted hMGU (freeze L₁ (contracted hMGU R (siteColours L₁)))
        (siteColours L₂))).PresentationEquivalent
      (freeze (sitesUnion L₁ L₂) (contracted hMGU R (siteColours (sitesUnion L₁ L₂)))) := by
  obtain ⟨⟨_, H₁⟩, ⟨_, H₁₂⟩, ⟨_, H₂⟩⟩ := exists_forests_of_tree hMGU hR hu hu₁ hone hacyc hconn hsc
  exact ⟨contracted_stages_frozen hMGU hR hap H₁ H₁₂ H₂,
    contracted_stages_frozen_both hMGU hR hap H₁ H₁₂ H₂⟩

end Stages

end TranscendentalSyntax.MLL.LocalisedStellar
