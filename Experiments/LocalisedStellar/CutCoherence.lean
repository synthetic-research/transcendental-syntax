import Experiments.LocalisedStellar.ContractionLocality
import Experiments.LocalisedStellar.ContractionStages

/-!
# The localised stellar model: coherence of two frozen cuts

Two frozen cuts, one after the other in either order, are one frozen contraction at both interfaces,
up to presentation, when the three constellations side by side are a solvable forest, in the
localised stellar model ((V0) in #58, C3), under the library's assumption on unification (`hMGU`).
Like the rest of the model, this is an experimental alternative in the blueprint's sense (role X),
not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *The forest of the second stage* (`exists_secondStage_forest`): if `R` is located and a solvable
  forest for the colours of `L₁ ∪ L₂`, with `L₁` and `L₂` apart, its contraction for `L₁` is a
  solvable forest for the colours of `L₂`. So, of the three forests that contraction in stages asks
  for (`contracted_stages`, `LocalisedStellar.ContractionStages`), the joined one gives the two
  others, the first by `SolvableForest.mono`.
- *Frozen contractions in turn* (`frozenContraction_stages`): for `R` located and a solvable forest
  for the colours of `L₁ ∪ L₂`, contracting and freezing at `L₁` and then at `L₂` is contracting and
  freezing at `L₁ ∪ L₂`, up to presentation. The interfaces need not be apart.
- *Two cuts* (`two_cuts_of_forest`, and on one-class trees `two_cuts_of_tree`). With
  `R = (Φ ⊎ Ψ) ⊎ Ω` located, `Φ` without rays at `L_B` and `Ω` without rays at `L_A`:
  ```lean
  theorem two_cuts_of_forest
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (hR : Located L ((Φ.disjointUnion Ψ).disjointUnion Ω))
      (hΦ : Φ.NoSelectedRay (siteColours LB)) (hΩ : Ω.NoSelectedRay (siteColours LA))
      (H : SolvableForest ((Φ.disjointUnion Ψ).disjointUnion Ω)
        (siteColours (sitesUnion LA LB)) N) :
      (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
          (frozenContraction hMGU (sitesUnion LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
        (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)).PresentationEquivalent
          (frozenContraction hMGU (sitesUnion LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
        (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
          (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω))
  ```
  Each half asks only for the hypothesis on the constellation that its first cut leaves out
  (`frozenCut_left`, `frozenCut_right`). On trees, `R ⊎ u` is to be a one-class tree, for some `u`
  of which nothing else is asked; `R` itself is not asked to be connected.

**What is preserved.** The presentation, frozen rays included, up to one permutation of the
variables of each star. A frozen ray of the first cut is plain, so the second cut neither links nor
freezes it. It is not preserved as a term: the principal substitution of its star can instantiate it
(the probe's `plain_ray_carried` and its examples, not promoted here).

**The proof** (#58 issuecomment-7130001595, its C7b). By locality, the first cut, beside the
constellation that it leaves out, is the frozen contraction of `R` at the first interface
(`frozenContraction_disjointUnion_right`). By contraction in stages, contracting it at the second
interface is contracting `R` at both, and freezing twice is freezing at both. The forest of the
second stage: the main library's `Contraction` carries acyclicity from the links of `R` for
`L₁ ∪ L₂` to the links for `L₂` of its free-ray presentation (`stageContraction`, whose links lift
and whose classes are connected), of which the contracted constellation has at most the links; and a
solution of the joined links factors through the principal solutions of the first stage, with
factors that solve the links of the second (`exists_linksSolved_contracted`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the contraction of solvable forests, under `hMGU`, and the dependency graph.
- Item 2 [H4]: located rays and their links.
Items 3–10 are not used: the statements are about located constellations, with no behaviour.

**What is not claimed.** That the forest, or the tree, exists: it is a hypothesis, which
`LocalisedStellar.TwoCuts` discharges for members. That the hypotheses of acyclicity and of at most
one partner are needed. That the result is a member of a behaviour.

**Changes from the research proofs.** The statements are those of the probe, with `two_cuts_of_tree`
asking for a `OneClassTree` where the probe lists its four conditions, and with these names:
`stageContraction`, `stageContraction_lifts`, `stageContraction_connected` and
`atMostOnePartner_stage` (its `stage_contraction`, `stage_lifts`, `stage_connected` and
`stage_atMostOnePartner`), `exists_linksSolved_contracted` (`stage_solvable`),
`freeRayExecution_linkedRefs_of_contracted` (`stage_linkedRefs`), `exists_secondStage_forest`
(`exists_second_forest`) and `internallyJoined_sitesUnion` (`internallyJoined_of_linkReach`). Its
`exists_joined_forest_of_tree` is `solvableForest_of_oneClassTree`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

**Not here.** The results that bound these, in `LocalisedStellar.ContractionCounterexamples`: joint
solvability cannot be dropped (`solvability_needed`), nor, in `frozenCut_left`, can the hypothesis
on the rays of `Ω` (`left_needs_noSelectedRay`). The probe's statements on trees of cuts
(`CutTree`), on two cuts each through a wiring of its own, with their executed forms, and with no
link across in place of no ray, are not promoted. Statements of the research probe
`Probe/FrozenCutCoherence.lean` (branch `research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Solvable forests for smaller selections -/

section Forests

variable {σ : Signature} {R : RawConstellation σ} {B B' : Bool → Nat → Prop} {N : Nat}

/-- **A solvable forest is one for every smaller selection.** -/
theorem SolvableForest.mono (hB : ∀ p f, B p f → B' p f) (H : SolvableForest R B' N) :
    SolvableForest R B N := by
  obtain ⟨κ, hκ⟩ := H.solvable
  exact ⟨H.support, RawConstellation.AtMostOnePartner.mono hB H.partner, H.acyclic.mono hB, κ,
    fun s s' hd => hκ s s' (Dual.mono hB hd)⟩

end Forests

/-! ## The forest of the second stage, from the joined one -/

section SecondForest

variable {L L₁ L₂ : StableSite → Prop} {R : RawConstellation signature} {N : Nat}

/-- **Reach for `L₁` is internal joining**, among the links of `L₁ ∪ L₂`. -/
theorem internallyJoined_sitesUnion {i j : Nat} (h : R.LinkReach (siteColours L₁) i j) :
    InternallyJoined R (siteColours (sitesUnion L₁ L₂)) (siteColours L₁) i j := by
  induction h with
  | refl => exact .refl _
  | @tail j k _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      exact ih.trans (.single ⟨(j, r.index.val), (k, s.index.val), r.value, s.value, rfl, rfl,
        r.rayRef_eq, s.rayRef_eq, Dual.mono siteColours_le_sitesUnion_left hd, hd.1⟩)

/-- **`R` contracts, along its links for `L₁`, to its free-ray presentation there**, with its links
for `L₁ ∪ L₂` going to links for `L₂`. -/
theorem stageContraction (hR : Located L R) (H₁ : SolvableForest R (siteColours L₁) N) :
    Contraction R (siteColours (sitesUnion L₁ L₂)) (siteColours L₁)
      (R.freeRayExecution (siteColours L₁)) (siteColours L₂) (classRef R (siteColours L₁))
      (fun a => classIndex H₁ a.1) where
  closed a b v w ha hb hd hv := siteColours_closed (hR _ _ _ ha) (hR _ _ _ hb)
    (Dual.mono (siteColours_le_selectStable _) hd) hv
  internal_acyclic := H₁.acyclic
  link a b v w ha hb hd hvI := by
    have hd₂ := (dual_or_of_sitesUnion (hR _ _ _ ha) (hR _ _ _ hb) hd).resolve_left
      fun h => hvI h.1
    have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
      hvI (siteColours_closed (hR _ _ _ hb) (hR _ _ _ ha)
        (Dual.mono (siteColours_le_selectStable _) hd.symm) hw)
    exact ⟨v, w, (classRef_of_free H₁ ha fun _ _ _ h => hvI h.1).2,
      (classRef_of_free H₁ hb fun _ _ _ h => hwI h.1).2, hd₂⟩
  star a v ha _ hvI := (classRef_of_free H₁ ha fun _ _ _ h => hvI h.1).1
  same a b v w _ _ _ _ hab := by
    show classIndex H₁ a.1 = classIndex H₁ b.1
    rw [hab]
  inside a b v w ha hb hd hv := by
    have hw := siteColours_closed (hR _ _ _ ha) (hR _ _ _ hb)
      (Dual.mono (siteColours_le_selectStable _) hd) hv
    have hcl := (forestClass_eq_iff H₁ ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩
      ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩).mpr
        (RawConstellation.LinkReach.single
          (RawConstellation.linked_of_rayRef ha hb ⟨hv, hw, hd.2.2⟩))
    show classIndex H₁ a.1 = classIndex H₁ b.1
    rw [classIndex_eq H₁ ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩,
      classIndex_eq H₁ ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩, hcl]
  inj a b a₀ b₀ v w v₀ w₀ ha hb _ _ _ _ hvI hwI heq := by
    obtain ⟨q, hq⟩ := exists_freeRayRef H₁ ha fun _ _ _ hd => hvI hd.1
    obtain ⟨q', hq'⟩ := exists_freeRayRef H₁ hb fun _ _ _ hd => hwI hd.1
    rw [← hq, ← hq', classRef_freeRayRef H₁, classRef_freeRayRef H₁] at heq
    simp only [Prod.mk.injEq] at heq
    have ed := RayInjectiveCorrectSaturatedDiagram.natCode_injective heq.1
    generalize hda : forestClass H₁ ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩ = da at q hq ed heq
    generalize hdb : forestClass H₁ ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩ = db
      at q' hq' ed heq
    subst ed
    have eq : q = q' := Fin.ext heq.2
    subst eq
    exact hq.symm.trans hq'

/-- **Every link for `L₂` of the free-ray presentation lifts** to a link of `R`, which is not one
for `L₁`, when `L₁` and `L₂` are apart. -/
theorem stageContraction_lifts (hR : Located L R) (hap : Apart L₁ L₂)
    (H₁ : SolvableForest R (siteColours L₁) N) :
    Contraction.Lifts R (siteColours (sitesUnion L₁ L₂)) (siteColours L₁)
      (R.freeRayExecution (siteColours L₁)) (siteColours L₂) (classRef R (siteColours L₁)) := by
  intro a' b' v' w' ha' hb' hd'
  obtain ⟨d, q, hk, hp, rfl⟩ := freeRayExecution_rayRef_iff.mp ha'
  obtain ⟨d', q', hk', hp', rfl⟩ := freeRayExecution_rayRef_iff.mp hb'
  have hx := rayRef_freeRayRef d q
  have hy := rayRef_freeRayRef d' q'
  have hd := Dual.mono (siteColours_le_sitesUnion_right (L₁ := L₁)) hd'
  refine ⟨freeRayRef d q, freeRayRef d' q', _, _, hx, hy, hd, fun h₁ => ?_, ?_, ?_⟩
  · exact not_dual_of_apart hap (hR _ _ _ hx) hd'.1 ⟨h₁, siteColours_closed (hR _ _ _ hx)
      (hR _ _ _ hy) (Dual.mono (siteColours_le_selectStable _) hd) h₁, hd'.2.2⟩
  · rw [classRef_freeRayRef H₁]
    exact Prod.ext hk hp
  · rw [classRef_freeRayRef H₁]
    exact Prod.ext hk' hp'

/-- **Each class of `L₁` is connected** by internal links. -/
theorem stageContraction_connected (H₁ : SolvableForest R (siteColours L₁) N) :
    Contraction.Connected R (siteColours (sitesUnion L₁ L₂)) (siteColours L₁)
      (fun a => classIndex H₁ a.1) := by
  intro a b v w ha hb _ _ _ _ hc
  have hc' : classIndex H₁ a.1 = classIndex H₁ b.1 := hc
  rw [classIndex_eq H₁ ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩,
    classIndex_eq H₁ ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩] at hc'
  exact internallyJoined_sitesUnion ((forestClass_eq_iff H₁ _ _).mp
    (RayInjectiveCorrectSaturatedDiagram.natCode_injective hc'))

/-- **The free-ray presentation has at most one partner per ray for `L₂`**: two partners lift to two
partners of one ray of `R`. -/
theorem atMostOnePartner_stage (hR : Located L R) (hap : Apart L₁ L₂)
    (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N) :
    (R.freeRayExecution (siteColours L₁)).AtMostOnePartner (siteColours L₂) := by
  have H₁ : SolvableForest R (siteColours L₁) N :=
    SolvableForest.mono siteColours_le_sitesUnion_left H₁₂
  have C := stageContraction (L₂ := L₂) hR H₁
  have hl := stageContraction_lifts hR hap H₁
  have h : R.AtMostOnePartner (siteColours (sitesUnion L₁ L₂)) := H₁₂.partner
  rw [RawConstellation.atMostOnePartner_iff_refs] at h ⊢
  intro a b c v w w' ha hb hc hd hd'
  obtain ⟨a₁, b₁, v₁, w₁, ha₁, hb₁, hd₁, hI₁, hfa₁, hfb₁⟩ := hl _ _ _ _ ha hb hd
  obtain ⟨a₂, c₂, v₂, w₂, ha₂, hc₂, hd₂, hI₂, hfa₂, hfc₂⟩ := hl _ _ _ _ ha hc hd'
  have e : a₁ = a₂ := C.inj a₁ a₂ b₁ c₂ v₁ v₂ w₁ w₂ ha₁ ha₂ hb₁ hc₂ hd₁ hd₂ hI₁ hI₂
    (hfa₁.trans hfa₂.symm)
  subst e
  have ev : v₂ = v₁ := Option.some.inj (ha₂.symm.trans ha₁)
  subst ev
  rw [← hfb₁, ← hfc₂, h a₁ b₁ c₂ v₂ w₁ w₂ ha₁ hb₁ hc₂ hd₁ hd₂]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every link of the contracted constellation is one of the free-ray presentation**, at the same
references: instances that unify have originals that unify. -/
theorem freeRayExecution_linkedRefs_of_contracted {B S : Bool → Nat → Prop} {a b : Nat × Nat}
    (h : (contracted hMGU R B).LinkedRefs S a b) : (R.freeRayExecution B).LinkedRefs S a b := by
  obtain ⟨y, y', ha, hb, hd⟩ := h
  obtain ⟨x, α, hα, hx, rfl⟩ := freeRayExecution_rayRef_of_contracted hMGU ha
  obtain ⟨z, β, hβ, hz, rfl⟩ := freeRayExecution_rayRef_of_contracted hMGU hb
  exact ⟨x, z, hx, hz, dual_of_subst_plain hα hβ hd⟩

/-- **A solution of the joined links gives one of the second stage's**: it factors through the
principal solution of each class of `L₁`, and the factors solve the links of the instances. -/
theorem exists_linksSolved_contracted
    (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N) :
    ∃ κ : Nat → Nat → Term signature,
      (contracted hMGU R (siteColours L₁)).LinksSolvedBySubstitutions (siteColours L₂) κ := by
  obtain ⟨κ, hκ⟩ := H₁₂.solvable
  have hκ₁ : R.LinksSolvedBySubstitutions (siteColours L₁) κ :=
    fun s s' hd => hκ s s' (Dual.mono siteColours_le_sitesUnion_left hd)
  let τ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁) →
      Nat → Term signature := fun d => Classical.choose (exists_factor_vertexSubst hMGU d hκ₁)
  have hτ : ∀ d v x, Term.subst (τ d) (vertexSubst hMGU d v x) =
      κ (d.onRaw.presentation.map.vertex v) x :=
    fun d => Classical.choose_spec (exists_factor_vertexSubst hMGU d hκ₁)
  classical
  let κ' : Nat → Nat → Term signature := fun k =>
    if h : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
        d.val.val.natCode = k then τ (Classical.choose h) else Term.var
  have hκ' : ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
      κ' d.val.val.natCode = τ d := by
    intro d
    have hex : ∃ d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
        d'.val.val.natCode = d.val.val.natCode := ⟨d, rfl⟩
    simp only [κ']
    rw [dite_eq_left hex]
    congr 1
    exact RayInjectiveCorrectSaturatedDiagram.natCode_injective (Classical.choose_spec hex)
  have hfac : ∀ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁))
      (v : Fin d.onRaw.presentation.graph.vertexCount) (x : Term signature),
      Term.subst (τ d) (Term.underlying (Term.subst (vertexSubst hMGU d v) x)) =
        Term.subst (κ (d.onRaw.presentation.map.vertex v)) (Term.underlying x) := by
    intro d v x
    rw [underlying_subst_plain (plainTerm_vertexSubst hMGU d v), SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact hτ d v w
  refine ⟨κ', linksSolvedBySubstitutions_of_refs fun c c' y y' hy hy' hd => ?_⟩
  obtain ⟨d, q, hk, -, rfl⟩ := (contracted_rayRef_iff hMGU).mp hy
  obtain ⟨d', q', hk', -, rfl⟩ := (contracted_rayRef_iff hMGU).mp hy'
  have hdR := dual_of_subst_plain (plainTerm_vertexSubst hMGU d _)
    (plainTerm_vertexSubst hMGU d' _) hd
  rw [← hk, ← hk', hκ', hκ']
  exact (hfac d _ _).trans ((linksSolvedBySubstitutions_refs hκ (rayRef_freeRayRef d q)
    (rayRef_freeRayRef d' q') (Dual.mono siteColours_le_sitesUnion_right hdR)).trans
      (hfac d' _ _).symm)

/-- **The forest of the second stage, from the joined one.** If `R` is located and a solvable forest
for the colours of `L₁ ∪ L₂`, with `L₁` and `L₂` apart, then its contraction for `L₁` is a solvable
forest for the colours of `L₂`. So it is not a separate hypothesis of contraction in stages. -/
theorem exists_secondStage_forest (hR : Located L R) (hap : Apart L₁ L₂)
    (H₁₂ : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N) :
    ∃ M, SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) M := by
  have H₁ : SolvableForest R (siteColours L₁) N :=
    SolvableForest.mono siteColours_le_sitesUnion_left H₁₂
  obtain ⟨M, hM⟩ := exists_supportBelow_contracted hMGU H₁
  exact ⟨M, hM,
    atMostOnePartner_of_linkedRefs (fun _ _ => freeRayExecution_linkedRefs_of_contracted hMGU)
      (atMostOnePartner_stage hR hap H₁₂),
    DependencyAcyclic.of_linkedRefs (fun _ _ _ _ ha hb hd =>
        freeRayExecution_linkedRefs_of_contracted hMGU ⟨_, _, ha, hb, hd⟩)
      ((stageContraction (L₂ := L₂) hR H₁).dependencyAcyclic_of_lifts
        (stageContraction_lifts hR hap H₁) (stageContraction_connected H₁) H₁₂.acyclic),
    exists_linksSolved_contracted hMGU H₁₂⟩

end SecondForest

/-! ## Frozen contractions in turn -/

section Stages

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L₁ L₂ : StableSite → Prop} {R u : RawConstellation signature} {N : Nat}

/-- **Two frozen contractions in turn are one, at both interfaces**, when these are apart: `R`
located and a solvable forest for the colours of `L₁ ∪ L₂`. -/
theorem frozenContraction_stages_of_apart (hR : Located L R) (hap : Apart L₁ L₂)
    (H : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N) :
    (frozenContraction hMGU L₂ (frozenContraction hMGU L₁ R)).PresentationEquivalent
      (frozenContraction hMGU (sitesUnion L₁ L₂) R) := by
  obtain ⟨M, H₂⟩ := exists_secondStage_forest hMGU hR hap H
  obtain ⟨e⟩ := contracted_stages_frozen hMGU hR hap
    (SolvableForest.mono siteColours_le_sitesUnion_left H) H H₂
  have e' := freeze_presentationEquiv L₂ e
  rw [freeze_freeze] at e'
  exact ⟨e'⟩

/-- **Two frozen contractions in turn are one, at both interfaces**: `R` located and a solvable
forest for the colours of `L₁ ∪ L₂`. The interfaces need not be apart: after the first there is no
ray at `L₁`, so the second is the one at the sites of `L₂` outside `L₁`. -/
theorem frozenContraction_stages (hR : Located L R)
    (H : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N) :
    (frozenContraction hMGU L₂ (frozenContraction hMGU L₁ R)).PresentationEquivalent
      (frozenContraction hMGU (sitesUnion L₁ L₂) R) := by
  classical
  let L₂' : StableSite → Prop := fun ℓ => L₂ ℓ ∧ ¬ L₁ ℓ
  let C : StableSite → Prop := fun ℓ => L₂ ℓ ∧ L₁ ℓ
  have h₁ : sitesUnion L₁ L₂' = sitesUnion L₁ L₂ := funext fun ℓ => propext
    ⟨fun h => h.elim .inl fun h => .inr h.1, fun h => h.elim .inl fun h =>
      if h' : L₁ ℓ then .inl h' else .inr ⟨h, h'⟩⟩
  have h₂ : sitesUnion L₂' C = L₂ := funext fun ℓ => propext
    ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun h =>
      if h' : L₁ ℓ then .inr ⟨h, h'⟩ else .inl ⟨h, h'⟩⟩
  have hno : (frozenContraction hMGU L₁ R).NoSelectedRay (siteColours C) := fun r hr =>
    noSelectedRay_freeze L₁ _ r (HasSelectedColour.mono (fun _ _ ⟨ℓ, h, e⟩ => ⟨ℓ, h.2, e⟩) hr)
  obtain ⟨a⟩ := frozenContraction_sitesUnion hMGU (L₁ := L₂') hno
  rw [h₂] at a
  obtain ⟨b⟩ := frozenContraction_stages_of_apart hMGU hR (fun _ h h' => h'.2 h) (h₁ ▸ H)
  rw [h₁] at b
  exact ⟨a.trans b⟩

/-- **And in the other order.** -/
theorem frozenContraction_stages_symm (hR : Located L R)
    (H : SolvableForest R (siteColours (sitesUnion L₁ L₂)) N) :
    (frozenContraction hMGU L₁ (frozenContraction hMGU L₂ R)).PresentationEquivalent
      (frozenContraction hMGU (sitesUnion L₁ L₂) R) := by
  have hc : sitesUnion L₁ L₂ = sitesUnion L₂ L₁ := funext fun _ => propext Or.comm
  rw [hc] at H ⊢
  exact frozenContraction_stages hMGU hR H

end Stages

/-! ## Two cuts -/

section TwoCuts

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L LΦ LΨ LΩ LA LB : StableSite → Prop} {Φ Ψ Ω u : RawConstellation signature} {N : Nat}

/-- **The cut at `A` first, then at `B`**, against the frozen contraction at both: `(Φ ⊎ Ψ) ⊎ Ω`
located and a solvable forest for the colours of `L_A ∪ L_B`, and `Ω` without rays at `L_A`. Nothing
is asked of `Φ` or `Ψ` at `L_B`. -/
theorem frozenCut_left (hR : Located L ((Φ.disjointUnion Ψ).disjointUnion Ω))
    (hΩ : Ω.NoSelectedRay (siteColours LA))
    (H : SolvableForest ((Φ.disjointUnion Ψ).disjointUnion Ω) (siteColours (sitesUnion LA LB)) N) :
    (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
      (frozenContraction hMGU (sitesUnion LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨e₁⟩ := frozenContraction_disjointUnion_right hMGU (X := Φ.disjointUnion Ψ) hΩ
  obtain ⟨e₂⟩ := frozenContraction_congr hMGU (L := LB) ⟨e₁.symm⟩
  obtain ⟨e₃⟩ := frozenContraction_stages hMGU hR H
  exact ⟨e₂.trans e₃⟩

/-- **The cut at `B` first, then at `A`**, against the frozen contraction at both: `(Φ ⊎ Ψ) ⊎ Ω`
located and a solvable forest for the colours of `L_A ∪ L_B`, and `Φ` without rays at `L_B`. Nothing
is asked of `Ψ` or `Ω` at `L_A`. -/
theorem frozenCut_right (hR : Located L ((Φ.disjointUnion Ψ).disjointUnion Ω))
    (hΦ : Φ.NoSelectedRay (siteColours LB))
    (H : SolvableForest ((Φ.disjointUnion Ψ).disjointUnion Ω) (siteColours (sitesUnion LA LB)) N) :
    (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)).PresentationEquivalent
      (frozenContraction hMGU (sitesUnion LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨e₀⟩ := frozenContraction_congr hMGU (L := LB)
    ⟨RawConstellation.disjointUnion_assoc Φ Ψ Ω⟩
  obtain ⟨e₁⟩ := frozenContraction_disjointUnion_left hMGU (Y := Ψ.disjointUnion Ω) hΦ
  obtain ⟨e₂⟩ := frozenContraction_congr hMGU (L := LA) ⟨(e₀.trans e₁).symm⟩
  obtain ⟨e₃⟩ := frozenContraction_stages_symm hMGU hR H
  exact ⟨e₂.trans e₃⟩

/-- **Coherence of two frozen cuts, for solvable forests.** Let `R = (Φ ⊎ Ψ) ⊎ Ω` be located and a
solvable forest for the colours of `L_A ∪ L_B`, with no ray of `Φ` at `L_B` and no ray of `Ω` at
`L_A`. Then the two frozen cuts, `A` first then `B`, and `B` first then `A`, are each equivalent to
the frozen contraction of `R` at both interfaces, and so to each other, up to presentation. -/
theorem two_cuts_of_forest (hR : Located L ((Φ.disjointUnion Ψ).disjointUnion Ω))
    (hΦ : Φ.NoSelectedRay (siteColours LB)) (hΩ : Ω.NoSelectedRay (siteColours LA))
    (H : SolvableForest ((Φ.disjointUnion Ψ).disjointUnion Ω) (siteColours (sitesUnion LA LB)) N) :
    (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
        (frozenContraction hMGU (sitesUnion LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)).PresentationEquivalent
        (frozenContraction hMGU (sitesUnion LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
        (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)) := by
  obtain ⟨e₁⟩ := frozenCut_left hMGU hR hΩ H
  obtain ⟨e₂⟩ := frozenCut_right hMGU hR hΦ H
  exact ⟨⟨e₁⟩, ⟨e₂⟩, ⟨e₁.trans e₂.symm⟩⟩

/-- **Coherence of two frozen cuts, on one-class trees.** The same when `R ⊎ u` is a one-class tree
and `Φ`, `Ψ` and `Ω` are located. Nothing else is asked of `u`, nor of `R` on its own. -/
theorem two_cuts_of_tree (hΦ : Located LΦ Φ) (hΨ : Located LΨ Ψ) (hΩ : Located LΩ Ω)
    (hΦB : Φ.NoSelectedRay (siteColours LB)) (hΩA : Ω.NoSelectedRay (siteColours LA))
    (h : OneClassTree (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion u)) :
    (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
        (frozenContraction hMGU (sitesUnion LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)).PresentationEquivalent
        (frozenContraction hMGU (sitesUnion LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
        (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)) := by
  obtain ⟨N, H⟩ := solvableForest_of_oneClassTree (L₁ := sitesUnion LA LB) h
  exact two_cuts_of_forest hMGU (Located.disjointUnion (Located.disjointUnion hΦ hΨ) hΩ) hΦB hΩA H

end TwoCuts

end TranscendentalSyntax.MLL.LocalisedStellar
