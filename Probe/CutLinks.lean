import Probe.CutClosure
import Probe.SequentRightSignPairs

/-!
# Probe (research only, #58 C3): the designated pairs of a cut link

Corollary to FC of the frozen-cut probes (branch `research/c3-v0-formula-associativity`). For a
member `Φ` of `⊢ A, Γ` and a member `Ψ` of `⊢ A^⊥, Δ`, `A` and `A^⊥` at one address, at every site
`ℓ` of `A` where `Φ` has its designated ray (of the member sign `leafSign A w ℓ`) and `Ψ` one of the
opposite sign, the two payloads unify (`cut_unifiable`), so the pair is a link of the cut
(`cut_linkedRefs`). It is the collective coverage (`Probe.CutCoverage`) side of the same cut: there,
at each site at least one member has its designated ray; here, where both do, the rays link.

The proof uses the cut's residual, as FC does, not connectivity:
- **A ray of `Ψ` at a site of `A` survives in the residual, as a plain instance** (`residual_ray`):
  it is external for the sites of `Δ` (the sites of `A` are apart from them), so it is a free ray of
  its class in the contraction of `Ψ ⊎ tΔ` (`exists_portRef`), whose instance is the contracted
  ray (`contracted_rayRef_iff`); freezing leaves rays at other sites alone.
- **The residual `Ψ'`, with a test of `Γ`, is a test of `⊢ A, Γ`** (`cut_test_dual`); the member `Φ`
  of that placement and the test have their right-sign pair unify (stage 4's
  `placed_unifiable_rightSign_pair`): `Φ`'s payload and an instance of `Ψ`'s;
- unifiers are independent on the two sides (`Unifiable`), so a unifier of an instance is one of the
  original.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; `hMGU` is used (the
residual needs it). The link graph of the cut and the contexts' own links are not studied: this is
the pairs at the sites of `A` only.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (SolvableForest freePortAt siteColours contracted freeze
  hasSelectedColour_siteRay rayRef_union_even rayRef_union_odd exists_portRef rayRef_portRef
  contracted_rayRef_iff plainTerm_vertexSubst rayRef_mapRays freezeRay_of_not freezeRay vertexSubst
  freeRay_rayRef_iff classOf portRef)
open ProbeFormulaAssociativity (solvableForest_of_oneClassTree placed_unifiable_rightSign_pair)
open ProbeBlockDecomposition (placedTests_inhabited)

/-! ## The residual keeps the rays at the sites of `A` -/

section Residual

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex} {Δ : Placement}

/-- **A ray of `Ψ` at a site of `A` survives in the cut's residual, as a plain instance.** -/
theorem residual_ray (hapΨ : PlacedApart ((A.dual, w) :: Δ)) {Ψ tΔ : RawConstellation signature}
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΔ : placedTests Δ tΔ) {ℓ : StableSite}
    (hℓ : formulaSites A w ℓ) {b : Bool} {k p : Nat} {t : Term signature}
    (h : Ψ.rayRef k p = some (siteRay b ℓ t)) :
    ∃ (c q : Nat) (α : Nat → Term signature), (∀ z, PlainTerm (α z)) ∧
      (freeze (placedSites Δ) (contracted hMGU (Ψ.disjointUnion tΔ)
        (siteColours (placedSites Δ)))).rayRef c q = some (siteRay b ℓ (Term.subst α t)) := by
  have hAΔ : Apart (formulaSites A w) (placedSites Δ) := by
    have := formulaSites_apart_placed (C := A.dual) (w := w) hapΨ.head
    rwa [formulaSites_dual] at this
  have hℓΔ : ¬ placedSites Δ ℓ := fun h' => hAΔ ℓ hℓ h'
  have pt : PlainTerm t := (hΨ.1.2.rayRef_siteRay h).1
  obtain ⟨s, hs⟩ := placedTests_inhabited [(A.dual, w)]
  obtain ⟨N, H⟩ : ∃ N, SolvableForest (Ψ.disjointUnion tΔ) (siteColours (placedSites Δ)) N :=
    solvableForest_of_oneClassTree (oneClassTree_left hapΨ hΨ htΔ hs)
  have hx : (Ψ.disjointUnion tΔ).rayRef (2 * k) p = some (siteRay b ℓ t) := by
    rw [rayRef_union_even]; exact h
  have hno : ∀ (b' : Nat × Nat) (y : Term signature),
      (Ψ.disjointUnion tΔ).rayRef b'.1 b'.2 = some y →
        ¬ Dual (siteColours (placedSites Δ)) (siteRay b ℓ t) y := fun _ _ _ hd =>
    hℓΔ ((hasSelectedColour_siteRay pt).mp hd.1)
  obtain ⟨q, hq⟩ := exists_portRef (a := (2 * k, p)) H hx hno
  have hv := rayRef_portRef (classOf H ⟨2 * k, RawConstellation.isSome_of_rayRef hx⟩) q
  rw [hq] at hv
  have hval := Option.some.inj (hv.symm.trans hx)
  have hc := (contracted_rayRef_iff (σ := signature) hMGU).mpr
    ⟨classOf H ⟨2 * k, RawConstellation.isSome_of_rayRef hx⟩, q, rfl, rfl, rfl⟩
  rw [hval] at hc
  refine ⟨(classOf H ⟨2 * k, RawConstellation.isSome_of_rayRef hx⟩).val.val.natCode, q.val,
      vertexSubst hMGU (classOf H ⟨2 * k, RawConstellation.isSome_of_rayRef hx⟩)
        (freePortAt (classOf H ⟨2 * k, RawConstellation.isSome_of_rayRef hx⟩) q).val.vertex,
      plainTerm_vertexSubst hMGU _ _, ?_⟩
  · unfold freeze
    rw [rayRef_mapRays, hc]
    exact congrArg some (freezeRay_of_not (L₁ := placedSites Δ) fun hsel =>
      hℓΔ ((hasSelectedColour_siteRay (pt.subst_closed _
        (plainTerm_vertexSubst hMGU _ _))).mp hsel))

end Residual

/-! ## The designated pairs of the cut link -/

section Links

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex} {Γ Δ : Placement}

include hMGU in
/-- **The designated pairs of a cut unify.** For a member `Φ` of `⊢ A, Γ` and a member `Ψ` of
`⊢ A^⊥, Δ`, at a site `ℓ` of `A` where `Φ` has a ray of the member sign `leafSign A w ℓ` and `Ψ`
one of the opposite sign, the payloads unify. -/
theorem cut_unifiable (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) {Φ Ψ : RawConstellation signature}
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) {ℓ : StableSite}
    (hℓ : formulaSites A w ℓ) {k p k' p' : Nat} {t t' : Term signature}
    (h₁ : Φ.rayRef k p = some (siteRay (leafSign A w ℓ) ℓ t))
    (h₂ : Ψ.rayRef k' p' = some (siteRay (!leafSign A w ℓ) ℓ t')) : Unifiable t t' := by
  obtain ⟨tΓ, htΓ⟩ := placedTests_inhabited Γ
  obtain ⟨tΔ, htΔ⟩ := placedTests_inhabited Δ
  obtain ⟨c, q, α, -, hr⟩ := residual_ray hMGU hapΨ hΨ htΔ hℓ h₂
  have hT : placedTests ((A, w) :: Γ) ((freeze (placedSites Δ) (contracted hMGU (Ψ.disjointUnion tΔ)
      (siteColours (placedSites Δ)))).disjointUnion tΓ) :=
    ⟨_, tΓ, cut_test_dual hMGU hapΨ hΨ htΔ, htΓ, rfl⟩
  have es : placedSign ((A, w) :: Γ) ℓ = leafSign A w ℓ :=
    placedSign_eq_leafSign hapΦ (c := (A, w)) List.mem_cons_self hℓ
  have hU := placed_unifiable_rightSign_pair hapΦ hΦ hT (ℓ := ℓ) (k := 2 * c) (p := q) (k' := k)
    (p' := p) (t := Term.subst α t') (s := t)
    (by rw [es, rayRef_union_even]; exact hr) (by rw [es]; exact h₁)
  obtain ⟨μ, ν, e⟩ := hU
  exact ⟨ν, fun z => Term.subst μ (α z), by
    rw [← SourceDualDescent.subst_subst]; exact e.symm⟩

include hMGU in
/-- **The designated pairs of a cut are links of the cut** `Φ ⊎ Ψ`, as references (`Φ` at the even
indices, `Ψ` at the odd ones). -/
theorem cut_linkedRefs (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) {Φ Ψ : RawConstellation signature}
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) {ℓ : StableSite}
    (hℓ : formulaSites A w ℓ) {k p k' p' : Nat} {t t' : Term signature}
    (h₁ : Φ.rayRef k p = some (siteRay (leafSign A w ℓ) ℓ t))
    (h₂ : Ψ.rayRef k' p' = some (siteRay (!leafSign A w ℓ) ℓ t')) :
    (Φ.disjointUnion Ψ).LinkedRefs selectStable (2 * k, p) (2 * k' + 1, p') := by
  have pt := (hΦ.1.2.rayRef_siteRay h₁).1
  have pt' := (hΨ.1.2.rayRef_siteRay h₂).1
  have hd : Dual selectStable (siteRay (leafSign A w ℓ) ℓ t) (siteRay (!leafSign A w ℓ) ℓ t') :=
    (dual_siteRay_iff pt pt').mpr
      ⟨(Bool.not_not _).symm, rfl, cut_unifiable hMGU hapΦ hapΨ hΦ hΨ hℓ h₁ h₂⟩
  exact ⟨_, _, by rw [rayRef_union_even]; exact h₁, by rw [rayRef_union_odd]; exact h₂, hd⟩

end Links

end TranscendentalSyntax.MLL.ProbeFrozenCut
