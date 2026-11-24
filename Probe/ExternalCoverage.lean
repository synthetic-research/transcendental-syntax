import Probe.SemicategorySummary

/-!
# Probe (research only, #58 C3): external coverage is invariant under composition (X1)

**The invariant.** A cut keeps the active rays at the sites that it does not consume: their sites
and their signs. So the set of leaves of an external formula at which the composite has a
designated ray is inherited from the one operand that holds the formula.

**The rays at a site** (`HasSiteRay Φ s ℓ`): `Φ` has an active ray of sign `s` at the site `ℓ`. The
rays of a frozen site are plain, so not active. This set of signed sites is kept
- by the equality of morphisms (`hasSiteRay_plainSite`), and, with its sites moved, by a relocation
  (`hasSiteRay_relocate`);
- by freezing, off the frozen sites (`hasSiteRay_freeze`).

**The frozen contraction** (`hasSiteRay_frozenContraction`, `hasSiteRay_frozenCut`). At a site, the
frozen contraction at `L` of a located constellation has a ray of a given sign exactly when the
constellation has one and the site is not in `L`, **if** the links at `L` form a solvable forest.
- Without the forest, the contraction still has no new active ray (`HasSiteRay.of_contracted`).
- That every ray off `L` survives uses the forest: its star must lie in a class of the contraction.
  Support, at most one partner and acyclicity do not suffice
  (`survival_needs_solvable`, `Probe/ExternalCoverageExamples.lean`).
- Two members at a cut are a solvable forest (`cut_solvableForest`, from the one-class tree of the
  cut). So for members there is no such condition (`hasSiteRay_memberCut`).

**The wired composition** (`hasSiteRay_wiredCut`, and `hasSiteRay_exWiredCut` for the model's
execution frozen at the interface). For members `X` of `⊢ A, Γ` and `Y` of `⊢ A^⊥, Δ₀` at apart
addresses, the composite has a ray of a given sign at a site exactly when `X` or `Y` has one and the
site is not at the interface. At a site of `Γ` the ray is `X`'s, at a site of `Δ₀` it is `Y`'s
(`hasSiteRay_wiredCut_left`, `hasSiteRay_wiredCut_right`). The wiring contributes none: all its
sites are consumed. The statements are for each sign, so rays of the wrong sign (inert ones) at the
external interface are inherited too; nothing is said about their number.

**Coverage** (`leafCoverage C w Φ`): the leaf routes `π` of `C` such that `Φ` has the *designated*
ray, the one of the members' sign, at the leaf of route `π` of `C` at `w`. It is a set of routes of
`C`, so it does not depend on the address (`leafCoverage_relocate`), nor on the presentation up to
the equality of morphisms (`leafCoverage_plainSite`). In terms of the star partition of `Φ` for the
members' signs: the leaves in its support (`leafCoverage_iff_starPartition`).
For `f : A → B` and `g : B → C`:
- `leafCoverage_output`: the composite covers the leaves of `C` that `g` covers;
- `leafCoverage_input`: it covers the leaves of `A^⊥` that `f` covers.

`hMGU` appears where a contraction or an execution does, and in `cut_solvableForest`, whose
one-class tree uses it. The statements about a frozen contraction take the solvable forest as their
hypothesis.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted freeze
  hasSelectedColour_siteRay contracted_located freeRay_rayRef_of_contracted freeRay_rayRef_iff
  rayRef_portRef rayRef_mapRays rayRef_union_even rayRef_union_odd)
open LocalisedStellar.FrozenCutCoherence (frozenContraction frozenCut freeze_ray freeze_rayRef)
open LocalisedStellar.FrozenCutStages (contracted_ray_of_free)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves forgetSite
  forgetSite_of_not_plain plainTerm_forgetSite_iff freezeRay_siteRay freezeRay_siteRay_of_not
  freezeRay_plain plainTerm_unaryApp exists_ray_of_equivalent)
open LocalisedStellar.CutWiring (litNeg isNegativeLeaf_route placed_cutWires)
open ProbeFormulaAssociativity (solvableForest_of_oneClassTree)
open ProbeBlockDecomposition (placedTests_inhabited)

/-! ## The rays of a constellation at a site -/

section Rays

variable {Φ Φ' Ψ : RawConstellation signature} {S L : StableSite → Prop} {s : Bool}
  {ℓ : StableSite}

/-- **`Φ` has a ray of sign `s` at the site `ℓ`** (an active one, not the plain ray of a frozen
site). -/
def HasSiteRay (Φ : RawConstellation signature) (s : Bool) (ℓ : StableSite) : Prop :=
  ∃ (k p : Nat) (t : Term signature), Φ.rayRef k p = some (siteRay s ℓ t)

/-- A located constellation has rays at its sites only. -/
theorem HasSiteRay.mem (h : HasSiteRay Φ s ℓ) (hΦ : Located S Φ) : S ℓ := by
  obtain ⟨k, p, t, h⟩ := h
  exact (hΦ.rayRef_siteRay h).2

theorem hasSiteRay_disjointUnion :
    HasSiteRay (Φ.disjointUnion Ψ) s ℓ ↔ HasSiteRay Φ s ℓ ∨ HasSiteRay Ψ s ℓ := by
  constructor
  · rintro ⟨k, p, t, h⟩
    rw [RawConstellation.rayRef_disjointUnion] at h
    split at h
    · exact .inl ⟨_, _, _, h⟩
    · exact .inr ⟨_, _, _, h⟩
  · rintro (⟨k, p, t, h⟩ | ⟨k, p, t, h⟩)
    · exact ⟨2 * k, p, t, by rw [rayRef_union_even]; exact h⟩
    · exact ⟨2 * k + 1, p, t, by rw [rayRef_union_odd]; exact h⟩

/-- **Freezing at `L` keeps the rays off `L`, and leaves none at `L`.** -/
theorem hasSiteRay_freeze (hΦ : Located S Φ) :
    HasSiteRay (freeze L Φ) s ℓ ↔ HasSiteRay Φ s ℓ ∧ ¬ L ℓ := by
  constructor
  · rintro ⟨k, p, t, h⟩
    obtain ⟨x, hx, he⟩ := freeze_ray h
    rcases hΦ k p x hx with ⟨b, ℓ', t', -, ht', rfl⟩ | hp
    · by_cases hL : L ℓ'
      · rw [freezeRay_siteRay ht' hL] at he
        exact (siteRay_not_plain (he ▸ plainTerm_unaryApp ht')).elim
      · rw [freezeRay_siteRay_of_not ht' hL] at he
        obtain ⟨rfl, rfl, -⟩ := siteRay_inj he
        exact ⟨⟨k, p, t', hx⟩, hL⟩
    · rw [freezeRay_plain hp] at he
      exact (siteRay_not_plain (he ▸ hp)).elim
  · rintro ⟨⟨k, p, t, h⟩, hL⟩
    have ht : PlainTerm t := (hΦ.rayRef_siteRay h).1
    exact ⟨k, p, t, by rw [freeze_rayRef h, freezeRay_siteRay_of_not ht hL]⟩

/-- **Equality up to the sites of plain rays keeps the active rays**: their sites and signs. -/
theorem HasSiteRay.of_plainSite (h : PlainSiteEquivalent Φ Φ') (hΦ : HasSiteRay Φ s ℓ) :
    HasSiteRay Φ' s ℓ := by
  obtain ⟨k, p, t, hk⟩ := hΦ
  have h₁ : (Φ.mapRays forgetSite).rayRef k p = some (siteRay s ℓ t) := by
    rw [rayRef_mapRays, hk]
    exact congrArg some (forgetSite_of_not_plain siteRay_not_plain)
  obtain ⟨k', p', π, h₂⟩ := exists_ray_of_equivalent h h₁
  have h₃ : (Φ'.mapRays forgetSite).rayRef k' p' = some (siteRay s ℓ (Term.rename π t)) := h₂
  rw [rayRef_mapRays] at h₃
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h₃
  have hnp : ¬ PlainTerm x := fun hp => siteRay_not_plain (he ▸ plainTerm_forgetSite_iff.mpr hp)
  rw [forgetSite_of_not_plain hnp] at he
  exact ⟨k', p', _, by rw [hx, he]⟩

theorem hasSiteRay_plainSite (h : PlainSiteEquivalent Φ Φ') :
    HasSiteRay Φ s ℓ ↔ HasSiteRay Φ' s ℓ :=
  ⟨HasSiteRay.of_plainSite h, HasSiteRay.of_plainSite h.symm⟩

/-- **A relocation moves the active rays with their sites**, and keeps their signs. -/
theorem hasSiteRay_relocate (ρ : SiteRelocation) (hΦ : Located S Φ) :
    HasSiteRay (ρ.relocate Φ) s (ρ.map ℓ) ↔ HasSiteRay Φ s ℓ := by
  constructor
  · rintro ⟨k, p, t, h⟩
    have h' : (Φ.rayRef k p).map ρ.ray = some (siteRay s (ρ.map ℓ) t) :=
      (rayRef_mapRays _ _ _ _).symm.trans h
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h'
    rcases hΦ k p x hx with ⟨b, ℓ', t', -, -, rfl⟩ | hp
    · rw [relocate_siteRay] at he
      obtain ⟨rfl, hℓ, -⟩ := siteRay_inj he
      rw [ρ.injective hℓ] at hx
      exact ⟨k, p, t', hx⟩
    · rw [ρ.ray_plain hp] at he
      exact (siteRay_not_plain (he ▸ hp)).elim
  · rintro ⟨k, p, t, h⟩
    refine ⟨k, p, t, ?_⟩
    have h' : (ρ.relocate Φ).rayRef k p = (Φ.rayRef k p).map ρ.ray := rayRef_mapRays _ _ _ _
    rw [h', h]
    exact congrArg some (relocate_siteRay ρ s ℓ t)

end Rays

/-! ## The rays of a contraction and of a frozen cut (X1) -/

section Contraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R X Y : RawConstellation signature} {S S' L : StableSite → Prop} {B : Bool → Nat → Prop}
  {N : Nat} {s : Bool} {ℓ : StableSite}

/-- **A contraction has no new active ray**, for any selection: its rays are plain instances of
rays of the constellation. -/
theorem HasSiteRay.of_contracted (hR : Located S R) (h : HasSiteRay (contracted hMGU R B) s ℓ) :
    HasSiteRay R s ℓ := by
  obtain ⟨k, p, t, h⟩ := h
  obtain ⟨x, α, hα, hx, he⟩ := freeRay_rayRef_of_contracted hMGU h
  obtain ⟨d, q, -, -, rfl⟩ := freeRay_rayRef_iff.mp hx
  have hr := rayRef_portRef d q
  rcases hR _ _ _ hr with ⟨b, ℓ', t', -, -, e⟩ | hp
  · rw [e] at he hr
    obtain ⟨rfl, rfl, -⟩ := siteRay_inj (he : siteRay s ℓ t = siteRay b ℓ' (Term.subst α t'))
    exact ⟨_, _, _, hr⟩
  · exact (siteRay_not_plain (he ▸ hp.subst_closed α hα)).elim

/-- **An active ray off the contracted sites survives**: a ray at a site that is not contracted has
no partner for the selection, and its star lies in a class of the solvable forest. -/
theorem HasSiteRay.contracted (hR : Located S R) (H : SolvableForest R (siteColours L) N)
    (hℓ : ¬ L ℓ) (h : HasSiteRay R s ℓ) : HasSiteRay (contracted hMGU R (siteColours L)) s ℓ := by
  obtain ⟨k, p, t, h⟩ := h
  have ht : PlainTerm t := (hR.rayRef_siteRay h).1
  obtain ⟨d, q, -, -, hray⟩ := contracted_ray_of_free hMGU H (a := (k, p)) h
    fun _ _ _ hd => hℓ ((hasSelectedColour_siteRay ht).mp hd.1)
  exact ⟨_, _, _, hray⟩

/-- **X1, for the frozen contraction**: at a site, the frozen contraction at `L` has a ray of a
given sign exactly when the constellation has one and the site is not in `L`. -/
theorem hasSiteRay_frozenContraction (hR : Located S R) (H : SolvableForest R (siteColours L) N) :
    HasSiteRay (frozenContraction hMGU L R) s ℓ ↔ HasSiteRay R s ℓ ∧ ¬ L ℓ := by
  rw [show frozenContraction hMGU L R = freeze L (contracted hMGU R (siteColours L)) from rfl,
    hasSiteRay_freeze (contracted_located hMGU hR)]
  exact ⟨fun h => ⟨h.1.of_contracted hMGU hR, h.2⟩, fun h => ⟨h.1.contracted hMGU hR H h.2, h.2⟩⟩

/-- **X1, for the frozen cut** of `X` and `Y` at `L`. -/
theorem hasSiteRay_frozenCut (hX : Located S X) (hY : Located S' Y)
    (H : SolvableForest (X.disjointUnion Y) (siteColours L) N) :
    HasSiteRay (frozenCut hMGU L X Y) s ℓ ↔ (HasSiteRay X s ℓ ∨ HasSiteRay Y s ℓ) ∧ ¬ L ℓ := by
  rw [hasSiteRay_frozenContraction hMGU (LocalisedStellar.TreeExecution.Located.disjointUnion hX hY)
    H, hasSiteRay_disjointUnion]

end Contraction

/-! ## The rays of a cut of members, and of the wired composition (X1) -/

section Members

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w w' : SequentVertex} {Γ Δ Δ₀ : Placement} {s : Bool} {ℓ : StableSite}

include hMGU in
/-- **Two members at a cut are a solvable forest** for the colours of the cut's sites, from the
one-class tree of the cut with tests of the contexts. -/
theorem cut_solvableForest (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    {Φ Ψ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    ∃ N, SolvableForest (Φ.disjointUnion Ψ) (siteColours (formulaSites A w)) N := by
  obtain ⟨tΓ, htΓ⟩ := placedTests_inhabited Γ
  obtain ⟨tΔ, htΔ⟩ := placedTests_inhabited Δ
  exact solvableForest_of_oneClassTree
    ((cut_oneClassTree hMGU hapΦ hapΨ hap hΦ hΨ htΓ htΔ).of_presentationEquiv
      ((disjointUnion_interchange Ψ tΔ Φ tΓ).trans
        ((RawConstellation.disjointUnion_comm Ψ Φ).disjointUnion
          (RawConstellation.disjointUnion_comm tΔ tΓ))))

/-- **X1, for the frozen cut of two members**: it has a ray of a given sign at a site exactly when
one of them has and the site is not one of the cut formula's. -/
theorem hasSiteRay_memberCut (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    {Φ Ψ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    HasSiteRay (frozenCut hMGU (formulaSites A w) Φ Ψ) s ℓ ↔
      (HasSiteRay Φ s ℓ ∨ HasSiteRay Ψ s ℓ) ∧ ¬ formulaSites A w ℓ := by
  obtain ⟨N, H⟩ := cut_solvableForest hMGU hapΦ hapΨ hap hΦ hΨ
  exact hasSiteRay_frozenCut hMGU hΦ.1.2 hΨ.1.2 H

/-- **X1, for the wired cut of two members**: it has a ray of a given sign at a site exactly when
one of them has and the site is not at the interface. The wiring contributes no ray: all of its
sites are consumed. -/
theorem hasSiteRay_wiredCut (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ₀)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ₀) Y) :
    HasSiteRay (wiredCut hMGU A w w' X Y) s ℓ ↔
      (HasSiteRay X s ℓ ∨ HasSiteRay Y s ℓ) ∧ ¬ (formulaSites A w ℓ ∨ formulaSites A w' ℓ) := by
  have I := cutInterface (B := A) (Δ' := []) (show PlacedApart
    ((A, w) :: (A, w') :: (Γ ++ ([] ++ Δ₀))) by rw [List.nil_append]; exact hap)
  have hK : placed ((A.dual, w) :: [(A, w')]) (wiring A w w') := placed_wiring hap
  have hΓA : PlacedApart ((A, w') :: Γ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons w (.cons_cons w' (List.sublist_append_left _ _))) hap
  have hAΓ : PlacedApart (Γ ++ [(A, w')]) :=
    placedApart_perm (List.perm_append_singleton (A, w') Γ).symm hΓA
  have hΓΔ : PlacedApart (Γ ++ Δ₀) := hap.tail.tail
  -- the first cut, and its membership
  have hM : placed ((A, w') :: Γ) (frozenCut hMGU (formulaSites A w) X (wiring A w w')) :=
    placed_perm (List.perm_append_singleton (A, w') Γ)
      (cut_closure hMGU (Γ := Γ) (Δ := [(A, w')]) I.hΦ I.hΨ hAΓ hX hK)
  have h₁ := hasSiteRay_memberCut hMGU (s := s) (ℓ := ℓ) I.hΦ I.hΨ hAΓ hX hK
  have h₂ := hasSiteRay_memberCut hMGU (s := s) (ℓ := ℓ) hΓA I.hΩ hΓΔ hM hY
  -- the wiring's sites, and `Y`'s
  have kK : HasSiteRay (wiring A w w') s ℓ → formulaSites A w ℓ ∨ formulaSites A w' ℓ := fun h => by
    have := h.mem hK.1.2
    rw [placedSites_cons, placedSites_cons, formulaSites_dual] at this
    rcases this with h | h | ⟨c, hc, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd hc List.not_mem_nil
  have kY : HasSiteRay Y s ℓ → formulaSites A w' ℓ ∨ placedSites Δ₀ ℓ := fun h => by
    have := h.mem hY.1.2
    rwa [placedSites_cons, formulaSites_dual] at this
  show HasSiteRay (frozenCut hMGU (formulaSites A w')
    (frozenCut hMGU (formulaSites A w) X (wiring A w w')) Y) s ℓ ↔ _
  rw [h₂, h₁]
  constructor
  · rintro ⟨⟨hX' | hK', hw⟩ | hY', hw'⟩
    · exact ⟨.inl hX', fun h => h.elim hw hw'⟩
    · exact ((kK hK').elim hw hw').elim
    · exact ⟨.inr hY', fun h => h.elim
        (fun hw => (kY hY').elim hw' fun hΔ => I.aΔ ℓ hw hΔ) hw'⟩
  · rintro ⟨hX' | hY', hn⟩
    · exact ⟨.inl ⟨.inl hX', fun h => hn (.inl h)⟩, fun h => hn (.inr h)⟩
    · exact ⟨.inr hY', fun h => hn (.inr h)⟩

/-- **X1, for the model's execution** of the configuration, frozen at the interface: the same, by
the equivalence with the staged wired cut (`exWiredCut_equivalent`). -/
theorem hasSiteRay_exWiredCut (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ₀)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ₀) Y) :
    HasSiteRay (exWiredCut hMGU A w w' X Y) s ℓ ↔
      (HasSiteRay X s ℓ ∨ HasSiteRay Y s ℓ) ∧ ¬ (formulaSites A w ℓ ∨ formulaSites A w' ℓ) :=
  (hasSiteRay_plainSite
    (PlainSiteEquivalent.of_equivalent (exWiredCut_equivalent hMGU hap hX hY))).trans
    (hasSiteRay_wiredCut hMGU hap hX hY)

/-- **At a site of the left context**, the wired cut has the rays of the left member. -/
theorem hasSiteRay_wiredCut_left (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ₀)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ₀) Y) (hℓ : placedSites Γ ℓ) :
    HasSiteRay (wiredCut hMGU A w w' X Y) s ℓ ↔ HasSiteRay X s ℓ := by
  have I := cutInterface (B := A) (Δ' := []) (show PlacedApart
    ((A, w) :: (A, w') :: (Γ ++ ([] ++ Δ₀))) by rw [List.nil_append]; exact hap)
  rw [hasSiteRay_wiredCut hMGU hap hX hY]
  refine ⟨fun h => h.1.resolve_right fun hY' => ?_,
    fun h => ⟨.inl h, fun h' => h'.elim (fun h' => I.aΓ ℓ h' hℓ) (fun h' => I.bΓ ℓ h' hℓ)⟩⟩
  have := hY'.mem hY.1.2
  rw [placedSites_cons, formulaSites_dual] at this
  exact this.elim (fun h' => I.bΓ ℓ h' hℓ) (fun h' => I.ΓΔ ℓ hℓ h')

/-- **At a site of the right context**, the wired cut has the rays of the right member. -/
theorem hasSiteRay_wiredCut_right (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ₀)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ₀) Y) (hℓ : placedSites Δ₀ ℓ) :
    HasSiteRay (wiredCut hMGU A w w' X Y) s ℓ ↔ HasSiteRay Y s ℓ := by
  have I := cutInterface (B := A) (Δ' := []) (show PlacedApart
    ((A, w) :: (A, w') :: (Γ ++ ([] ++ Δ₀))) by rw [List.nil_append]; exact hap)
  rw [hasSiteRay_wiredCut hMGU hap hX hY]
  refine ⟨fun h => h.1.resolve_left fun hX' => ?_,
    fun h => ⟨.inr h, fun h' => h'.elim (fun h' => I.aΔ ℓ h' hℓ) (fun h' => I.bΔ ℓ h' hℓ)⟩⟩
  have := hX'.mem hX.1.2
  rw [placedSites_cons] at this
  exact this.elim (fun h' => I.aΔ ℓ h' hℓ) (fun h' => I.ΓΔ ℓ h' hℓ)

end Members

/-! ## Coverage -/

section Coverage

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a b b' c w w' : SequentVertex} {Φ Φ' f g : RawConstellation signature}

/-- **The sign of a leaf is its route's**, at every address. -/
theorem leafSign_route (C : Formula) (w : SequentVertex) {π : List Branch}
    (h : π ∈ C.leafRoutes) : leafSign C w (.address (w.1, w.2 ++ π)) = !litNeg C π := by
  rw [leafSign, isNegativeLeaf_route C w h]

/-- **The coverage** of the formula `C` at `w` by `Φ`: the leaf routes `π` of `C` at whose leaf
`(w, π)` the constellation has a *designated* ray, of the members' sign of the leaf. A set of leaf
routes, so independent of the address. -/
def leafCoverage (C : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    List Branch → Prop :=
  fun π => π ∈ C.leafRoutes ∧ HasSiteRay Φ (!litNeg C π) (.address (w.1, w.2 ++ π))

/-- **The coverage is the support of the star partition** for the members' signs, at `C`'s
leaves. -/
theorem leafCoverage_iff_starPartition {π : List Branch} :
    leafCoverage C w Φ π ↔ π ∈ C.leafRoutes ∧ starPartition Φ (leafSign C w)
      (.address (w.1, w.2 ++ π)) (.address (w.1, w.2 ++ π)) :=
  and_congr_right fun hπ => by
    show (∃ k p t, _ = some (siteRay (!litNeg C π) _ t)) ↔ ∃ k, _ ∧ _
    rw [← leafSign_route C w hπ]
    exact ⟨fun ⟨k, h⟩ => ⟨k, h, h⟩, fun ⟨k, h, _⟩ => ⟨k, h⟩⟩

/-- **Coverage respects the equality of morphisms.** -/
theorem leafCoverage_plainSite (h : PlainSiteEquivalent Φ Φ') :
    leafCoverage C w Φ = leafCoverage C w Φ' :=
  funext fun _ => propext (and_congr_right fun _ => hasSiteRay_plainSite h)

/-- **Coverage does not see a relocation of the formula's subtree.** -/
theorem leafCoverage_relocate {ρ : SiteRelocation} {S : StableSite → Prop} (hΦ : Located S Φ)
    (hρ : ρ.MovesBelow w w') : leafCoverage C w' (ρ.relocate Φ) = leafCoverage C w Φ :=
  funext fun π => propext (and_congr_right fun _ => by
    rw [← hρ π]
    exact hasSiteRay_relocate ρ hΦ)

/-- **X1, the output**: the composite `A → C` of `f : A → B` and `g : B → C` covers the leaves of
`C` that `g` covers. -/
theorem leafCoverage_output (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    leafCoverage C c (wiredCut hMGU B b b' f g) = leafCoverage C c g := by
  have hap' : PlacedApart ((B, b) :: (B, b') :: ([(A.dual, a)] ++ [(C, c)])) :=
    placedApart_of_snd_perm hap
      ((List.Perm.swap b a [b', c]).trans ((List.Perm.swap b' a [c]).cons b))
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  exact funext fun π => propext (and_congr_right fun hπ =>
    hasSiteRay_wiredCut_right hMGU hap' hf' hg.mem
      ⟨(C, c), List.mem_singleton.mpr rfl, formulaSites_of_route C c hπ⟩)

/-- **X1, the input**: it covers the leaves of `A^⊥` that `f` covers. -/
theorem leafCoverage_input (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    leafCoverage A.dual a (wiredCut hMGU B b b' f g) = leafCoverage A.dual a f := by
  have hap' : PlacedApart ((B, b) :: (B, b') :: ([(A.dual, a)] ++ [(C, c)])) :=
    placedApart_of_snd_perm hap
      ((List.Perm.swap b a [b', c]).trans ((List.Perm.swap b' a [c]).cons b))
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  exact funext fun π => propext (and_congr_right fun hπ =>
    hasSiteRay_wiredCut_left hMGU hap' hf' hg.mem
      ⟨(A.dual, a), List.mem_singleton.mpr rfl, formulaSites_of_route A.dual a hπ⟩)

end Coverage

end TranscendentalSyntax.MLL.ProbeFrozenCut
