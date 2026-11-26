import Experiments.LocalisedStellar.BlockFusion
import Experiments.LocalisedStellar.GNets
import Experiments.LocalisedStellar.Recognition

/-!
# The localised stellar model: the composite of two G-nets fuses their blocks

A relational description of `GNet.comp`, the executed composite of two G-nets: its stars, read off
the frozen contraction that the cut performs. Let `N₁` be a G-net on `(A, w) :: Γ` and `N₂` on
`(A^⊥, v) :: Δ`, all apart, `R = cutUnion A w v N₁.stars N₂.stars` (the blocks, the cut's wires
and the blocks) and `L` the interface `cutSites A w v`.

**Coverage** (`gnet_coverage`), static: every ray of `R` at a site of `L` has a partner for the
colours of `L`. The blocks partition the leaves, so each interface leaf has exactly one block ray,
of the members' sign, which is the opposite of the literal's: `!isNegativeRoute A π` at `w·π`,
`isNegativeRoute A π` at `v·π` (`sign_left`, `sign_right`, from `isNegativeLeaf_route` and
`isNegativeRoute_dual`). The wiring has a ray of the other sign at both (`wire_at`), and opposite
site rays with variables at one leaf of `L` are partners (`dual_at`).

**No frozen ray** (`gnet_frozen_rays`): every ray of the frozen contraction of `R` at `L` is a site
ray `siteRay b ℓ (.var y)` at a leaf `ℓ` of `Γ ++ Δ`. It is the principal image of a free ray
(`frozenContraction_ray_origin`), which by coverage is outside `L`, so it is not frozen.

**The fusion, for `GNet.comp`** (`gnetComp_fusedBlocks`): `GNet.comp hMGU hap N₁ N₂` is `~ps` the
frozen contraction (`GNet.comp_erasedEquivalent`, `wiredCut_contraction`, and neither has a plain
ray, `erasePlain_eq_self_of_not_plain`), and its stars are
- one per component of `R` (`contracted_one_star_per_component`);
- in each, exactly the rays of the component's blocks at leaves outside the interface, with their
  signs and sites (each such ray is a ray of its component's star, `frozenContraction_free_ray`;
  every ray of a star is one of them, by coverage), its variable replaced by the principal one;
- the principal images are variables, merged exactly along the cut links (`principalSubst_var`,
  `principalSubst_eq_iff_merged`).

This is `wiredCut_fusedBlocks` with "free ray" replaced by "ray outside the interface", and with no
freezing left: that is what coverage gives.

**No constructor without execution here.** A fusion of two G-nets built from the block–wire graph
alone (its components, the merged variable classes, the rays outside the interface), and proved
`~ps` `GNet.comp`, is not here. The statement above says what the stars of the executed composite
are. The static fusion of G-nets, `GNet.fuse`, is in `LocalisedStellar.GNetStaticComposition`
(promotion package 8, PR 8E). C = E, in `LocalisedStellar.CompositionExecution` (PR 8H), adds a
static description: the fusion of the blocks presents the stars of `GNet.comp`
(`CompositionExecution.fuseBlocks_presents_comp`).

`hMGU` is an argument wherever the cut executes: from the frozen contraction on. It is the first
explicit argument. Coverage needs no `hMGU`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**The proof** (#58 issuecomment-7164175570). Coverage from the blocks' partition of the leaves and
the signs of the wires; then `wiredCut_fusedBlocks`'s description, with no frozen ray.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GNets`, `LocalisedStellar.BlockFusion`, `LocalisedStellar.ExternalCoverage`,
`LocalisedStellar.ForestContraction`, `LocalisedStellar.SignTestedCut`, `LocalisedStellar.WiredCut`
and `LocalisedStellar.Recognition`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryGNetFusion.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5, but for
`gnet_frozen_siteVar`, which no promoted result uses, unchanged but for these:
- two duplicates dropped for `main`'s: `leafRoutes_dual` is `main`'s `Formula.leafRoutes_dual`, and
  `erasePlain_eq_of_noPlain` is `main`'s `erasePlain_eq_self_of_not_plain`, both with the same
  statement up to the binders; the proof of `gnetComp_fusedBlocks` passes its hypothesis with
  explicit binders, and this module imports `LocalisedStellar.Recognition` for it;
- the names: `GNet.siteVarRays` and `cutUnion_siteVarRays` are `GNet.siteVariableRays` and
  `cutUnion_siteVariableRays`, and the probes' names of `main`'s are `main`'s (`isNegativeRoute`
  for `litNeg`, `principalSubst` for `theta`, `forestClass` for `classOf`, and the others of the
  rename map); the namespace is the model's, not the probe's `ProbeGNetFusion`;
- the argument order of `principalSubst`, `main`'s, in `gnet_frozen_rays` and
  `gnetComp_fusedBlocks`;
- five lines are rewrapped.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units. The composite is
`~ps` the frozen contraction, and its stars are described relationally. The fusion of G-nets
built without execution is in `LocalisedStellar.GNetStaticComposition`.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

variable {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}

/-! ## Site rays at the interface -/

section Sites

/-- **The rays of a disjoint union**: those of the first at the even stars, of the second at the
odd ones. -/
theorem rayRef_union_cases {Φ Ψ : RawConstellation signature} {n p : Nat} {x : Term signature}
    (h : (Φ.disjointUnion Ψ).rayRef n p = some x) :
    (∃ m, n = 2 * m ∧ Φ.rayRef m p = some x) ∨ (∃ m, n = 2 * m + 1 ∧ Ψ.rayRef m p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  split at h
  · exact .inl ⟨n / 2, by omega, h⟩
  · exact .inr ⟨n / 2, by omega, h⟩

/-- **Opposite site rays with variables, at one leaf of the interface, are partners.** -/
theorem dual_at {L : StableSite → Prop} {b : Bool} {ℓ : StableSite} {z : Nat} {t : Term signature}
    (hℓ : L ℓ) (ht : PlainTerm t) :
    Dual (siteColours L) (siteRay b ℓ (.var z)) (siteRay (!b) ℓ t) :=
  ⟨(hasSelectedColour_siteRay_iff (.var z)).mpr hℓ, (hasSelectedColour_siteRay_iff ht).mpr hℓ,
    ((dual_siteRay_iff (.var z) ht).mpr ⟨by simp, rfl, unifiable_var z t⟩).2.2⟩

/-- **The rays of a G-net are site rays of the members' sign, with variables.** -/
theorem GNet.ray {Θ : Placement} (N : GNet Θ) {k p : Nat} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (h : N.stars.rayRef k p = some (siteRay b ℓ t)) :
    b = placedSign Θ ℓ ∧ placedSites Θ ℓ ∧ ∃ z, t = .var z := by
  obtain ⟨ℓ', t', hℓ', -, e⟩ := N.side.side.isSiteRay h
  obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
  exact ⟨rfl, hℓ', N.side.vars h⟩

theorem GNet.siteVariableRays {Θ : Placement} (N : GNet Θ) : SiteVariableRays N.stars := fun h => by
  obtain ⟨ℓ, t, -, -, rfl⟩ := N.side.side.isSiteRay h
  obtain ⟨-, -, z, rfl⟩ := GNet.ray N h
  exact ⟨_, _, z, rfl⟩

/-- **A G-net holds every leaf**, with a variable. -/
theorem GNet.holds {Θ : Placement} (N : GNet Θ) {ℓ : StableSite} (hℓ : placedSites Θ ℓ) :
    ∃ k p z, N.stars.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ (.var z)) := by
  obtain ⟨k, p, t, h⟩ := N.side.cover ℓ hℓ
  obtain ⟨-, -, z, rfl⟩ := GNet.ray N h
  exact ⟨k, p, z, h⟩

/-- **The members' sign at the leaf `w·π` of `A`** is the opposite of the wire's there. -/
theorem sign_left (hΘ : PlacedApart ((A, w) :: Γ)) {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    placedSign ((A, w) :: Γ) (.address (w.1, w.2 ++ π)) = !isNegativeRoute A π := by
  rw [placedSign_eq_leafSign hΘ List.mem_cons_self ((formulaSites_iff_route A w).mpr ⟨π, hπ, rfl⟩)]
  show (!isNegativeLeaf A w _) = _
  rw [isNegativeLeaf_route A w hπ]

/-- **And at the leaf `v·π` of `A^⊥`.** -/
theorem sign_right (hΘ : PlacedApart ((A.dual, v) :: Δ)) {π : List Branch}
    (hπ : π ∈ A.leafRoutes) :
    placedSign ((A.dual, v) :: Δ) (.address (v.1, v.2 ++ π)) = isNegativeRoute A π := by
  have hπ' : π ∈ A.dual.leafRoutes := by rw [Formula.leafRoutes_dual]; exact hπ
  rw [placedSign_eq_leafSign hΘ List.mem_cons_self
    ((formulaSites_iff_route A.dual v).mpr ⟨π, hπ', rfl⟩)]
  show (!isNegativeLeaf A.dual v _) = _
  rw [isNegativeLeaf_route A.dual v hπ', isNegativeRoute_dual A hπ, Bool.not_not]

/-- **The wire at a leaf route of `A`.** -/
theorem wire_at {π : List Branch} (hπ : π ∈ A.leafRoutes) : ∃ q,
    (wiring A w v).rayRef q 0 = some (siteRay (isNegativeRoute A π) (.address (w.1, w.2 ++ π)) X) ∧
      (wiring A w v).rayRef q 1 =
        some (siteRay (!isNegativeRoute A π) (.address (v.1, v.2 ++ π)) X) := by
  obtain ⟨q, hq⟩ := List.getElem?_of_mem hπ
  exact ⟨q, rayRef_wiring.mpr ⟨π, hq, .inl ⟨rfl, rfl⟩⟩,
    rayRef_wiring.mpr ⟨π, hq, .inr ⟨rfl, rfl⟩⟩⟩

/-- **The leaves of `A` at `w` are not those of the right member**, and conversely. -/
theorem not_left_of_right (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) {ℓ : StableSite}
    (h : placedSites ((A.dual, v) :: Δ) ℓ) : ¬ formulaSites A w ℓ := fun h' =>
  formulaSites_apart_placed hap.head ℓ h' (by
    rw [placedSites_cons] at h ⊢
    rcases h with h | ⟨c, hc, h⟩
    · rw [formulaSites_dual] at h
      exact .inl h
    · exact .inr ⟨c, List.mem_append_right _ hc, h⟩)

theorem not_right_of_left (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) {ℓ : StableSite}
    (h : placedSites ((A, w) :: Γ) ℓ) : ¬ formulaSites A v ℓ := fun h' => by
  rw [placedSites_cons] at h
  rcases h with h | ⟨c, hc, h⟩
  · exact formulaSites_apart_placed hap.head ℓ h ⟨_, List.mem_cons_self, h'⟩
  · exact formulaSites_apart_placed hap.tail.head ℓ h' ⟨c, List.mem_append_left _ hc, h⟩

end Sites

/-! ## Coverage -/

section Coverage

variable (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) (N₁ : GNet ((A, w) :: Γ))
  (N₂ : GNet ((A.dual, v) :: Δ))

include hap in
/-- **Coverage**: every ray of the union at a site of the interface has a partner. -/
theorem gnet_coverage {a : Nat × Nat} {b : Bool} {ℓ : StableSite} {z : Nat}
    (hx : (cutUnion A w v N₁.stars N₂.stars).rayRef a.1 a.2 = some (siteRay b ℓ (.var z)))
    (hℓ : cutSites A w v ℓ) : ∃ (c : Nat × Nat) (x' : Term signature),
      (cutUnion A w v N₁.stars N₂.stars).rayRef c.1 c.2 = some x' ∧
        Dual (siteColours (cutSites A w v)) (siteRay b ℓ (.var z)) x' := by
  have hΘ₁ := placedApart_cutLeft hap
  have hΘ₂ := placedApart_cutRight hap
  rcases rayRef_union_cases hx with ⟨_, -, hx⟩ | ⟨_, -, hx⟩
  · rcases rayRef_union_cases hx with ⟨_, -, hx⟩ | ⟨_, -, hx⟩
    · -- a block of `N₁`, at a leaf `w·π`: the wire's first ray
      obtain ⟨rfl, hs, -⟩ := GNet.ray N₁ hx
      obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route A w).mp
        (hℓ.resolve_right (not_right_of_left hap hs))
      obtain ⟨q, h₀, -⟩ := wire_at (w := w) (v := v) hπ
      refine ⟨(2 * (2 * q + 1), 0), _, ProofStructure.rayRef_even (rayRef_odd h₀), ?_⟩
      rw [sign_left hΘ₁ hπ]
      have hd := dual_at (b := !isNegativeRoute A π) (z := z) (t := X) hℓ (.var 0)
      rwa [Bool.not_not] at hd
    · -- a wire: the block ray at its leaf
      obtain ⟨π, hπq, ⟨-, e⟩ | ⟨-, e⟩⟩ := rayRef_wiring.mp hx
      · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
        have hπ := List.mem_of_getElem? hπq
        have hs : placedSites ((A, w) :: Γ) (.address (w.1, w.2 ++ π)) :=
          ⟨_, List.mem_cons_self, (formulaSites_iff_route A w).mpr ⟨π, hπ, rfl⟩⟩
        obtain ⟨k, p, z', hk⟩ := GNet.holds N₁ hs
        refine ⟨(2 * (2 * k), p), _,
          ProofStructure.rayRef_even (ProofStructure.rayRef_even hk), ?_⟩
        rw [sign_left hΘ₁ hπ]
        exact dual_at hℓ (.var z')
      · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
        have hπ := List.mem_of_getElem? hπq
        have hs : placedSites ((A.dual, v) :: Δ) (.address (v.1, v.2 ++ π)) :=
          ⟨_, List.mem_cons_self, by
            rw [formulaSites_dual]; exact (formulaSites_iff_route A v).mpr ⟨π, hπ, rfl⟩⟩
        obtain ⟨k, p, z', hk⟩ := GNet.holds N₂ hs
        refine ⟨(2 * k + 1, p), _, rayRef_odd hk, ?_⟩
        rw [sign_right hΘ₂ hπ]
        have hd := dual_at (b := !isNegativeRoute A π) (z := z) hℓ (.var z')
        rwa [Bool.not_not] at hd
  · -- a block of `N₂`, at a leaf `v·π`: the wire's second ray
    obtain ⟨rfl, hs, -⟩ := GNet.ray N₂ hx
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route A v).mp
      (hℓ.resolve_left (not_left_of_right hap hs))
    obtain ⟨q, -, h₁⟩ := wire_at (w := w) (v := v) hπ
    refine ⟨(2 * (2 * q + 1), 1), _, ProofStructure.rayRef_even (rayRef_odd h₁), ?_⟩
    rw [sign_right hΘ₂ hπ]
    exact dual_at (t := X) hℓ (.var 0)

end Coverage

/-! ## No frozen ray -/

section Frozen

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) (N₁ : GNet ((A, w) :: Γ))
  (N₂ : GNet ((A.dual, v) :: Δ))

theorem subst_siteRay (θ : Nat → Term signature) (b : Bool) (ℓ : StableSite) (t : Term signature) :
    Term.subst θ (siteRay b ℓ t) = siteRay b ℓ (Term.subst θ t) := rfl

theorem cutUnion_siteVariableRays : SiteVariableRays (cutUnion A w v N₁.stars N₂.stars) :=
  siteVariableRays_disjointUnion (siteVariableRays_disjointUnion (GNet.siteVariableRays N₁)
    (siteVariableRays_wiring A w v)) (GNet.siteVariableRays N₂)

/-- **A ray of the union outside the interface is at a leaf of `Γ ++ Δ`.** -/
theorem site_of_outside {a : Nat × Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hx : (cutUnion A w v N₁.stars N₂.stars).rayRef a.1 a.2 = some (siteRay b ℓ t))
    (hℓ : ¬ cutSites A w v ℓ) : placedSites (Γ ++ Δ) ℓ := by
  rcases rayRef_union_cases hx with ⟨_, -, hx⟩ | ⟨_, -, hx⟩
  · rcases rayRef_union_cases hx with ⟨_, -, hx⟩ | ⟨_, -, hx⟩
    · obtain ⟨-, hs, -⟩ := GNet.ray N₁ hx
      rw [placedSites_cons] at hs
      rcases hs with hs | ⟨c, hc, hs⟩
      · exact absurd (.inl hs) hℓ
      · exact ⟨c, List.mem_append_left _ hc, hs⟩
    · obtain ⟨π, hπq, ⟨-, e⟩ | ⟨-, e⟩⟩ := rayRef_wiring.mp hx <;>
        obtain ⟨-, rfl, -⟩ := siteRay_inj e
      · exact absurd (.inl ((formulaSites_iff_route A w).mpr
          ⟨π, List.mem_of_getElem? hπq, rfl⟩)) hℓ
      · exact absurd (.inr ((formulaSites_iff_route A v).mpr
          ⟨π, List.mem_of_getElem? hπq, rfl⟩)) hℓ
  · obtain ⟨-, hs, -⟩ := GNet.ray N₂ hx
    rw [placedSites_cons] at hs
    rcases hs with hs | ⟨c, hc, hs⟩
    · rw [formulaSites_dual] at hs
      exact absurd (.inr hs) hℓ
    · exact ⟨c, List.mem_append_right _ hc, hs⟩

include hap in
/-- **No frozen ray**: every ray of the frozen contraction is the principal image of a block ray
at a leaf outside the interface, so at a leaf of `Γ ++ Δ`, unfrozen. -/
theorem gnet_frozen_rays {M : Nat}
    (H : SolvableForest (cutUnion A w v N₁.stars N₂.stars) (siteColours (cutSites A w v)) M)
    {k p : Nat} {y : Term signature}
    (hy : (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v N₁.stars N₂.stars)).rayRef k p = some y) :
    ∃ (o : (cutUnion A w v N₁.stars N₂.stars).Occurrence) (a : Nat × Nat) (b : Bool)
      (ℓ : StableSite) (z : Nat), (forestClass H o).val.val.natCode = k ∧
        (cutUnion A w v N₁.stars N₂.stars).LinkReach (siteColours (cutSites A w v)) o.val a.1 ∧
        (cutUnion A w v N₁.stars N₂.stars).rayRef a.1 a.2 = some (siteRay b ℓ (.var z)) ∧
        ¬ cutSites A w v ℓ ∧ placedSites (Γ ++ Δ) ℓ ∧
          y = siteRay b ℓ (principalSubst hMGU H a.1 z) := by
  obtain ⟨o, a, x, hk, hr, hx, hfree, rfl⟩ := frozenContraction_ray_origin hMGU H hy
  obtain ⟨b, ℓ, z, rfl⟩ := cutUnion_siteVariableRays N₁ N₂ hx
  have hℓ : ¬ cutSites A w v ℓ := fun hℓ => by
    obtain ⟨c, x', hc, hd⟩ := gnet_coverage hap N₁ N₂ hx hℓ
    exact hfree c x' hc hd
  refine ⟨o, a, b, ℓ, z, hk, hr, hx, hℓ, site_of_outside N₁ N₂ hx hℓ, ?_⟩
  rw [subst_siteRay]
  exact freezeRay_of_not_selected fun hs =>
    hℓ ((hasSelectedColour_siteRay_iff (plainTerm_principalSubst hMGU H a.1 z)).mp hs)

end Frozen

/-! ## The fusion, for `GNet.comp` -/

section Fusion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) (N₁ : GNet ((A, w) :: Γ))
  (N₂ : GNet ((A.dual, v) :: Δ))

/-- **The composite of two G-nets is the fusion of their blocks**: `GNet.comp` is `~ps` the
frozen contraction of the union at the interface, whose stars are one per component, with exactly
the rays of the component's blocks outside the interface, each under the principal substitution,
whose images are variables merged exactly along the cut links. -/
theorem gnetComp_fusedBlocks :
    ∃ (M : Nat)
      (H : SolvableForest (cutUnion A w v N₁.stars N₂.stars) (siteColours (cutSites A w v)) M),
      PlainSiteEquivalent (GNet.comp hMGU hap N₁ N₂).stars
          (frozenContraction hMGU (cutSites A w v) (cutUnion A w v N₁.stars N₂.stars)) ∧
        (∀ o' : (contracted hMGU (cutUnion A w v N₁.stars N₂.stars)
            (siteColours (cutSites A w v))).Occurrence,
          ∃ o, contractedOccurrence hMGU (forestClass H o) = o') ∧
        (∀ o o' : (cutUnion A w v N₁.stars N₂.stars).Occurrence,
          contractedOccurrence hMGU (forestClass H o) =
              contractedOccurrence hMGU (forestClass H o') ↔
            (cutUnion A w v N₁.stars N₂.stars).LinkReach (siteColours (cutSites A w v))
              o.val o'.val) ∧
        (∀ {a : Nat × Nat} {b : Bool} {ℓ : StableSite} {z : Nat}
          (hx : (cutUnion A w v N₁.stars N₂.stars).rayRef a.1 a.2 = some (siteRay b ℓ (.var z))),
          ¬ cutSites A w v ℓ → ∃ p,
            (frozenContraction hMGU (cutSites A w v) (cutUnion A w v N₁.stars N₂.stars)).rayRef
                (forestClass H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩).val.val.natCode p =
              some (siteRay b ℓ (principalSubst hMGU H a.1 z))) ∧
        (∀ {k p : Nat} {y : Term signature},
          (frozenContraction hMGU (cutSites A w v)
            (cutUnion A w v N₁.stars N₂.stars)).rayRef k p = some y →
            ∃ (o : (cutUnion A w v N₁.stars N₂.stars).Occurrence) (a : Nat × Nat) (b : Bool)
              (ℓ : StableSite) (z : Nat), (forestClass H o).val.val.natCode = k ∧
              (cutUnion A w v N₁.stars N₂.stars).LinkReach (siteColours (cutSites A w v))
                o.val a.1 ∧
              (cutUnion A w v N₁.stars N₂.stars).rayRef a.1 a.2 = some (siteRay b ℓ (.var z)) ∧
              ¬ cutSites A w v ℓ ∧ placedSites (Γ ++ Δ) ℓ ∧
              y = siteRay b ℓ (principalSubst hMGU H a.1 z)) ∧
        (∀ (o : (cutUnion A w v N₁.stars N₂.stars).Occurrence) (z : Nat),
          ∃ y, principalSubst hMGU H o.val z = .var y) ∧
        ∀ {o o' : (cutUnion A w v N₁.stars N₂.stars).Occurrence},
          (cutUnion A w v N₁.stars N₂.stars).LinkReach (siteColours (cutSites A w v))
              o.val o'.val →
            ∀ u u', principalSubst hMGU H o.val u = principalSubst hMGU H o'.val u' ↔
              Merged
                (VariableLink (cutUnion A w v N₁.stars N₂.stars) (siteColours (cutSites A w v)))
                (o.val, u) (o'.val, u') := by
  have hX := (N₁.signTested (placedApart_cutLeft hap)).1
  have hY := (N₂.signTested (placedApart_cutRight hap)).1
  obtain ⟨⟨M, H⟩, e⟩ := wiredCut_contraction hMGU hap hX hY
  have hR : SiteVariableRays (cutUnion A w v N₁.stars N₂.stars) := cutUnion_siteVariableRays N₁ N₂
  have hB := siteColours_le_selectStable (cutSites A w v)
  have hps : PlainSiteEquivalent (erasePlain (GNet.comp hMGU hap N₁ N₂).stars)
      (erasePlain (frozenContraction hMGU (cutSites A w v)
        (cutUnion A w v N₁.stars N₂.stars))) :=
    (GNet.comp_erasedEquivalent hMGU hap N₁ N₂).trans (ErasedEquivalent.of_equivalent e)
  have hnp : ∀ {k p : Nat} {x : Term signature}, (frozenContraction hMGU (cutSites A w v)
      (cutUnion A w v N₁.stars N₂.stars)).rayRef k p = some x → ¬ PlainTerm x := fun hy => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := gnet_frozen_rays hMGU hap N₁ N₂ H hy
    exact siteRay_not_plain
  rw [(GNet.comp hMGU hap N₁ N₂).erased,
    erasePlain_eq_self_of_not_plain fun _ _ _ hx => hnp hx] at hps
  exact ⟨M, H, hps, (contracted_one_star_per_component hMGU H).1,
    (contracted_one_star_per_component hMGU H).2,
    fun hx hℓ => frozenContraction_free_ray hMGU H hx hℓ,
    fun hy => gnet_frozen_rays hMGU hap N₁ N₂ H hy, principalSubst_var hMGU H hR hB,
    fun hr u u' => principalSubst_eq_iff_merged hMGU H hR hB hr u u'⟩

end Fusion

end TranscendentalSyntax.MLL.LocalisedStellar
