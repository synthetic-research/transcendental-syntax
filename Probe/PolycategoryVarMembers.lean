import Probe.PolycategoryGradedStar

/-!
# Probe (research only, #58 C3): members with variable payloads, and every degree (P9 d′, step 7)

Track P. Every result is [Lean], except the one marked [hand].

**Sufficiency** (`placed_of_varSide`). Let `Θ` be an apart placement and `Φ` a constellation, and
erase its plain rays first, `Ψ = E Φ` (membership does not see them, `placed_sameErased_iff`).
Suppose that
- (a) every ray of `Ψ` is a site ray of the members' sign at a leaf of `Θ`, at most one at each
  leaf (`VehicleSide`), and every leaf is held (`VarSide.cover`);
- (b) every payload is a variable (`VarPayloads`);
- (c) in each star, two rays with one variable for payload sit at leaves of one atom index, and
  they are not both positive unless they are one ray (`VarClasses`);
- (d) every star holds a site (`VarSide.holds`);
- (e) the star partition is a tree with every union of witness partitions of the duals
  (`VarSide.tree`), as `placed_starPartition_orth` gives it for members.
Then `Φ` is a member of `Θ`. There is no nonemptiness hypothesis: (e) asks for a vertex. The proof
is that of `fusedStar_orthogonal` (`varSide_orthogonal`), with the freedom of any star satisfying
(c) (`varStar_free`): a variable takes the value `i·g` received at its positive ray, if that ray
is linked, and otherwise `i·r` for the index `i` of its leaves. The tree is the placement partition
theorem's (`placed_partition_tree`), from (e). No lemma is generalised: by (a) the member is a
vehicle side, as `testStar_free` and the frame lemmas ask.

**The sign-tested members** (`signTested_iff_varSide`). Under (c), `Φ` is a member that passes the
sign test exactly when (a), (b), (d) and (e) hold and the stars of `Ψ` are polar conflicts. From
right to left it is sufficiency, with admissibility from (a) (`VarSide.isAdmissibleArrow`) and
`signTest_of_polar`; from left to right, the facts of members (`varSide_of_signTested`). The empty
placement is no exception: (e) fails there, and nothing is sign-tested there.
- [hand] Every sign-tested member satisfies (c), so the characterisation holds without it. Take the
  test made of patterned witnesses of the duals (`exists_formulaWitness_patterned`, a test by
  `interp_dual`): `i·g` at a positive leaf of `Xᵢ`, `g` ground and chosen per leaf, and `i·X` at a
  negative one. Two rays of one star with the variable `z`, at leaves of indices `i ≠ j`, ask `z` to
  be `i·_` and `j·_`; both positive at leaves of one index, with two different `g`, they ask it to
  be two ground terms. The union is a tree (`placed_test_tree`), so it has no class. Not
  formalised: it needs these tests at a placement, and the substitutions of one class.

**The degree-`1` star** (`oddStar_signTestedAt`): `[+0(x), −1(x), +2(y)]` over `⊢ Xᵢ, Xᵢ^⊥, Xⱼ`,
the wire of `Xᵢ` with a ray at `Xⱼ` alone, satisfies (a)–(e) and is a polar conflict, so it is in
`P_1`. Its tree comes from `orth_of_literals`: on a placement of literals the family's blocks are
single sites (`dualWitFamily_singletons`), and one block holding every site is a tree with them.

**Every degree** (`exists_hom_degree`, `hom_degree_iff`): Shulman's hom-set of the sign-tested
arrows over `Γ` is inhabited for some `Γ` of degree `d` exactly when `d ≥ 0`. Odd degrees `2k + 3`
compose the degree-`1` star with the even family of `exists_hom_even_succ`.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
`hMGU` only where the cut executes: the hom-sets and their elements.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open SitePartition (Part Tree Orth Dom wit_basic)
open ProbeResidual (erasePlain rayRef_keepRays)
open ProbeFormulaAssociativity (DualWitFamily exists_dualWitFamily placed_starPartition_orth
  placed_holdsSite)
open ProbeBlockDecomposition (placed_partition_tree dualWitFamily_basic)

/-! ## The conditions -/

section Conditions

/-- **Conditions (a), (b), (d) and (e)**, for a constellation `Ψ` with no plain ray, over `Θ`. -/
structure VarSide (Θ : Placement) (Ψ : RawConstellation signature) : Prop where
  /-- Its support is finite. -/
  support : ∃ N, Ψ.SupportBelow N
  /-- (a) Every ray is a site ray of the members' sign at a leaf, at most one at each leaf. -/
  side : VehicleSide Ψ (placedSites Θ) (placedSign Θ)
  /-- (a) Every leaf is held. -/
  cover : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Ψ (placedSign Θ) k ℓ
  /-- (b) Every payload is a variable. -/
  vars : VarPayloads Ψ
  /-- (d) Every star holds a site. -/
  holds : ∀ k, (Ψ k).isSome → ∃ ℓ, HoldsSite Ψ (placedSign Θ) k ℓ
  /-- (e) The star partition is a tree with every union of witness partitions of the duals. -/
  tree : ∀ N, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
    Orth N (DualWitFamily Θ) (starPartition Ψ (placedSign Θ))

/-- **Condition (c)**: in each star, two rays with one variable for payload sit at leaves of one
atom index, and they are not both positive unless they are one ray. -/
def VarClasses (Θ : Placement) (Ψ : RawConstellation signature) : Prop :=
  ∀ {k p p' : Nat} {b b' : Bool} {ℓ ℓ' : StableSite} {z : Nat},
    Ψ.rayRef k p = some (siteRay b ℓ (.var z)) → Ψ.rayRef k p' = some (siteRay b' ℓ' (.var z)) →
      (∃ i, PlacedAtom Θ ℓ i ∧ PlacedAtom Θ ℓ' i) ∧ (b = true → b' = true → p = p')

variable {Θ : Placement} {Ψ : RawConstellation signature}

theorem VarSide.located (h : VarSide Θ Ψ) : Located (placedSites Θ) Ψ :=
  let ⟨_, hM⟩ := h.support
  (h.side.universe hM).2

/-- **(e) gives a site**: a tree has a vertex. -/
theorem VarSide.exists_site (hΘ : PlacedApart Θ) (h : VarSide Θ Ψ) : ∃ ℓ, placedSites Θ ℓ := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  obtain ⟨W, hW⟩ := exists_dualWitFamily Θ
  obtain ⟨x, hx⟩ := (h.tree N hN W hW).nonempty
  rcases hx with hx | hx
  · exact ⟨x, (dualWitFamily_basic hΘ hW).2.1 x hx⟩
  · exact ⟨x, h.located.mem_of_starPartition hx⟩

end Conditions

/-! ## The freedom of a star satisfying (c) -/

section Freedom

variable {Θ : Placement} {V T : RawConstellation signature}

/-- **A star satisfying (c) is free at its inputs** (`fused_free`, for any such star). A variable
with a linked positive ray takes the value `i·g` received there; another one takes `i·r`, for the
index `i` of its leaves and a ground plain `r`. By (c) the first is unique, and the index is that of
every leaf of the variable. -/
theorem varStar_free (hΘ : PlacedApart Θ)
    (hX : ∀ {k p : Nat} {x : Term signature}, V.rayRef k p = some x →
      ∃ b ℓ z, x = siteRay b ℓ (.var z))
    (hc : VarClasses Θ V) (j : Nat) (f : Nat → Term signature)
    (hf : ∀ q, PositiveRef (frame V T) (2 * j, q) →
      (frame V T).HasPartner selectStable (2 * j, q) →
        AdmissibleValue Θ (frame V T) (2 * j, q) (f q)) :
    ∃ θ, (frame V T).SolvesStar selectStable (PositiveRef (frame V T))
      (AdmissibleValue Θ (frame V T)) (2 * j) f θ := by
  classical
  have refV : ∀ {q : Nat} {x : Term signature}, (frame V T).rayRef (2 * j) q = some x →
      V.rayRef j q = some x := fun {q x} h => by
    rw [RawConstellation.rayRef_disjointUnion] at h
    simpa only [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega, ↓reduceIte] using h
  -- the value received at the linked positive ray of a variable
  let Pre : Nat → Term signature → Prop := fun z u => ∃ q ℓ i g,
    V.rayRef j q = some (siteRay true ℓ (.var z)) ∧
      (frame V T).HasPartner selectStable (2 * j, q) ∧ PlacedAtom Θ ℓ i ∧ Term.Ground g ∧
      PlainTerm g ∧ f q = .app (.plain ℓ.colour) (fun _ => dot (indexTerm i) g) ∧
      u = dot (indexTerm i) g
  -- otherwise `i·r`, for the index `i` of a leaf of the variable
  let Def : Nat → Term signature → Prop := fun z u => ∃ p b ℓ i,
    V.rayRef j p = some (siteRay b ℓ (.var z)) ∧ PlacedAtom Θ ℓ i ∧
      u = dot (indexTerm i) (indexTerm 0)
  obtain ⟨θ, hθ⟩ : ∃ θ : Nat → Term signature, ∀ z, θ z =
      if h : ∃ u, Pre z u then h.choose else if h' : ∃ u, Def z u then h'.choose else .var z :=
    ⟨_, fun _ => rfl⟩
  have hpre : ∀ z, (∃ u, Pre z u) → Pre z (θ z) := fun z h => by
    rw [hθ z, dite_eq_left h]
    exact h.choose_spec
  have hdef : ∀ z, ¬ (∃ u, Pre z u) → (∃ u, Def z u) → Def z (θ z) := fun z h h' => by
    rw [hθ z, dite_eq_right h, dite_eq_left h']
    exact h'.choose_spec
  refine ⟨θ, fun q x hx hq hp => ?_, fun p x hx _ _ => ?_⟩
  · have hxV := refV hx
    obtain ⟨b, ℓ, z, rfl⟩ := hX hxV
    obtain ⟨b₁, ℓ₁, t₁, i, g, h₁, hi, hg, hgp, hfq⟩ := hf q hq hp
    obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj (Option.some.inj (hx.symm.trans h₁))
    obtain ⟨ℓ', t', hq'⟩ := hq
    obtain ⟨rfl, -, -⟩ := siteRay_inj (Option.some.inj (hx.symm.trans hq'))
    obtain ⟨q₂, ℓ₂, i₂, g₂, h₂, -, -, -, -, hf₂, hu⟩ :=
      hpre z ⟨_, q, ℓ, i, g, hxV, hp, hi, hg, hgp, hfq, rfl⟩
    obtain rfl : q = q₂ := (hc hxV h₂).2 rfl rfl
    obtain ⟨-, rfl, -⟩ := siteRay_inj (Option.some.inj (hxV.symm.trans h₂))
    rw [subst_underlying_siteRay _ _ _ (.var z), hf₂]
    exact congrArg _ (funext fun _ => hu)
  · have hxV := refV hx
    obtain ⟨b, ℓ, z, rfl⟩ := hX hxV
    obtain ⟨⟨i₀, hi₀, -⟩, -⟩ := hc hxV hxV
    by_cases h : ∃ u, Pre z u
    · obtain ⟨q₁, ℓ₁, i₁, g₁, h₁, -, hi₁, hg₁, hgp₁, -, hu⟩ := hpre z h
      obtain ⟨⟨i', h₁', h₂'⟩, -⟩ := hc h₁ hxV
      obtain rfl : i₁ = i' := placedAtom_unique hΘ hi₁ h₁'
      refine ⟨b, ℓ, .var z, i₁, g₁, hx, h₂', hg₁, hgp₁, ?_⟩
      rw [subst_underlying_siteRay _ _ _ (.var z)]
      exact congrArg _ (funext fun _ => hu)
    · obtain ⟨p₂, b₂, ℓ₂, i₂, h₂, hi₂, hu⟩ := hdef z h ⟨_, p, b, ℓ, i₀, hxV, hi₀, rfl⟩
      obtain ⟨⟨i', h₁', h₂'⟩, -⟩ := hc h₂ hxV
      obtain rfl : i₂ = i' := placedAtom_unique hΘ hi₂ h₁'
      refine ⟨b, ℓ, .var z, i₂, indexTerm 0, hx, h₂', ground_indexTerm 0, plainTerm_indexTerm 0,
        ?_⟩
      rw [subst_underlying_siteRay _ _ _ (.var z)]
      exact congrArg _ (funext fun _ => hu)

end Freedom

/-! ## Sufficiency -/

section Sufficiency

variable {Θ : Placement} {Ψ Φ : RawConstellation signature}

/-- **A constellation satisfying (a)–(e) is orthogonal to every test of the placement**: the proof
of `fusedStar_orthogonal`. The frame is site-matched (`siteMatched_of_varPayloads`); its partitions
are a tree, by the placement partition theorem from (e); the member's stars are free by (c)
(`varStar_free`) and the test's by `testStar_free`, so one substitution per star solves the links;
and a solved tree has one class. -/
theorem varSide_orthogonal (hΘ : PlacedApart Θ) (h : VarSide Θ Ψ) (hc : VarClasses Θ Ψ)
    {T : RawConstellation signature} (hT : placedTests Θ T) :
    Orthogonal (placedSites Θ) Ψ T := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  obtain ⟨M, hM⟩ := h.support
  have hV := h.side
  have hX : ∀ {k p : Nat} {x : Term signature}, Ψ.rayRef k p = some x →
      ∃ b ℓ z, x = siteRay b ℓ (.var z) := fun {k p x} hx => by
    obtain ⟨ℓ, w, -, -, rfl⟩ := hV.isSiteRay hx
    obtain ⟨z, rfl⟩ := h.vars hx
    exact ⟨_, ℓ, z, rfl⟩
  obtain ⟨pT, uT, fT, sT⟩ := placedTests_facts Θ hΘ hN hT
  have H := siteMatched_of_varPayloads hV hX pT hN
  -- the tree, from (e)
  obtain ⟨ℓ₀, hℓ₀⟩ := h.exists_site hΘ
  obtain ⟨k₀, hk₀⟩ := h.cover ℓ₀ hℓ₀
  have t := placed_partition_tree hΘ hN fT (isPart_starPartition H.uniqueA)
    (fun ℓ h' => h.located.mem_of_starPartition h') (h.tree N hN)
    ⟨ℓ₀, .inr (starPartition_self hk₀)⟩
  have hac := H.dependencyAcyclic t.symm.forest
  have hreach := H.linkReach t.symm.connected h.holds sT
  -- the payloads, from (b) and (c)
  have hone : (frame Ψ T).AtMostOnePartner selectStable := frame_atMostOnePartner hV pT
  have hl : Located (placedSites Θ) (frame Ψ T) := frame_located hV pT
  obtain ⟨NT, hNT⟩ := uT.1.1
  have hsupp := ProofStructure.supportBelow_disjointUnion hM hNT
  have hfree : ∀ k, ((frame Ψ T) k).isSome → ∀ f : Nat → Term signature,
      (∀ q, PositiveRef (frame Ψ T) (k, q) → (frame Ψ T).HasPartner selectStable (k, q) →
        AdmissibleValue Θ (frame Ψ T) (k, q) (f q)) →
      ∃ θ, (frame Ψ T).SolvesStar selectStable (PositiveRef (frame Ψ T))
        (AdmissibleValue Θ (frame Ψ T)) k f θ := by
    intro k _ f hf
    by_cases e : k % 2 = 0
    · rw [show k = 2 * (k / 2) by omega] at hf ⊢
      exact varStar_free hΘ hX hc (k / 2) f hf
    · rw [show k = 2 * (k / 2) + 1 by omega] at hf ⊢
      exact testStar_free hΘ hV hT pT (k / 2) f hf
  obtain ⟨κ, hκ⟩ := RawConstellation.exists_linksSolvedBySubstitutions_of_oriented hsupp hone hac
    (PositiveRef (frame Ψ T)) (AdmissibleValue Θ (frame Ψ T))
    (fun _ _ h => positiveRef_iff_of_linkedRefs hl h)
    (fun _ _ h _ _ hu => admissibleValue_of_linkedRefs hl h hu) hfree
  have ho : ((frame Ψ T) (2 * k₀)).isSome := by
    show (Ψ.disjointUnion T (2 * k₀)).isSome
    rw [RawConstellation.disjointUnion_even]
    obtain ⟨p, t', hp⟩ := hk₀
    exact RawConstellation.isSome_of_rayRef hp
  have hsc := singleClass_of_solvedTreeBySubstitutions hsupp hone hac ⟨⟨_, ho⟩⟩ hreach hκ
  exact ⟨⟨⟨⟨_, hsupp⟩, hone, hsc.finiteClasses⟩, hl⟩, hsc⟩

/-- **Sufficiency, with no plain ray**: a constellation satisfying (a)–(e) is a member. -/
theorem placed_of_varSide_noPlain (hΘ : PlacedApart Θ) (h : VarSide Θ Ψ) (hc : VarClasses Θ Ψ) :
    placed Θ Ψ :=
  let ⟨_, hM⟩ := h.support
  ⟨h.side.universe hM, fun _ hT => (varSide_orthogonal hΘ h hc hT).symm⟩

/-- **Sufficiency**: if `Φ` without its plain rays satisfies (a)–(e), `Φ` is a member. -/
theorem placed_of_varSide (hΘ : PlacedApart Θ) (h : VarSide Θ (erasePlain Φ))
    (hc : VarClasses Θ (erasePlain Φ)) : placed Θ Φ :=
  (placed_sameErased_iff (sameErased_erasePlain Φ) Θ).mpr (placed_of_varSide_noPlain hΘ h hc)

/-- **(a) makes a member an admissible arrow**: at each leaf it has the ray of the members' sign,
and no other. -/
theorem VarSide.isAdmissibleArrow (hΘ : PlacedApart Θ) (h : VarSide Θ Ψ) (hm : placed Θ Ψ) :
    IsAdmissibleArrow Θ Ψ := by
  refine ⟨⟨hΘ, hm⟩, fun C hC => ProbeFrozenCut.admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => ?_⟩
  rw [← placedSign_eq_leafSign hΘ hC hℓ]
  constructor
  · rintro ⟨k, p, t, hr⟩
    obtain ⟨ℓ', w, -, -, e⟩ := h.side.isSiteRay hr
    obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
    rfl
  · rintro rfl
    obtain ⟨k, p, t, hr⟩ := h.cover ℓ ⟨C, hC, hℓ⟩
    exact ⟨k, p, t, hr⟩

/-- **With polar conflicts it is sign-tested** (`signTest_of_polar`). -/
theorem signTested_of_varSide (hΘ : PlacedApart Θ) (h : VarSide Θ (erasePlain Φ))
    (hc : VarClasses Θ (erasePlain Φ)) (hp : PolarConflict (erasePlain Φ)) : SignTested Θ Φ := by
  have hm := placed_of_varSide_noPlain hΘ h hc
  have hT := signTest_of_polar hΘ (h.isAdmissibleArrow hΘ hm) h.vars hp
  have e := sameErased_erasePlain Φ
  exact ⟨(placed_sameErased_iff e Θ).mpr hm, (orthogonal_sameErased_iff e _ _).mpr hT⟩

/-- **A sign-tested member satisfies (a), (b), (d) and (e)**, and its stars are polar conflicts,
once its plain rays are erased. -/
theorem varSide_of_signTested (hΘ : PlacedApart Θ) (h : SignTested Θ Φ) :
    VarSide Θ (erasePlain Φ) ∧ PolarConflict (erasePlain Φ) := by
  have e := sameErased_erasePlain Φ
  have hm : placed Θ (erasePlain Φ) := (placed_sameErased_iff e Θ).mp h.1
  have hT : Orthogonal (placedSites Θ) (signTest Θ) (erasePlain Φ) :=
    (orthogonal_sameErased_iff e _ _).mp h.2
  have hne : Θ ≠ [] := by
    rintro rfl
    exact not_signTested_nil h
  have ha := isAdmissibleArrow_of_signTest hΘ hm hT
  have hu := placed_atMostOneRayPerSite hΘ hm
  obtain ⟨hcov, -⟩ := colourNoClass_of_placedTest hΘ hm hT
  refine ⟨⟨hm.1.1.1, ⟨fun {k p x} hx => ?_, fun hx hx' => hu.eq hx hx'⟩, fun ℓ hℓ => ?_,
    varPayloads_of_signTest hΘ hm hT, fun k hk => placed_holdsSite hΘ hne hm hk,
    fun N hN => placed_starPartition_orth hΘ hne hN hm⟩, polarConflict_of_signTest hΘ hm hT⟩
  · rcases hm.1.2 _ _ _ hx with ⟨b, ℓ, w, hℓ, hw, rfl⟩ | hpl
    · exact ⟨ℓ, w, hℓ, hw, by rw [(sign_of_admissible hΘ ha hx).1]⟩
    · exact absurd hpl (rayRef_keepRays hx).1
  · obtain ⟨k, p, t, hr, -⟩ := hcov ℓ hℓ
    exact ⟨k, p, t, hr⟩

/-- **The sign-tested members, under (c)**: `Φ` is a member that passes the sign test exactly when
`E Φ` satisfies (a), (b), (d) and (e) and its stars are polar conflicts. Every placement; that
every sign-tested member satisfies (c) is [hand] (the header). -/
theorem signTested_iff_varSide (hΘ : PlacedApart Θ) (hc : VarClasses Θ (erasePlain Φ)) :
    SignTested Θ Φ ↔ VarSide Θ (erasePlain Φ) ∧ PolarConflict (erasePlain Φ) :=
  ⟨varSide_of_signTested hΘ, fun ⟨h, hp⟩ => signTested_of_varSide hΘ h hc hp⟩

end Sufficiency

/-! ## Placements of literals -/

section Literals

variable {Θ : Placement}

/-- **On a placement of literals the family's blocks are single sites.** -/
theorem dualWitFamily_singletons : ∀ {Θ : Placement} {W : Part},
    (∀ c ∈ Θ, ∀ ℓ ℓ', formulaSites c.1 c.2 ℓ → formulaSites c.1 c.2 ℓ' → ℓ = ℓ') →
      DualWitFamily Θ W → ∀ x y, W x y → x = y
  | [], _, _, h, _, _, hxy => by
      change _ = SitePartition.empty at h
      subst h
      exact hxy.elim
  | (C, w) :: Θ, _, hl, ⟨W₁, W₂, h₁, h₂, e⟩, x, y, hxy => by
      subst e
      obtain ⟨p₁, d₁, -⟩ := wit_basic h₁
      rw [SitePartition.sites_dual] at d₁
      rcases hxy with h | h
      · exact hl _ List.mem_cons_self x y (d₁ x (p₁.left h)) (d₁ y (p₁.right h))
      · exact dualWitFamily_singletons (fun c hc => hl c (List.mem_cons_of_mem _ hc)) h₂ x y h

/-- **One block holding every site is a tree with the family**, on a placement of literals: a star
graph around the block. -/
theorem orth_of_literals (hΘ : PlacedApart Θ)
    (hlit : ∀ c ∈ Θ, ∀ ℓ ℓ', formulaSites c.1 c.2 ℓ → formulaSites c.1 c.2 ℓ' → ℓ = ℓ')
    {Q : Part} (hQ : ∀ x y, Q x y ↔ placedSites Θ x ∧ placedSites Θ y) {ℓ₀ : StableSite}
    (hℓ₀ : placedSites Θ ℓ₀) (N : Nat) : Orth N (DualWitFamily Θ) Q := by
  intro W hW
  have hdom : ∀ x, Dom Q W x → placedSites Θ x := fun x hx =>
    hx.elim (fun h => ((hQ x x).mp h).1) (fun h => (dualWitFamily_basic hΘ hW).2.1 x h)
  exact (show Tree N Q W from ⟨forest_of_singletons (dualWitFamily_singletons hlit hW),
    fun x y hx hy => .left ((hQ x y).mpr ⟨hdom x hx, hdom y hy⟩),
    ⟨ℓ₀, .inl ((hQ ℓ₀ ℓ₀).mpr ⟨hℓ₀, hℓ₀⟩)⟩⟩).symm

end Literals

/-! ## The degree-1 star -/

section Odd

/-- **The sequent `⊢ Xᵢ, Xᵢ^⊥, Xⱼ`**, of degree `1`. -/
abbrev oddSequent (i j : Nat) : List Formula := [.atom i, .negAtom i, .atom j]

/-- **Its root placement**, written out. -/
abbrev oddPlacement (i j : Nat) : Placement :=
  [(.atom i, (0, [])), (.negAtom i, (1, [])), (.atom j, (2, []))]

/-- **The rays of the degree-`1` star**: `+0(x), −1(x), +2(y)`. -/
def oddRay : Nat → Term signature
  | 0 => siteRay true (rootSite 0) (.var 0)
  | 1 => siteRay false (rootSite 1) (.var 0)
  | _ => siteRay true (rootSite 2) (.var 1)

/-- **The degree-`1` star** `[+0(x), −1(x), +2(y)]`: the axiom wire of `Xᵢ`, and a ray at `Xⱼ`
alone. -/
def oddStar : RawConstellation signature :=
  RawConstellation.ofList [⟨3, fun p => oddRay p.val⟩]

theorem oddStar_rayRef {k p : Nat} {x : Term signature} :
    oddStar.rayRef k p = some x ↔ k = 0 ∧ p < 3 ∧ x = oddRay p := by
  unfold oddStar RawConstellation.rayRef RawConstellation.ofList
  constructor
  · intro h
    cases k with
    | zero =>
        simp only [List.getElem?_cons_zero] at h
        by_cases hp : p < 3
        · simp only [hp, ↓reduceDIte, Option.some.injEq] at h
          exact ⟨rfl, hp, h.symm⟩
        · simp [hp] at h
    | succ k => simp at h
  · rintro ⟨rfl, hp, rfl⟩
    simp [hp]

theorem oddRay_cases {p : Nat} (hp : p < 3) :
    (p = 0 ∧ oddRay p = siteRay true (rootSite 0) (.var 0)) ∨
      (p = 1 ∧ oddRay p = siteRay false (rootSite 1) (.var 0)) ∨
      (p = 2 ∧ oddRay p = siteRay true (rootSite 2) (.var 1)) := by
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

variable {i j : Nat}

theorem oddSites_iff {ℓ : StableSite} : placedSites (oddPlacement i j) ℓ ↔
    ℓ = rootSite 0 ∨ ℓ = rootSite 1 ∨ ℓ = rootSite 2 := by
  constructor
  · rintro ⟨c, hc, hℓ⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact .inl hℓ
    · exact .inr (.inl hℓ)
    · exact .inr (.inr hℓ)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩

theorem oddPlacement_apart (i j : Nat) : PlacedApart (oddPlacement i j) :=
  rootPlacement_apart (oddSequent i j) 0

theorem oddLiteral_zero : PlacedLiteral (oddPlacement i j) (rootSite 0) (.atom i) :=
  ⟨_, List.mem_cons_self, _, rfl, rfl, rfl⟩

theorem oddLiteral_one : PlacedLiteral (oddPlacement i j) (rootSite 1) (.negAtom i) :=
  ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl, rfl, rfl⟩

theorem oddLiteral_two : PlacedLiteral (oddPlacement i j) (rootSite 2) (.atom j) :=
  ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl, rfl, rfl⟩

/-- **The ray at each root has the members' sign there.** -/
theorem oddRay_sign {p : Nat} (hp : p < 3) : ∃ ℓ v, placedSites (oddPlacement i j) ℓ ∧
    oddRay p = siteRay (placedSign (oddPlacement i j) ℓ) ℓ (.var v) := by
  have h := oddPlacement_apart i j
  rcases oddRay_cases hp with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨_, 0, oddSites_iff.mpr (.inl rfl),
      by rw [e, placedSign_eq_literalSign h oddLiteral_zero]; rfl⟩
  · exact ⟨_, 0, oddSites_iff.mpr (.inr (.inl rfl)),
      by rw [e, placedSign_eq_literalSign h oddLiteral_one]; rfl⟩
  · exact ⟨_, 1, oddSites_iff.mpr (.inr (.inr rfl)),
      by rw [e, placedSign_eq_literalSign h oddLiteral_two]; rfl⟩

theorem oddRay_site {p : Nat} (hp : p < 3) {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : oddRay p = siteRay b ℓ t) : ℓ = rootSite p := by
  rcases oddRay_cases hp with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    rw [e] at h <;> exact (siteRay_inj h).2.1.symm

theorem oddStar_supportBelow : oddStar.SupportBelow 1 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simpa using this

/-- **The star holds each root.** -/
theorem oddStar_holdsSite {ℓ : StableSite} (hℓ : placedSites (oddPlacement i j) ℓ) :
    HoldsSite oddStar (placedSign (oddPlacement i j)) 0 ℓ := by
  have h := oddPlacement_apart i j
  rcases oddSites_iff.mp hℓ with rfl | rfl | rfl
  · refine ⟨0, .var 0, ?_⟩
    rw [placedSign_eq_literalSign h oddLiteral_zero]
    exact oddStar_rayRef.mpr ⟨rfl, by decide, rfl⟩
  · refine ⟨1, .var 0, ?_⟩
    rw [placedSign_eq_literalSign h oddLiteral_one]
    exact oddStar_rayRef.mpr ⟨rfl, by decide, rfl⟩
  · refine ⟨2, .var 1, ?_⟩
    rw [placedSign_eq_literalSign h oddLiteral_two]
    exact oddStar_rayRef.mpr ⟨rfl, by decide, rfl⟩

/-- **Its star partition is one block**, the three roots. -/
theorem oddStar_starPartition {x y : StableSite} :
    starPartition oddStar (placedSign (oddPlacement i j)) x y ↔
      placedSites (oddPlacement i j) x ∧ placedSites (oddPlacement i j) y := by
  have dom : ∀ {k : Nat} {ℓ : StableSite}, HoldsSite oddStar (placedSign (oddPlacement i j)) k ℓ →
      placedSites (oddPlacement i j) ℓ := fun {k ℓ} hℓ => by
    obtain ⟨p, t, h⟩ := hℓ
    obtain ⟨-, hp, e⟩ := oddStar_rayRef.mp h
    rw [oddRay_site hp e.symm]
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl
    · exact oddSites_iff.mpr (.inl rfl)
    · exact oddSites_iff.mpr (.inr (.inl rfl))
    · exact oddSites_iff.mpr (.inr (.inr rfl))
  exact ⟨fun ⟨_, hx, hy⟩ => ⟨dom hx, dom hy⟩,
    fun ⟨hx, hy⟩ => ⟨0, oddStar_holdsSite hx, oddStar_holdsSite hy⟩⟩

/-- **(a), (b), (d) and (e) for the degree-`1` star.** -/
theorem oddStar_varSide : VarSide (oddPlacement i j) oddStar where
  support := ⟨1, oddStar_supportBelow⟩
  side := by
    refine ⟨fun {k p x} hx => ?_, fun {ℓ k p k' p' w w'} hx hx' => ?_⟩
    · obtain ⟨rfl, hp, rfl⟩ := oddStar_rayRef.mp hx
      obtain ⟨ℓ, v, hℓ, e⟩ := oddRay_sign (i := i) (j := j) hp
      exact ⟨ℓ, .var v, hℓ, .var v, e⟩
    · obtain ⟨rfl, hp, e⟩ := oddStar_rayRef.mp hx
      obtain ⟨rfl, hp', e'⟩ := oddStar_rayRef.mp hx'
      have h₁ := oddRay_site hp e.symm
      have h₂ := oddRay_site hp' e'.symm
      rw [h₁] at h₂
      rw [rootSite_inj h₂]
  cover := fun _ hℓ => ⟨0, oddStar_holdsSite hℓ⟩
  vars := by
    intro k p b ℓ t hx
    obtain ⟨-, hp, e⟩ := oddStar_rayRef.mp hx
    obtain ⟨ℓ', v, -, e'⟩ := oddRay_sign (i := i) (j := j) hp
    rw [e'] at e
    exact ⟨v, (siteRay_inj e).2.2⟩
  holds := fun k hk => by
    obtain rfl : k = 0 := by
      have := oddStar_supportBelow k hk
      omega
    exact ⟨rootSite 0, oddStar_holdsSite (oddSites_iff.mpr (.inl rfl))⟩
  tree := fun N _ => orth_of_literals (oddPlacement_apart i j)
    (fun c hc ℓ ℓ' h h' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> exact h.trans h'.symm)
    (fun _ _ => oddStar_starPartition) (oddSites_iff.mpr (.inl rfl)) N

/-- **(c) for the degree-`1` star**: `x` at the leaves of `Xᵢ` and `Xᵢ^⊥`, positive once; `y` at the
leaf of `Xⱼ` alone. -/
theorem oddStar_varClasses : VarClasses (oddPlacement i j) oddStar := by
  have key : ∀ {p : Nat} {b : Bool} {ℓ : StableSite} {z : Nat},
      oddStar.rayRef 0 p = some (siteRay b ℓ (.var z)) →
        (z = 0 ∧ PlacedAtom (oddPlacement i j) ℓ i ∧ (b = true → p = 0)) ∨
          (z = 1 ∧ p = 2 ∧ PlacedAtom (oddPlacement i j) ℓ j) := fun {p b ℓ z} hx => by
    obtain ⟨-, hp, e⟩ := oddStar_rayRef.mp hx
    rcases oddRay_cases hp with ⟨rfl, e₀⟩ | ⟨rfl, e₀⟩ | ⟨rfl, e₀⟩ <;> rw [e₀] at e <;>
      obtain ⟨rfl, rfl, h⟩ := siteRay_inj e <;> cases h
    · exact .inl ⟨rfl, .inl oddLiteral_zero, fun _ => rfl⟩
    · exact .inl ⟨rfl, .inr oddLiteral_one, fun h => absurd h (by decide)⟩
    · exact .inr ⟨rfl, rfl, .inl oddLiteral_two⟩
  intro k p p' b b' ℓ ℓ' z hx hx'
  obtain ⟨rfl, -, -⟩ := oddStar_rayRef.mp hx
  rcases key hx with ⟨rfl, h₁, h₁'⟩ | ⟨rfl, rfl, h₁⟩ <;>
    rcases key hx' with ⟨h₂e, h₂, h₂'⟩ | ⟨h₂e, rfl, h₂⟩
  · exact ⟨⟨i, h₁, h₂⟩, fun hb hb' => (h₁' hb).trans (h₂' hb').symm⟩
  · cases h₂e
  · cases h₂e
  · exact ⟨⟨j, h₁, h₂⟩, fun _ _ => rfl⟩

/-- **The degree-`1` star is a polar conflict**: its rays at `Xᵢ` and `Xᵢ^⊥`. -/
theorem oddStar_polar : PolarConflict oddStar := fun k hk => by
  obtain rfl : k = 0 := by
    have := oddStar_supportBelow k hk
    omega
  exact ⟨0, 1, true, rootSite 0, rootSite 1, 0, oddStar_rayRef.mpr ⟨rfl, by decide, rfl⟩,
    oddStar_rayRef.mpr ⟨rfl, by decide, rfl⟩⟩

/-- **The degree-`1` star is a sign-tested arrow**, by sufficiency and `signTest_of_polar`. -/
theorem oddStar_signTestedOver (i j : Nat) :
    SignTestedOver (rootPlacement (oddSequent i j) 0) oddStar := by
  have hΘ := oddPlacement_apart i j
  have hm := placed_of_varSide_noPlain hΘ oddStar_varSide oddStar_varClasses
  have hs : VarSide (oddPlacement i j) oddStar := oddStar_varSide
  exact ⟨hΘ, hm, signTest_of_polar hΘ (hs.isAdmissibleArrow hΘ hm) hs.vars oddStar_polar⟩

/-- **It is in `P_1`**: `⊢ Xᵢ, Xᵢ^⊥, Xⱼ` has degree `1`. -/
theorem oddStar_signTestedAt (i j : Nat) :
    SignTestedAt 1 (rootPlacement (oddSequent i j) 0) oddStar :=
  ⟨rfl, (oddStar_signTestedOver i j).2⟩

end Odd

/-! ## Every degree -/

section Degrees

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every degree `d ≥ 0` has a sign-tested arrow**: the even ones by `exists_hom_even`; `1` the
degree-`1` star; `2k + 3` its composite along `X₀` with an arrow of degree `2(k + 1)`
(`exists_hom_even_succ`). -/
theorem exists_hom_degree (d : Nat) : ∃ Γ : List Formula, listDefect Γ = (d : Int) ∧
    Nonempty (Hom (signTestedOver_closed hMGU) Γ) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, d = 2 * k ∨ d = 2 * k + 1 := ⟨d / 2, by omega⟩
  · obtain ⟨Γ, hΓ, ha⟩ := exists_hom_even hMGU k
    exact ⟨Γ, by rw [hΓ]; omega, ha⟩
  · cases k with
    | zero =>
        exact ⟨oddSequent 0 0, rfl,
          ⟨(signTestedOver_closed hMGU).laws.cls (oddStar_signTestedOver 0 0)⟩⟩
    | succ k =>
        obtain ⟨Δ₁, Δ₂, hd, ⟨a⟩⟩ := exists_hom_even_succ hMGU 0 k
        have b : Hom (signTestedOver_closed hMGU)
            ([.atom 0] ++ (Formula.atom 0).dual :: [.atom 0]) :=
          (signTestedOver_closed hMGU).laws.cls (oddStar_signTestedOver 0 0)
        refine ⟨Δ₁ ++ Δ₂ ++ [.atom 0] ++ [.atom 0], ?_,
          ⟨homComp _ (.atom 0) (Ψ₁ := [.atom 0]) (Ψ₂ := [.atom 0]) b a⟩⟩
        rw [listDefect_homComp (.atom 0), hd]
        have h₁ : listDefect ([Formula.atom 0] ++ (Formula.atom 0).dual :: [.atom 0]) = 1 := rfl
        rw [h₁]
        omega

/-- **The degrees of the sign-tested arrows are exactly the integers `d ≥ 0`**: Shulman's hom-set
over some list of degree `d` is inhabited exactly when `d ≥ 0` (`listDefect_nonneg_of_hom`,
`exists_hom_degree`). -/
theorem hom_degree_iff (d : Int) : (∃ Γ : List Formula, listDefect Γ = d ∧
    Nonempty (Hom (signTestedOver_closed hMGU) Γ)) ↔ 0 ≤ d := by
  constructor
  · rintro ⟨Γ, rfl, ⟨a⟩⟩
    exact listDefect_nonneg_of_hom hMGU a
  · intro hd
    obtain ⟨Γ, hΓ, ha⟩ := exists_hom_degree hMGU d.toNat
    exact ⟨Γ, by rw [hΓ, Int.toNat_of_nonneg hd], ha⟩

end Degrees

end TranscendentalSyntax.MLL.ProbeMultiplicative
