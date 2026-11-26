import Experiments.LocalisedStellar.GradedStarPolycategory

/-!
# The localised stellar model: the sign-tested members by their variables, and every degree

**The sign-tested members of every apart placement**
(`signTested_iff_variableSide_variableClasses`). For every apart placement `Θ`, with `E` erasing the
plain rays:

  `SignTested Θ Φ ↔ VariableSide Θ (E Φ) ∧ VariableClasses Θ (E Φ) ∧ PolarConflict (E Φ)`.

It asks no prior membership, admissibility, count or `hMGU`, but it keeps the apartness of `Θ`
(`PlacedApart`). It characterises the members that pass the sign test, not membership in general,
and it is not a recogniser. In the localised stellar model ((V0) in #58, C3). Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library. The conditions, on `Ψ = E Φ`
(membership does not see the plain rays, `placed_erasedEquivalent_iff`):
- (a) every ray of `Ψ` is a site ray of the members' sign at a leaf of `Θ`, at most one at each
  leaf (`VehicleSide`), and every leaf is held (`VariableSide.cover`);
- (b) every payload is a variable (`VariablePayloads`);
- (c) in each star, two rays with one variable for payload sit at leaves of one atom index, and
  they are not both positive unless they are one ray (`VariableClasses`): each variable has at most
  one positive ray in each star. This is not linearity: it may have several negative ones;
- (d) every star holds a site (`VariableSide.holds`);
- (e) the star partition is a tree with every union of witness partitions of the duals
  (`VariableSide.tree`), as `placed_starPartition_orth` gives it for members.

**Sufficiency** (`placed_of_variableSide`): (a)–(e) make `Φ` a member of `Θ`. There is no
nonemptiness hypothesis: (e) asks for a vertex (`VariableSide.exists_site`). The proof is that of
`fusedStar_orthogonal` (`variableSide_orthogonal`), with the freedom of any star satisfying (c)
(`varStar_free`): a variable takes the value `i·g` received at its positive ray, if that ray is
linked, and otherwise `i·r` for the index `i` of its leaves. The tree is the placement partition
theorem's (`placed_partition_tree`), from (e). By (a) the member is a vehicle side, as
`testStar_free` and the frame lemmas ask. With polar conflicts the member passes the sign test
(`signTested_of_variableSide`), with admissibility from (a) (`VariableSide.isAdmissibleArrow`) and
`signTest_of_polar`.

**Necessity.** A sign-tested member satisfies (a), (b), (d) and (e), and its stars are polar
conflicts (`variableSide_of_signTested`). It satisfies (c) too (`variableClasses_of_signTested`,
over a nonempty placement; `variableClasses_erasePlain` for `E Φ`). The proof uses the patterned
test of the placement (`exists_patternedTest`): the patterned witnesses of the duals of its
formulas (`exists_formulaWitness_patterned`), side by side, a test by `interp_dual`. At every leaf
it has a ray of the tests' sign; at a leaf of `Xᵢ` its payload is the ground `i·g ℓ`, for any
ground plain `g` chosen per leaf, and at a leaf of `Xᵢ^⊥` it is `i·y`, `y` a variable. A
sign-tested member and this test make a one-class tree (`placed_test_oneClassTree`), so one
substitution per star solves its links. Every payload of the member is a variable, so every ray is
linked to the test's ray at its leaf, and the substitution of a star sends its variable `z` to
`i·u`, for the index `i` of each leaf where `z` sits, with `u = g ℓ` at a positive leaf `ℓ`
(`value_of_patterned`). Two indices of `z` are then one; and with `g` equal to `l·r` at one leaf
`ℓ` of `z` and to `r` elsewhere, a second positive leaf `ℓ'` of `z` would give `g ℓ = g ℓ'`. The
empty placement is no exception to the characterisation: (e) fails there, and nothing is
sign-tested there.

**The degree-`1` star** (`oddStar_signTestedAt`): `[+0(x), −1(x), +2(y)]` over `⊢ Xᵢ, Xᵢ^⊥, Xⱼ`
(`oddStar`, `oddSequent`), the wire of `Xᵢ` with a ray at `Xⱼ` alone, satisfies (a)–(e) and is a
polar conflict, so it is in `P_1`. Its tree comes from `orth_of_literals`: on a placement of
literals the family's blocks are single sites (`dualWitFamily_singletons`), and one block holding
every site is a tree with them.

**Every degree** (`exists_signTestedHom_degree`, `signTestedHom_degree_iff`), under `hMGU`:
Shulman's hom-set of the sign-tested arrows over `Γ` is inhabited for some `Γ` of degree `d` exactly
when `d ≥ 0`. The statement is existential over the lists: it does not say that every list of
nonnegative defect has a sign-tested arrow. The odd degrees `2k + 3` compose the degree-`1` star
with the even family of `exists_signTestedHom_even_succ`. In RST's model the conflict sector
inhabits only the nonnegative even degrees (`docs/rst-theorem-z.md`, §7, [derived]; see
`LocalisedStellar.GradedStarPolycategory`).

`hMGU` only where the cut executes: the hom-sets and their elements (`exists_signTestedHom_degree`,
`signTestedHom_degree_iff`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GradedStarPolycategory`, `LocalisedStellar.FusedWires` (the frame and the
freedom of a test star), `LocalisedStellar.StarPartitions` and `LocalisedStellar.FormulaInterfaces`
(the witnesses), through their theorems.

**Changes from the research proofs.** The statements and proofs of the probes
`Probe/PolycategoryVarMembers.lean` and `Probe/PolycategoryVarClasses.lean`, of branch
`research/c3-v0-profiles` at 2a1c06f (the first file is the same at `research/c3-v0-multiplicative`
97f7640), unchanged but for the names: `VarSide`, `VarClasses` and `VarPayloads` are
`VariableSide`, `VariableClasses` and `VariablePayloads` (and so in the names of their lemmas), and
`hom_degree_iff` and `exists_hom_degree` take the `signTestedHom_` prefix
(`signTestedHom_degree_iff`, `exists_signTestedHom_degree`).

Not ported: the conditional `signTested_iff_varSide`, with (c) as a hypothesis, which the
characterisation implies.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part Tree Dom Orth wit_basic single union without DualWitFamily
  exists_dualWitFamily dualWitFamily_basic forest_of_singletons)

open Classical

/-! ## The conditions -/

section Conditions

/-- **Conditions (a), (b), (d) and (e)**, for a constellation `Ψ` with no plain ray, over `Θ`. -/
structure VariableSide (Θ : Placement) (Ψ : RawConstellation signature) : Prop where
  /-- Its support is finite. -/
  support : ∃ N, Ψ.SupportBelow N
  /-- (a) Every ray is a site ray of the members' sign at a leaf, at most one at each leaf. -/
  side : VehicleSide Ψ (placedSites Θ) (placedSign Θ)
  /-- (a) Every leaf is held. -/
  cover : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Ψ (placedSign Θ) k ℓ
  /-- (b) Every payload is a variable. -/
  vars : VariablePayloads Ψ
  /-- (d) Every star holds a site. -/
  holds : ∀ k, (Ψ k).isSome → ∃ ℓ, HoldsSite Ψ (placedSign Θ) k ℓ
  /-- (e) The star partition is a tree with every union of witness partitions of the duals. -/
  tree : ∀ N, (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
    Orth N (DualWitFamily Θ) (starPartition Ψ (placedSign Θ))

/-- **Condition (c)**: in each star, two rays with one variable for payload sit at leaves of one
atom index, and they are not both positive unless they are one ray. -/
def VariableClasses (Θ : Placement) (Ψ : RawConstellation signature) : Prop :=
  ∀ {k p p' : Nat} {b b' : Bool} {ℓ ℓ' : StableSite} {z : Nat},
    Ψ.rayRef k p = some (siteRay b ℓ (.var z)) → Ψ.rayRef k p' = some (siteRay b' ℓ' (.var z)) →
      (∃ i, PlacedAtom Θ ℓ i ∧ PlacedAtom Θ ℓ' i) ∧ (b = true → b' = true → p = p')

variable {Θ : Placement} {Ψ : RawConstellation signature}

theorem VariableSide.located (h : VariableSide Θ Ψ) : Located (placedSites Θ) Ψ :=
  let ⟨_, hM⟩ := h.support
  (h.side.universe hM).2

/-- **(e) gives a site**: a tree has a vertex. -/
theorem VariableSide.exists_site (hΘ : PlacedApart Θ) (h : VariableSide Θ Ψ) :
    ∃ ℓ, placedSites Θ ℓ := by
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
    (hc : VariableClasses Θ V) (j : Nat) (f : Nat → Term signature)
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
theorem variableSide_orthogonal (hΘ : PlacedApart Θ) (h : VariableSide Θ Ψ)
    (hc : VariableClasses Θ Ψ)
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
theorem placed_of_variableSide_noPlain (hΘ : PlacedApart Θ) (h : VariableSide Θ Ψ)
    (hc : VariableClasses Θ Ψ) :
    placed Θ Ψ :=
  let ⟨_, hM⟩ := h.support
  ⟨h.side.universe hM, fun _ hT => (variableSide_orthogonal hΘ h hc hT).symm⟩

/-- **Sufficiency**: if `Φ` without its plain rays satisfies (a)–(e), `Φ` is a member. -/
theorem placed_of_variableSide (hΘ : PlacedApart Θ) (h : VariableSide Θ (erasePlain Φ))
    (hc : VariableClasses Θ (erasePlain Φ)) : placed Θ Φ :=
  (placed_erasedEquivalent_iff (erasedEquivalent_erasePlain Φ) Θ).mpr
      (placed_of_variableSide_noPlain hΘ h hc)

/-- **(a) makes a member an admissible arrow**: at each leaf it has the ray of the members' sign,
and no other. -/
theorem VariableSide.isAdmissibleArrow (hΘ : PlacedApart Θ) (h : VariableSide Θ Ψ)
    (hm : placed Θ Ψ) :
    IsAdmissibleArrow Θ Ψ := by
  refine ⟨⟨hΘ, hm⟩, fun C hC => admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => ?_⟩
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
theorem signTested_of_variableSide (hΘ : PlacedApart Θ) (h : VariableSide Θ (erasePlain Φ))
    (hc : VariableClasses Θ (erasePlain Φ)) (hp : PolarConflict (erasePlain Φ)) :
    SignTested Θ Φ := by
  have hm := placed_of_variableSide_noPlain hΘ h hc
  have hT := signTest_of_polar hΘ (h.isAdmissibleArrow hΘ hm) h.vars hp
  have e := erasedEquivalent_erasePlain Φ
  exact ⟨(placed_erasedEquivalent_iff e Θ).mpr hm, (orthogonal_erasedEquivalent_iff e _ _).mpr hT⟩

/-- **A sign-tested member satisfies (a), (b), (d) and (e)**, and its stars are polar conflicts,
once its plain rays are erased. -/
theorem variableSide_of_signTested (hΘ : PlacedApart Θ) (h : SignTested Θ Φ) :
    VariableSide Θ (erasePlain Φ) ∧ PolarConflict (erasePlain Φ) := by
  have e := erasedEquivalent_erasePlain Φ
  have hm : placed Θ (erasePlain Φ) := (placed_erasedEquivalent_iff e Θ).mp h.1
  have hT : Orthogonal (placedSites Θ) (signTest Θ) (erasePlain Φ) :=
    (orthogonal_erasedEquivalent_iff e _ _).mp h.2
  have hne : Θ ≠ [] := by
    rintro rfl
    exact not_signTested_nil h
  have ha := isAdmissibleArrow_of_signTest hΘ hm hT
  have hu := placed_atMostOneRayPerSite hΘ hm
  obtain ⟨hcov, -⟩ := colourNoClass_of_placedTest hΘ hm hT
  refine ⟨⟨hm.1.1.1, ⟨fun {k p x} hx => ?_, fun hx hx' => hu.eq hx hx'⟩, fun ℓ hℓ => ?_,
    variablePayloads_of_signTest hΘ hm hT, fun k hk => placed_holdsSite hΘ hne hm hk,
    fun N hN => placed_starPartition_orth hΘ hne hN hm⟩, polarConflict_of_signTest hΘ hm hT⟩
  · rcases hm.1.2 _ _ _ hx with ⟨b, ℓ, w, hℓ, hw, rfl⟩ | hpl
    · exact ⟨ℓ, w, hℓ, hw, by rw [(sign_of_admissible hΘ ha hx).1]⟩
    · exact absurd hpl (rayRef_keepRays hx).1
  · obtain ⟨k, p, t, hr, -⟩ := hcov ℓ hℓ
    exact ⟨k, p, t, hr⟩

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
theorem oddStar_variableSide : VariableSide (oddPlacement i j) oddStar where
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
theorem oddStar_variableClasses : VariableClasses (oddPlacement i j) oddStar := by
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
theorem oddStar_isSignTestedArrow (i j : Nat) :
    IsSignTestedArrow (rootPlacement (oddSequent i j) 0) oddStar := by
  have hΘ := oddPlacement_apart i j
  have hm := placed_of_variableSide_noPlain hΘ oddStar_variableSide oddStar_variableClasses
  have hs : VariableSide (oddPlacement i j) oddStar := oddStar_variableSide
  exact ⟨hΘ, hm, signTest_of_polar hΘ (hs.isAdmissibleArrow hΘ hm) hs.vars oddStar_polar⟩

/-- **It is in `P_1`**: `⊢ Xᵢ, Xᵢ^⊥, Xⱼ` has degree `1`. -/
theorem oddStar_signTestedAt (i j : Nat) :
    SignTestedAt 1 (rootPlacement (oddSequent i j) 0) oddStar :=
  ⟨rfl, (oddStar_isSignTestedArrow i j).2⟩

end Odd

/-! ## Every degree -/

section Degrees

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every degree `d ≥ 0` has a sign-tested arrow**: the even ones by
`exists_signTestedHom_even`; `1` the degree-`1` star; `2k + 3` its composite along `X₀` with an
arrow of degree `2(k + 1)` (`exists_signTestedHom_even_succ`). -/
theorem exists_signTestedHom_degree (d : Nat) : ∃ Γ : List Formula, listDefect Γ = (d : Int) ∧
    Nonempty (Hom hMGU (isSignTestedArrow_closed hMGU) Γ) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, d = 2 * k ∨ d = 2 * k + 1 := ⟨d / 2, by omega⟩
  · obtain ⟨Γ, hΓ, ha⟩ := exists_signTestedHom_even hMGU k
    exact ⟨Γ, by rw [hΓ]; omega, ha⟩
  · cases k with
    | zero =>
        exact ⟨oddSequent 0 0, rfl,
          ⟨(isSignTestedArrow_closed hMGU).laws.cls (oddStar_isSignTestedArrow 0 0)⟩⟩
    | succ k =>
        obtain ⟨Δ₁, Δ₂, hd, ⟨a⟩⟩ := exists_signTestedHom_even_succ hMGU 0 k
        have b : Hom hMGU (isSignTestedArrow_closed hMGU)
            ([.atom 0] ++ (Formula.atom 0).dual :: [.atom 0]) :=
          (isSignTestedArrow_closed hMGU).laws.cls (oddStar_isSignTestedArrow 0 0)
        refine ⟨Δ₁ ++ Δ₂ ++ [.atom 0] ++ [.atom 0], ?_,
          ⟨homComp hMGU _ (.atom 0) (Ψ₁ := [.atom 0]) (Ψ₂ := [.atom 0]) b a⟩⟩
        rw [listDefect_homComp (.atom 0), hd]
        have h₁ : listDefect ([Formula.atom 0] ++ (Formula.atom 0).dual :: [.atom 0]) = 1 := rfl
        rw [h₁]
        omega

/-- **The degrees of the sign-tested arrows are exactly the integers `d ≥ 0`**: Shulman's hom-set
over some list of degree `d` is inhabited exactly when `d ≥ 0` (`listDefect_nonneg_of_hom`,
`exists_signTestedHom_degree`). Existential over the lists: not every list of degree `d ≥ 0` need
have a sign-tested arrow. -/
theorem signTestedHom_degree_iff (d : Int) : (∃ Γ : List Formula, listDefect Γ = d ∧
    Nonempty (Hom hMGU (isSignTestedArrow_closed hMGU) Γ)) ↔ 0 ≤ d := by
  constructor
  · rintro ⟨Γ, rfl, ⟨a⟩⟩
    exact listDefect_nonneg_of_hom hMGU a
  · intro hd
    obtain ⟨Γ, hΓ, ha⟩ := exists_signTestedHom_degree hMGU d.toNat
    exact ⟨Γ, by rw [hΓ, Int.toNat_of_nonneg hd], ha⟩

end Degrees

/-! ## The patterned test of a placement -/

section Patterned

variable {g : StableSite → Term signature}

/-- **A patterned test of a placement**: the patterned witnesses of the duals of its formulas, side
by side. At every leaf it has a ray of the tests' sign; each of its site rays is at a leaf of a
formula `C` of the placement, with the payload pattern of the leaf's literal in `C^⊥`: `i·g ℓ` at a
leaf of `Xᵢ` in `C` (of `Xᵢ^⊥` in `C^⊥`), and `i·y`, `y` a variable, at a leaf of `Xᵢ^⊥`. -/
theorem exists_patternedTest (hg : ∀ ℓ, Term.Ground (g ℓ)) (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∀ Θ : Placement, PlacedApart Θ → ∃ T, placedTests Θ T ∧
      (∀ ℓ, placedSites Θ ℓ → ∃ k p x, T.rayRef k p = some (siteRay (!placedSign Θ ℓ) ℓ x)) ∧
      ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {x : Term signature},
        T.rayRef k p = some (siteRay b ℓ x) →
          ∃ C w L v, (C, w) ∈ Θ ∧ LiteralAt C.dual w ℓ L v ∧ PayloadPattern g ℓ L x
  | [], _ => ⟨emptyConstellation signature, rfl, fun _ ⟨_, hc, _⟩ => absurd hc List.not_mem_nil,
      fun {k p b ℓ x} hr => by
        have := RawConstellation.isSome_of_rayRef hr
        simp [emptyConstellation] at this⟩
  | (C, w) :: Θ, h => by
      obtain ⟨T', hT', hcov', hpat'⟩ := exists_patternedTest hg hgp Θ h.tail
      have hσ := hasLeafSigns_dual C w
      have I := interface_interp_of_hasLeafSigns C.dual w hσ
      obtain ⟨W, G, hw, hpat⟩ := exists_formulaWitness_patterned hg hgp C.dual w hσ
      have mW : tests C w W := by rw [← interp_dual]; exact (I.member hw).1
      refine ⟨W.disjointUnion T', ⟨W, T', mW, hT', rfl⟩, fun ℓ hℓ => ?_,
        fun {k p b ℓ x} hr => ?_⟩
      · rw [placedSites_cons] at hℓ
        rcases hℓ with hℓ | hℓ
        · obtain ⟨k, p, x, hx⟩ := I.witness_cover hw (by rw [formulaSites_dual]; exact hℓ)
          refine ⟨2 * k, p, x, ?_⟩
          rw [placedSign_eq_leafSign h List.mem_cons_self hℓ]
          exact ProofStructure.rayRef_even hx
        · obtain ⟨k, p, x, hx⟩ := hcov' ℓ hℓ
          refine ⟨2 * k + 1, p, x, ?_⟩
          rw [placedSign_cons_of_placedSites h hℓ]
          exact rayRef_odd hx
      · rw [RawConstellation.rayRef_disjointUnion] at hr
        split at hr
        · obtain ⟨L, v, hl, hpp⟩ := hpat hr
          exact ⟨C, w, L, v, List.mem_cons_self, hl, hpp⟩
        · obtain ⟨C', w', L, v, hc, hl, hpp⟩ := hpat' hr
          exact ⟨C', w', L, v, List.mem_cons_of_mem _ hc, hl, hpp⟩

end Patterned

/-! ## The variable classes -/

section Classes

variable {Θ : Placement} {Ψ Φ : RawConstellation signature}

/-- **The value of a variable against a patterned test.** Let a sign-tested member `Ψ` and a
patterned test `T` be solved by one substitution `κ` per star. A ray of the star `k` of `Ψ` at a
leaf `x` with the variable `z` makes `κ (2k) z` an index payload `i·u`, `i` the index of `x`, and
`u = g x` when the ray is positive. -/
theorem value_of_patterned {g : StableSite → Term signature} (hg : ∀ ℓ, Term.Ground (g ℓ))
    (hΘ : PlacedApart Θ) (h : SignTested Θ Ψ) {T : RawConstellation signature}
    (hT : placedTests Θ T)
    (hcov : ∀ ℓ, placedSites Θ ℓ → ∃ k p x, T.rayRef k p = some (siteRay (!placedSign Θ ℓ) ℓ x))
    (hpat : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {x : Term signature},
      T.rayRef k p = some (siteRay b ℓ x) →
        ∃ C w L v, (C, w) ∈ Θ ∧ LiteralAt C.dual w ℓ L v ∧ PayloadPattern g ℓ L x)
    {κ : Nat → Nat → Term signature}
    (hκ : (Ψ.disjointUnion T).LinksSolvedBySubstitutions selectStable κ)
    {k q z : Nat} {c : Bool} {x : StableSite} (hq : Ψ.rayRef k q = some (siteRay c x (.var z))) :
    ∃ i u, PlacedAtom Θ x i ∧ κ (2 * k) z = dot (indexTerm i) u ∧ (c = true → u = g x) := by
  have ha := isAdmissibleArrow_of_signTest hΘ h.1 h.2
  obtain ⟨hc, hx⟩ := sign_of_admissible hΘ ha hq
  obtain ⟨j, q', t, ht⟩ := hcov x hx
  obtain ⟨C, w, L, v, hC, hl, hpp⟩ := hpat ht
  have pt : PlainTerm t := ((placedTests_located Θ hT).rayRef_siteRay ht).1
  rw [← hc] at ht
  -- the link of the ray with the test's ray at its leaf
  have hd : Dual selectStable (siteRay c x (.var z)) (siteRay (!c) x t) :=
    dual_siteRay_not_right (.var z) pt (unifiable_var z t)
  have hq₂ : (Ψ.disjointUnion T).rayRef (2 * k) q = some (siteRay c x (.var z)) :=
    ProofStructure.rayRef_even hq
  have ht₂ : (Ψ.disjointUnion T).rayRef (2 * j + 1) q' = some (siteRay (!c) x t) :=
    rayRef_odd ht
  obtain ⟨r, -, hrv⟩ := RawConstellation.exists_ray_of_rayRef hq₂
  obtain ⟨s, -, hsv⟩ := RawConstellation.exists_ray_of_rayRef ht₂
  have e := hκ r s (by rw [hrv, hsv]; exact hd)
  rw [hrv, hsv] at e
  have e' : κ (2 * k) z = Term.subst (κ (2 * j + 1)) t :=
    subst_underlying_siteRay_inj (.var z) pt e
  -- the literal of the leaf in `Θ`, and the test's payload there
  have hl' : LiteralAt C w x L.dual v := by
    have := literalAt_dual hl
    rwa [Formula.dual_dual] at this
  cases L with
  | atom i =>
      obtain ⟨y, rfl⟩ := hpp
      refine ⟨i, κ (2 * j + 1) y, .inr ⟨(C, w), hC, v, hl'⟩, ?_, fun hct => ?_⟩
      · rw [e', subst_dot, subst_indexTerm]
        rfl
      · have hs := placedSign_eq_literalSign hΘ ⟨(C, w), hC, v, hl'⟩
        rw [← hc, hct] at hs
        cases hs
  | negAtom i =>
      refine ⟨i, g x, .inl ⟨(C, w), hC, v, hl'⟩, ?_, fun _ => rfl⟩
      rw [e', hpp, subst_eq_self_of_ground (ground_dot_indexTerm i (hg x))]
  | tensor _ _ => exact hpp.elim
  | par _ _ => exact hpp.elim

/-- **Every sign-tested member satisfies (c)**: two rays of a star with one variable sit at leaves
of one atom index, and are one ray if both are positive. -/
theorem variableClasses_of_signTested (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : SignTested Θ Ψ) :
    VariableClasses Θ Ψ := by
  classical
  intro k p p' b b' ℓ ℓ' z hr hr'
  let g : StableSite → Term signature := fun x => if x = ℓ then indexTerm 1 else indexTerm 0
  have hg : ∀ x, Term.Ground (g x) := fun x => by
    show Term.Ground (if x = ℓ then _ else _)
    split <;> exact ground_indexTerm _
  have hgp : ∀ x, PlainTerm (g x) := fun x => by
    show PlainTerm (if x = ℓ then _ else _)
    split <;> exact plainTerm_indexTerm _
  obtain ⟨T, hT, hcov, hpat⟩ := exists_patternedTest hg hgp Θ hΘ
  have O := placed_test_oneClassTree hΘ hne h.1 hT
  obtain ⟨M, hM⟩ := h.1.1.1.1
  obtain ⟨MT, hMT⟩ := (placedTests_universe hΘ hT).1.1
  obtain ⟨κ, hκ⟩ :=
    RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass
      (ProofStructure.supportBelow_disjointUnion hM hMT) O.partner O.acyclic O.single O.connected
  obtain ⟨i, u, hi, e, hu⟩ := value_of_patterned hg hΘ h hT hcov hpat hκ hr
  obtain ⟨i', u', hi', e', hu'⟩ := value_of_patterned hg hΘ h hT hcov hpat hκ hr'
  obtain ⟨e₁, e₂⟩ := dot_inj (e.symm.trans e')
  obtain rfl := indexTerm_injective e₁
  refine ⟨⟨i, hi, hi'⟩, fun hb hb' => ?_⟩
  have hgg : g ℓ = g ℓ' := (hu hb).symm.trans (e₂.trans (hu' hb'))
  by_cases hℓ : ℓ' = ℓ
  · subst hℓ hb hb'
    have ha := isAdmissibleArrow_of_signTest hΘ h.1 h.2
    have hs := (sign_of_admissible hΘ ha hr).1
    rw [hs] at hr hr'
    exact congrArg Prod.snd (placed_memberSign_unique hΘ h.1 hr hr')
  · have h₁ : g ℓ = indexTerm 1 := by
      show (if ℓ = ℓ then _ else _) = _
      rw [ite_eq_left rfl]
    have h₂ : g ℓ' = indexTerm 0 := by
      show (if ℓ' = ℓ then _ else _) = _
      rw [ite_eq_right hℓ]
    rw [h₁, h₂] at hgg
    exact absurd (indexTerm_injective hgg) (by decide)

/-- **(c) for the member with its plain rays erased.** -/
theorem variableClasses_erasePlain (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : SignTested Θ Φ) :
    VariableClasses Θ (erasePlain Φ) := by
  have e := erasedEquivalent_erasePlain Φ
  have h' : SignTested Θ (erasePlain Φ) :=
    ⟨(placed_erasedEquivalent_iff e Θ).mp h.1, (orthogonal_erasedEquivalent_iff e _ _).mp h.2⟩
  exact @variableClasses_of_signTested Θ (erasePlain Φ) hΘ hne h'

/-- **The sign-tested members, for every apart placement**, with no prior membership,
admissibility, count or `hMGU`: `Φ` is a member that passes the sign test exactly when `E Φ`
satisfies (a), (b), (d) and (e) (`VariableSide`), (c) (`VariableClasses`), and its stars are polar
conflicts. On the empty placement both sides fail. -/
theorem signTested_iff_variableSide_variableClasses (hΘ : PlacedApart Θ) :
    SignTested Θ Φ ↔
      VariableSide Θ (erasePlain Φ) ∧ VariableClasses Θ (erasePlain Φ) ∧
        PolarConflict (erasePlain Φ) := by
  constructor
  · intro h
    have hne : Θ ≠ [] := by
      rintro rfl
      exact not_signTested_nil h
    obtain ⟨hv, hp⟩ := variableSide_of_signTested hΘ h
    exact ⟨hv, variableClasses_erasePlain hΘ hne h, hp⟩
  · rintro ⟨hv, hc, hp⟩
    exact signTested_of_variableSide hΘ hv hc hp

end Classes

end TranscendentalSyntax.MLL.LocalisedStellar
