import Experiments.LocalisedStellar.TestNormalForms
import Experiments.LocalisedStellar.Associativity
import Probe.RelocParRelocation

/-!
# Probe (B3): #379's results for the par `P₂₃` at the root placement

Research probe for #58 (C3), track B, task B3. `P₂₃` (`rootPar C₂ C₃`) is the local par of `⟦C₂⟧`
at `(1, [])` and `⟦C₃⟧` at `(2, [])`, and its tests are `neg (rootParSites C₂ C₃) P₂₃`. Two routes
carry #379's formula-level results to it, and both are used.

- **Relocation** (`Probe.RelocParRelocation`): `P₂₃` and its tests are the images of `⟦C₂ ⅋ C₃⟧`
  and its tests at `(3, [r])` under `rightReloc`. Rays move to the image site with the same sign
  and payload (`rayRef_relocate_of_rayRef`, `rayRef_of_rayRef_relocate`), and links, acyclicity and
  reach are kept (`tree_relocate`, along the library's `linkCorrespondence`). So the tree of a
  member–test union (`member_test_tree_image`, `member_test_tree_rootPar`), the sign normal form
  (`signNormalForm_image`, `signNormalForm_rootPar`, `no_wrongSign_pair_rootPar`) and the
  unification of right-sign pairs (`unifiable_rightSign_pair_rootPar`) transfer. The tree also holds
  for both bracketings of three formulas (`member_test_tree_rootRight`,
  `member_test_tree_rootLeft`); `signNormalForm_image` gives their sign normal forms the same way,
  but those instances are not stated here.
- **The interface, directly**: `Interface.par` is generic in its operands, so `P₂₃` has the
  interface of the joins of the witnesses of `C₂` at `(1, [])` and `C₃` at `(2, [])`
  (`interface_rootPar`), and its members are the tests of the tensor of the duals, with the
  interface of the unions (`interface_rootParDual`). Any interface whose witness partitions are
  realised by generic twins gives the star partitions of its tests in the orthogonal of the
  witness partitions (`interface_tests_starPartition_orth`), and every star of a test holds a
  test-sign ray (`interface_tests_holdsSite`). So the tests of `P₂₃` are test sides
  (`testSide_rootPar`), their star partitions lie in the orthogonal of the fusions at the roots
  (`tests_starPartition_orth_rootPar`), and the members' star partitions in the orthogonal of the
  unions of the duals' witnesses (`member_facts_rootPar`).

**Signs.** Any sign map with the leaf signs at both roots works for the interface results. The
canonical one is the placement's `rootParSign C₂ C₃` (`hasLeafSigns_rootParSign_left`, `_right`),
which agrees on the sites with the sequent's `placedSign` (`placedSign_eq_rootParSign`) and is the
relocated leaf sign of `C₂ ⅋ C₃` (`rootParSign_relocate`).

**Keys.** `tests_starPartition_orth_rootPar` and `member_facts_rootPar` take any `N` bounding the
keys of the root sites (`keys_bounded_rootPar` gives one); `member_test_tree_rootPar` has no bound
in its statement, `member_test_tree` choosing its own at `(3, [r])`.

**The iterated case** (`tests_starPartition_orth_rootRight`): for a test `t₁` of `C₁` at `(0, [])`
and a test `u` of `P₂₃`, the star partition of `t₁ ⊎ u` is orthogonal to every witness of
`C₁ ⅋ (C₂ ⅋ C₃)` at the root placement, by B1's gluing (`union_orth_rootRight`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.RelocPar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom Orth Wit)
open SitePartition.RelocPar (rootParSites rootRightSites rootParWit rootParWitDual rootRightWit
  FuseFamily UnionFamily union_orth_rootRight)

/-- **`rootRight` is the right bracketing of `right_subset_sequent`.** -/
example (C₁ C₂ C₃ : Formula) : ∀ Φ, rootRight C₁ C₂ C₃ Φ → sequent [C₁, C₂, C₃] Φ :=
  right_subset_sequent C₁ C₂ C₃

/-- **`rootLeft` is the left bracketing of `left_subset_sequent`.** -/
example (C₁ C₂ C₃ : Formula) : ∀ Φ, rootLeft C₁ C₂ C₃ Φ → sequent [C₁, C₂, C₃] Φ :=
  left_subset_sequent C₁ C₂ C₃

/-! ## Rays, relocated -/

section Rays

variable {ρ : SiteRelocation}

theorem rayRef_relocate (Φ : RawConstellation signature) (k p : Nat) :
    (ρ.relocate Φ).rayRef k p = (Φ.rayRef k p).map ρ.ray :=
  RawConstellation.rayRef_mapRays _ _ _ _

/-- **A site ray goes to the image site**, with its sign and payload. -/
theorem rayRef_relocate_of_rayRef {Φ : RawConstellation signature} {k p : Nat} {b : Bool}
    {ℓ : StableSite} {t : Term signature} (h : Φ.rayRef k p = some (siteRay b ℓ t)) :
    (ρ.relocate Φ).rayRef k p = some (siteRay b (ρ.map ℓ) t) := by
  rw [rayRef_relocate, h]
  exact congrArg some (relocate_siteRay ρ b ℓ t)

/-- **A site ray of a relocated located constellation comes from a site ray** at a preimage site,
with the same sign and payload. -/
theorem rayRef_of_rayRef_relocate {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hl : Located L Φ) {k p : Nat} {b : Bool} {ℓ' : StableSite} {t : Term signature}
    (h : (ρ.relocate Φ).rayRef k p = some (siteRay b ℓ' t)) :
    ∃ ℓ, ρ.map ℓ = ℓ' ∧ Φ.rayRef k p = some (siteRay b ℓ t) := by
  rw [rayRef_relocate] at h
  cases h0 : Φ.rayRef k p with
  | none => rw [h0] at h; cases h
  | some y =>
    rw [h0] at h
    have h' : ρ.ray y = siteRay b ℓ' t := Option.some.inj h
    rcases hl k p y h0 with ⟨b₀, ℓ₀, t₀, -, -, rfl⟩ | hp
    · rw [relocate_siteRay] at h'
      obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj h'
      exact ⟨ℓ₀, rfl, rfl⟩
    · rw [ρ.ray_plain hp] at h'
      exact absurd (h' ▸ hp) siteRay_not_plain

/-- **A ray at a preimage site.** -/
theorem rayRef_relocate_iff {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hl : Located L Φ) {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature} :
    (ρ.relocate Φ).rayRef k p = some (siteRay b (ρ.map ℓ) t) ↔
      Φ.rayRef k p = some (siteRay b ℓ t) :=
  ⟨fun h => by
    obtain ⟨ℓ', e, h'⟩ := rayRef_of_rayRef_relocate hl h
    rwa [ρ.injective e] at h', rayRef_relocate_of_rayRef⟩

end Rays

/-! ## B3(i): the tree of a member–test union, relocated -/

section Tree

variable {ρ : SiteRelocation}

/-- **Relocation keeps acyclicity and reach** of an objective constellation, link for link. -/
theorem tree_relocate {Φ : RawConstellation signature} (hobj : Φ.Objective)
    (hac : DependencyAcyclic Φ selectStable)
    (hr : ∀ o o' : Φ.Occurrence, Φ.LinkReach selectStable o.val o'.val) :
    DependencyAcyclic (ρ.relocate Φ) selectStable ∧
      ∀ o o' : (ρ.relocate Φ).Occurrence,
        (ρ.relocate Φ).LinkReach selectStable o.val o'.val := by
  have hc := SiteRelocation.linkCorrespondence (ρ := ρ) hobj
  have occ : ∀ o : (ρ.relocate Φ).Occurrence, (Φ o.val).isSome := fun o => by
    have h := o.property
    change ((Φ o.val).map (RawStar.mapRays ρ.ray)).isSome = true at h
    cases e : Φ o.val with
    | none => rw [e] at h; cases h
    | some _ => rfl
  exact ⟨(DependencyAcyclic.linkCorrespondence_iff hc).mp hac, fun o o' =>
    RawConstellation.LinkReach.of_linkPattern hc.linkPattern (hr ⟨o.val, occ o⟩ ⟨o'.val, occ o'⟩)⟩

/-- **`member_test_tree`, relocated**: for any relocation `ρ`, the union of a relocated member and
a relocated test of `C` at `w` is acyclic, and every star reaches every star. -/
theorem member_test_tree_image (C : Formula) (w : SequentVertex) {M T : RawConstellation signature}
    (hM : PreBehaviour.image ρ.relocate (interp C w) M)
    (hT : PreBehaviour.image ρ.relocate (tests C w) T) :
    DependencyAcyclic (M.disjointUnion T) selectStable ∧
      ∀ o o' : (M.disjointUnion T).Occurrence,
        (M.disjointUnion T).LinkReach selectStable o.val o'.val := by
  obtain ⟨M₀, hM₀, rfl⟩ := hM
  obtain ⟨T₀, hT₀, rfl⟩ := hT
  obtain ⟨hac, hr⟩ := member_test_tree C w hT₀ hM₀
  rw [← SiteRelocation.relocate_disjointUnion]
  exact tree_relocate (hT₀.2 M₀ hM₀).1.objective hac hr

/-- **B3(i), `member_test_tree` for `P₂₃`**: for every member `Ψ` of `P₂₃` and every test `u` of
`P₂₃` at its sites, `Ψ ⊎ u` is acyclic and every star reaches every star. -/
theorem member_test_tree_rootPar (C₂ C₃ : Formula) {Ψ u : RawConstellation signature}
    (hΨ : rootPar C₂ C₃ Ψ) (hu : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) u) :
    DependencyAcyclic (Ψ.disjointUnion u) selectStable ∧
      ∀ o o' : (Ψ.disjointUnion u).Occurrence,
        (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val := by
  rw [rootPar_eq_image] at hΨ
  rw [rootParTests_eq_image] at hu
  exact member_test_tree_image _ _ hΨ hu

/-- **The same for the right bracketing** `⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧)` at the root placement. -/
theorem member_test_tree_rootRight (C₁ C₂ C₃ : Formula) {Φ T : RawConstellation signature}
    (hΦ : rootRight C₁ C₂ C₃ Φ) (hT : neg (rootRightSites C₁ C₂ C₃) (rootRight C₁ C₂ C₃) T) :
    DependencyAcyclic (Φ.disjointUnion T) selectStable ∧
      ∀ o o' : (Φ.disjointUnion T).Occurrence,
        (Φ.disjointUnion T).LinkReach selectStable o.val o'.val := by
  rw [rootRight_eq_image] at hΦ
  rw [rootRightTests_eq_image] at hT
  exact member_test_tree_image _ _ hΦ hT

/-- **And for the left bracketing** `(⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧`. -/
theorem member_test_tree_rootLeft (C₁ C₂ C₃ : Formula) {Φ T : RawConstellation signature}
    (hΦ : rootLeft C₁ C₂ C₃ Φ)
    (hT : neg (sitesUnion (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
      (formulaSites C₃ (2, []))) (rootLeft C₁ C₂ C₃) T) :
    DependencyAcyclic (Φ.disjointUnion T) selectStable ∧
      ∀ o o' : (Φ.disjointUnion T).Occurrence,
        (Φ.disjointUnion T).LinkReach selectStable o.val o'.val := by
  rw [rootLeft_eq_image] at hΦ
  rw [rootLeftTests_eq_image] at hT
  exact member_test_tree_image _ _ hΦ hT

end Tree

/-! ## The tests of any interface -/

section Interfaces

variable {M : PreBehaviour signature} {S : StableSite → Prop} {σ : StableSite → Bool}
  {Wit : RawConstellation signature → RawConstellation signature → Prop}

/-- **Every star of a test of an interface holds a test-sign ray**: it reaches a star of a
generic member, so it has a link (`tests_holdsSite`, for any interface at nonempty sites). -/
theorem interface_tests_holdsSite (I : Interface M S σ Wit) (hne : ∃ ℓ, S ℓ)
    {T : RawConstellation signature} (hT : neg S M T) {k : Nat} (hk : (T k).isSome) :
    ∃ ℓ, HoldsSite T (fun ℓ => !σ ℓ) k ℓ := by
  obtain ⟨hpre, htree, -⟩ := I.test_facts hT
  obtain ⟨G, hG⟩ := I.base
  obtain ⟨-, gG⟩ := I.generic hG
  obtain ⟨ℓ₀, hℓ₀⟩ := hne
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  obtain ⟨-, hreach⟩ := htree hG
  obtain ⟨i, r, s', hd⟩ := exists_linked_of_linkReach
    (hreach ⟨2 * g, by simpa only [RawConstellation.disjointUnion_even] using
      RawConstellation.isSome_of_rayRef hgq⟩
      ⟨2 * k + 1, by simpa only [RawConstellation.disjointUnion_odd] using hk⟩)
    (by simp only; omega)
  rcases frameLink_of_linkedRefs gG.vehicleSide hpre (a := (i, r.index.val))
      (b := (2 * k + 1, s'.index.val)) ⟨_, _, r.rayRef_eq, s'.rayRef_eq, hd⟩ with
    ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, h2, -, -, e⟩ | ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, -, -, e, -⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, -⟩ := e
    obtain rfl : k₂ = k := by omega
    exact ⟨ℓ, p₂, t₁, h2⟩
  · simp only [Prod.mk.injEq] at e
    omega

/-- **The star partitions of the tests of an interface lie in the orthogonal of every family of
partitions realised by its generic witnesses** (`tests_starPartition_orth`, for any interface at
nonempty sites): each realised partition is the star partition of a generic twin, the test makes
a tree with it, and the tree goes up to the partitions. -/
theorem interface_tests_starPartition_orth (I : Interface M S σ Wit) (hne : ∃ ℓ, S ℓ)
    {𝒲 : Part → Prop} (hreal : ∀ {W : Part}, 𝒲 W → ∃ G, Wit G G ∧ starPartition G σ = W)
    {N : Nat} (hN : ∀ ℓ, S ℓ → ℓ.key < N) {T : RawConstellation signature} (hT : neg S M T) :
    Orth N 𝒲 (starPartition T (fun ℓ => !σ ℓ)) := by
  intro W hW
  obtain ⟨hpre, htree, -⟩ := I.test_facts hT
  obtain ⟨G, hG, e⟩ := hreal hW
  obtain ⟨-, gG⟩ := I.generic hG
  obtain ⟨hac, hreach⟩ := htree hG
  have H := gG.siteMatched hpre hN
  obtain ⟨ℓ₀, hℓ₀⟩ := hne
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  rw [← e]
  exact ⟨H.forest hac, H.connected hreach, ⟨ℓ₀, .inl (starPartition_self ⟨q, .var v, hgq⟩)⟩⟩

end Interfaces

/-! ## The interfaces of `P₂₃` and of its dual -/

section RootInterfaces

variable {σ : StableSite → Bool} {C₂ C₃ : Formula}

theorem rootParSites_nonempty (C₂ C₃ : Formula) : ∃ ℓ, rootParSites C₂ C₃ ℓ :=
  let ⟨ℓ, h⟩ := SitePartition.formulaSites_nonempty C₂ (1, [])
  ⟨ℓ, .inl h⟩

/-- **The interface of `P₂₃`**, for any sign map with the leaf signs at both roots: the joins of a
witness of `C₂` at `(1, [])` and one of `C₃` at `(2, [])` (`Interface.par`). -/
theorem interface_rootPar (h₂ : HasLeafSigns σ C₂ (1, [])) (h₃ : HasLeafSigns σ C₃ (2, [])) :
    Interface (rootPar C₂ C₃) (rootParSites C₂ C₃) σ
      (ParWitness (FormulaWitness C₂ (1, [])) (FormulaWitness C₃ (2, []))) :=
  Interface.par (interface_interp_of_hasLeafSigns C₂ _ h₂) (interface_interp_of_hasLeafSigns C₃ _ h₃)
    (roots_apart C₂ C₃ (by decide)) (SitePartition.formulaSites_nonempty C₂ _)
    (SitePartition.formulaSites_nonempty C₃ _)

/-- **The leaf signs of the dual are the negated signs.** -/
theorem hasLeafSigns_dual_not : ∀ (C : Formula) (w : SequentVertex), HasLeafSigns σ C w →
    HasLeafSigns (fun ℓ => !σ ℓ) C.dual w
  | .atom _, _, h => by show (!σ _) = false; rw [h]; rfl
  | .negAtom _, _, h => by show (!σ _) = true; rw [h]; rfl
  | .tensor a b, _, ⟨ha, hb⟩ => ⟨hasLeafSigns_dual_not a _ ha, hasLeafSigns_dual_not b _ hb⟩
  | .par a b, _, ⟨ha, hb⟩ => ⟨hasLeafSigns_dual_not a _ ha, hasLeafSigns_dual_not b _ hb⟩

/-- **The members of `P₂₃` are the tests of a tensor with an interface**: `P₂₃` is the negation at
its sites of the tensor of the tests of `C₂` and `C₃`, which are the members of the duals, and
that tensor has the interface of the unions of their witnesses (`Interface.tensor`), for the
negated signs. -/
theorem interface_rootParDual (h₂ : HasLeafSigns σ C₂ (1, [])) (h₃ : HasLeafSigns σ C₃ (2, [])) :
    Interface (tensor (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (tests C₂ (1, []))
        (tests C₃ (2, []))) (rootParSites C₂ C₃) (fun ℓ => !σ ℓ)
      (TensorWitness (FormulaWitness C₂.dual (1, [])) (FormulaWitness C₃.dual (2, []))) := by
  have I := Interface.tensor
    (interface_interp_of_hasLeafSigns C₂.dual (1, []) (hasLeafSigns_dual_not C₂ _ h₂))
    (interface_interp_of_hasLeafSigns C₃.dual (2, []) (hasLeafSigns_dual_not C₃ _ h₃))
    (by rw [formulaSites_dual, formulaSites_dual]; exact roots_apart C₂ C₃ (by decide))
  rw [formulaSites_dual, formulaSites_dual, interp_dual, interp_dual] at I
  exact I

/-- **The members of `P₂₃` are the tests of that tensor**, by definition. -/
theorem rootPar_eq_neg_tensor (C₂ C₃ : Formula) :
    rootPar C₂ C₃ = neg (rootParSites C₂ C₃)
      (tensor (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (tests C₂ (1, []))
        (tests C₃ (2, []))) := rfl

/-- **A witness partition of `P₂₃` is the star partition of a generic witness**: a fusion of
`W(C₂)` and `W(C₃)` at the roots is the star partition of the join of generic twins realising
them (`exists_formulaWitness_starPartition`, `starPartition_joinedUnion`). -/
theorem exists_parWitness_starPartition (h₂ : HasLeafSigns σ C₂ (1, []))
    (h₃ : HasLeafSigns σ C₃ (2, [])) {W : Part} (hW : rootParWit C₂ C₃ W) :
    ∃ G, ParWitness (FormulaWitness C₂ (1, [])) (FormulaWitness C₃ (2, [])) G G ∧
      starPartition G σ = W := by
  obtain ⟨W₁, W₂, x, y, w₁, w₂, hx, hy, rfl⟩ := hW
  obtain ⟨G₁, g₁, e₁⟩ := exists_formulaWitness_starPartition C₂ _ h₂ w₁
  obtain ⟨G₂, g₂, e₂⟩ := exists_formulaWitness_starPartition C₃ _ h₃ w₂
  have hx' : starPartition G₁ σ x x := by rw [e₁]; exact hx
  have hy' : starPartition G₂ σ y y := by rw [e₂]; exact hy
  obtain ⟨k₁, hk₁, -⟩ := hx'
  obtain ⟨k₂, hk₂, -⟩ := hy'
  have v₁ := ((interface_interp_of_hasLeafSigns C₂ _ h₂).generic g₁).2.vehicleSide
  have v₂ := ((interface_interp_of_hasLeafSigns C₃ _ h₃).generic g₂).2.vehicleSide
  have o₁ : (G₁ k₁).isSome := by
    obtain ⟨p, t, h⟩ := hk₁; exact RawConstellation.isSome_of_rayRef h
  have o₂ : (G₂ k₂).isSome := by
    obtain ⟨p, t, h⟩ := hk₂; exact RawConstellation.isSome_of_rayRef h
  refine ⟨joinedUnion G₁ k₁ G₂ k₂, ⟨G₁, G₁, G₂, G₂, k₁, k₂, g₁, g₂, o₁, o₂, rfl, rfl⟩, ?_⟩
  rw [starPartition_joinedUnion v₁ v₂ hk₁ hk₂, e₁, e₂]

/-- **A dual witness partition of `P₂₃` is the star partition of a generic witness of the
tensor**: a union of `W(C₂^⊥)` and `W(C₃^⊥)` at the roots is the star partition of the union of
generic twins realising them. -/
theorem exists_tensorWitness_starPartition (h₂ : HasLeafSigns σ C₂.dual (1, []))
    (h₃ : HasLeafSigns σ C₃.dual (2, [])) {W : Part} (hW : rootParWitDual C₂ C₃ W) :
    ∃ G, TensorWitness (FormulaWitness C₂.dual (1, [])) (FormulaWitness C₃.dual (2, [])) G G ∧
      starPartition G σ = W := by
  obtain ⟨W₁, W₂, w₁, w₂, rfl⟩ := hW
  obtain ⟨G₁, g₁, e₁⟩ := exists_formulaWitness_starPartition C₂.dual _ h₂ w₁
  obtain ⟨G₂, g₂, e₂⟩ := exists_formulaWitness_starPartition C₃.dual _ h₃ w₂
  exact ⟨G₁.disjointUnion G₂, ⟨G₁, G₁, G₂, G₂, g₁, g₂, rfl, rfl⟩, by
    rw [starPartition_disjointUnion, e₁, e₂]⟩

/-- **B3(iii), the tests of `P₂₃` are test sides**, for any sign map with the leaf signs at both
roots: at most one ray of the test sign at each site, unifying with none of the test's own
member-sign rays there. This is `TestSide`'s exact strength: inert member-sign rays are not
excluded here. -/
theorem testSide_rootPar (h₂ : HasLeafSigns σ C₂ (1, [])) (h₃ : HasLeafSigns σ C₃ (2, []))
    {T : RawConstellation signature} (hT : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) T) :
    TestSide T (rootParSites C₂ C₃) σ :=
  ((interface_rootPar h₂ h₃).test_facts hT).1

/-- **Every star of a test of `P₂₃` holds a ray of the test sign.** -/
theorem tests_holdsSite_rootPar (h₂ : HasLeafSigns σ C₂ (1, [])) (h₃ : HasLeafSigns σ C₃ (2, []))
    {T : RawConstellation signature} (hT : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) T) {k : Nat}
    (hk : (T k).isSome) : ∃ ℓ, HoldsSite T (fun ℓ => !σ ℓ) k ℓ :=
  interface_tests_holdsSite (interface_rootPar h₂ h₃) (rootParSites_nonempty C₂ C₃) hT hk

/-- **B3(ii), `tests_starPartition_orth` for `P₂₃`**: with `N` bounding the keys of its sites,
the star partition of every test of `P₂₃`, for the test signs, is orthogonal to every fusion of a
witness partition of `C₂` at `(1, [])` with one of `C₃` at `(2, [])`. -/
theorem tests_starPartition_orth_rootPar (h₂ : HasLeafSigns σ C₂ (1, []))
    (h₃ : HasLeafSigns σ C₃ (2, [])) {N : Nat} (hN : ∀ ℓ, rootParSites C₂ C₃ ℓ → ℓ.key < N)
    {T : RawConstellation signature} (hT : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) T) :
    Orth N (rootParWit C₂ C₃) (starPartition T (fun ℓ => !σ ℓ)) :=
  interface_tests_starPartition_orth (interface_rootPar h₂ h₃) (rootParSites_nonempty C₂ C₃)
    (exists_parWitness_starPartition h₂ h₃) hN hT

/-- **The members of `P₂₃`, as tests of the dual** (`member_facts` at the roots): a member is a
test side for the negated signs, its star partition for the member signs lies in the orthogonal
of the unions of `W(C₂^⊥)` and `W(C₃^⊥)` at the roots, and every star holds a member-sign ray. -/
theorem member_facts_rootPar (h₂ : HasLeafSigns σ C₂ (1, [])) (h₃ : HasLeafSigns σ C₃ (2, []))
    {N : Nat} (hN : ∀ ℓ, rootParSites C₂ C₃ ℓ → ℓ.key < N) {M : RawConstellation signature}
    (hM : rootPar C₂ C₃ M) :
    TestSide M (rootParSites C₂ C₃) (fun ℓ => !σ ℓ) ∧
      Orth N (rootParWitDual C₂ C₃) (starPartition M σ) ∧
        ∀ k, (M k).isSome → ∃ ℓ, HoldsSite M σ k ℓ := by
  have I := interface_rootParDual h₂ h₃
  have nn : (fun ℓ => !(fun ℓ => !σ ℓ) ℓ) = σ := funext fun ℓ => Bool.not_not (σ ℓ)
  have ho := interface_tests_starPartition_orth I (rootParSites_nonempty C₂ C₃)
    (exists_tensorWitness_starPartition (hasLeafSigns_dual_not C₂ _ h₂)
      (hasLeafSigns_dual_not C₃ _ h₃)) hN hM
  rw [nn] at ho
  refine ⟨(I.test_facts hM).1, ho, fun k hk => ?_⟩
  have := interface_tests_holdsSite I (rootParSites_nonempty C₂ C₃) hM hk
  rwa [nn] at this

end RootInterfaces

/-! ## The signs at the root placement -/

section Signs

/-- **A root placement's signs are each formula's leaf signs at its root.** -/
theorem hasLeafSigns_placedSign {Γ : List Formula} {k : Nat} {c : Formula × SequentVertex}
    (hc : c ∈ rootPlacement Γ k) : HasLeafSigns (placedSign (rootPlacement Γ k)) c.1 c.2 :=
  hasLeafSigns_of_agree _ c.1 c.2 fun _ hℓ =>
    placedSign_eq_leafSign (rootPlacement_apart Γ k) hc hℓ

theorem hasLeafSigns_rootParSign_left (C₂ C₃ : Formula) :
    HasLeafSigns (rootParSign C₂ C₃) C₂ (1, []) :=
  hasLeafSigns_placedSign (Γ := [C₂, C₃]) (k := 1) (c := (C₂, (1, []))) (by simp [rootPlacement])

theorem hasLeafSigns_rootParSign_right (C₂ C₃ : Formula) :
    HasLeafSigns (rootParSign C₂ C₃) C₃ (2, []) :=
  hasLeafSigns_placedSign (Γ := [C₂, C₃]) (k := 1) (c := (C₃, (2, []))) (by simp [rootPlacement])

/-- **The sequent's signs at the sites of `P₂₃` are `P₂₃`'s.** -/
theorem placedSign_eq_rootParSign (C₁ C₂ C₃ : Formula) {ℓ : StableSite}
    (hℓ : rootParSites C₂ C₃ ℓ) :
    placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = rootParSign C₂ C₃ ℓ := by
  rcases hℓ with h | h
  · rw [placedSign_eq_leafSign (rootPlacement_apart [C₁, C₂, C₃] 0) (c := (C₂, (1, [])))
      (by simp [rootPlacement]) h]
    exact (placedSign_eq_leafSign (rootPlacement_apart [C₂, C₃] 1) (c := (C₂, (1, [])))
      (by simp [rootPlacement]) h).symm
  · rw [placedSign_eq_leafSign (rootPlacement_apart [C₁, C₂, C₃] 0) (c := (C₃, (2, [])))
      (by simp [rootPlacement]) h]
    exact (placedSign_eq_leafSign (rootPlacement_apart [C₂, C₃] 1) (c := (C₃, (2, [])))
      (by simp [rootPlacement]) h).symm

/-- **The keys of the root sites are bounded.** -/
theorem keys_bounded_rootPar (C₂ C₃ : Formula) : ∃ N, ∀ ℓ, rootParSites C₂ C₃ ℓ → ℓ.key < N := by
  obtain ⟨N₂, h₂⟩ := SitePartition.keys_bounded C₂ (1, [])
  obtain ⟨N₃, h₃⟩ := SitePartition.keys_bounded C₃ (2, [])
  exact ⟨N₂ + N₃, fun ℓ h => h.elim (fun h => by have := h₂ ℓ h; omega)
    (fun h => by have := h₃ ℓ h; omega)⟩

theorem keys_bounded_rootRight (C₁ C₂ C₃ : Formula) :
    ∃ N, ∀ ℓ, rootRightSites C₁ C₂ C₃ ℓ → ℓ.key < N := by
  obtain ⟨N₁, h₁⟩ := SitePartition.keys_bounded C₁ (0, [])
  obtain ⟨N₂₃, h₂₃⟩ := keys_bounded_rootPar C₂ C₃
  exact ⟨N₁ + N₂₃, fun ℓ h => h.elim (fun h => by have := h₁ ℓ h; omega)
    (fun h => by have := h₂₃ ℓ h; omega)⟩

end Signs

/-! ## B3(iii): the sign normal form, relocated -/

section SignNormalForm

variable {ρ : SiteRelocation}

/-- **No negative ray at `ℓ` relocates to no negative ray at the image of `ℓ`.** -/
theorem noNegativeRayAt_image {X : PreBehaviour signature} {L : StableSite → Prop}
    (hX : ∀ Φ, X Φ → Located L Φ) {ℓ : StableSite} (h : NoNegativeRayAt X ℓ) :
    NoNegativeRayAt (PreBehaviour.image ρ.relocate X) (ρ.map ℓ) := by
  rintro _ ⟨Φ, hΦ, rfl⟩ k p q hq
  exact h Φ hΦ k p q ((rayRef_relocate_iff (hX Φ hΦ)).mp hq)

/-- **The sign normal form, relocated**: at the image of a leaf `ℓ` of `C` at `w`, the relocated
members carry no negative ray when `ℓ` is a positive leaf, and the relocated tests none when it is
a negative leaf. -/
theorem signNormalForm_image (C : Formula) (w : SequentVertex) {ℓ : StableSite}
    (hℓ : formulaSites C w ℓ) :
    (isNegativeLeaf C w ℓ = false →
        NoNegativeRayAt (PreBehaviour.image ρ.relocate (interp C w)) (ρ.map ℓ)) ∧
      (isNegativeLeaf C w ℓ = true →
        NoNegativeRayAt (PreBehaviour.image ρ.relocate (tests C w)) (ρ.map ℓ)) :=
  ⟨fun h => noNegativeRayAt_image (fun Φ hΦ => (interp_sub C w Φ hΦ).2)
      (((signNormalForm_and_dual C).1 w).1 ℓ hℓ h),
    fun h => noNegativeRayAt_image (fun _ hΦ => hΦ.1.2)
      (((signNormalForm_and_dual C).1 w).2 ℓ hℓ h)⟩

/-- **B3(iii), the sign normal form of `P₂₃`**: at a site of `P₂₃` where its sign is positive, its
members carry no negative ray; where it is negative, its tests carry none. The second half is the
one the edge correspondence needs: a member's inert positive ray at a negative leaf meets no test
ray. -/
theorem signNormalForm_rootPar (C₂ C₃ : Formula) :
    (∀ ℓ, rootParSites C₂ C₃ ℓ → rootParSign C₂ C₃ ℓ = true →
        NoNegativeRayAt (rootPar C₂ C₃) ℓ) ∧
      (∀ ℓ, rootParSites C₂ C₃ ℓ → rootParSign C₂ C₃ ℓ = false →
        NoNegativeRayAt (neg (rootParSites C₂ C₃) (rootPar C₂ C₃)) ℓ) := by
  have pre : ∀ {ℓ}, rootParSites C₂ C₃ ℓ →
      ∃ ℓ₀, formulaSites (.par C₂ C₃) (3, [.right]) ℓ₀ ∧ rightReloc.map ℓ₀ = ℓ := fun hℓ => by
    rw [← imageSites_rootPar] at hℓ
    exact hℓ
  refine ⟨fun ℓ hℓ hs => ?_, fun ℓ hℓ hs => ?_⟩
  · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := pre hℓ
    rw [rootParSign_relocate] at hs
    have hneg : isNegativeLeaf (.par C₂ C₃) (3, [.right]) ℓ₀ = false := by
      simpa only [leafSign, Bool.not_eq_eq_eq_not, Bool.not_true] using hs
    rw [rootPar_eq_image]
    exact (signNormalForm_image (.par C₂ C₃) (3, [.right]) hℓ₀).1 hneg
  · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := pre hℓ
    rw [rootParSign_relocate] at hs
    have hneg : isNegativeLeaf (.par C₂ C₃) (3, [.right]) ℓ₀ = true := by
      simpa only [leafSign, Bool.not_eq_eq_eq_not, Bool.not_false] using hs
    rw [rootParTests_eq_image]
    exact (signNormalForm_image (.par C₂ C₃) (3, [.right]) hℓ₀).2 hneg

/-- **No wrong-sign pair at the roots**: for a test `T` and a member `M` of `P₂₃` and a site `ℓ` of
`P₂₃`, a ray of `T` of the member sign at `ℓ` and a ray of `M` of the test sign at `ℓ` never
coexist. -/
theorem no_wrongSign_pair_rootPar (C₂ C₃ : Formula) {T M : RawConstellation signature}
    (hT : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) T) (hM : rootPar C₂ C₃ M) {ℓ : StableSite}
    (hℓ : rootParSites C₂ C₃ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (rootParSign C₂ C₃ ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (!rootParSign C₂ C₃ ℓ) ℓ s)) : False := by
  obtain ⟨h₁, h₂⟩ := signNormalForm_rootPar C₂ C₃
  cases e : rootParSign C₂ C₃ ℓ
  · rw [e] at ht
    exact h₂ ℓ hℓ e T hT k p t ht
  · rw [e] at hs
    exact h₁ ℓ hℓ e M hM k' p' s hs

/-- **Right-sign pairs unify at the roots**: for a test `T` and a member `M` of `P₂₃` and a site
`ℓ` of `P₂₃`, `T`'s ray of the test sign and `M`'s ray of the member sign at `ℓ` unify
(`unifiable_rightSign_pair`, relocated). -/
theorem unifiable_rightSign_pair_rootPar (C₂ C₃ : Formula) {T M : RawConstellation signature}
    (hT : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) T) (hM : rootPar C₂ C₃ M) {ℓ : StableSite}
    (hℓ : rootParSites C₂ C₃ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!rootParSign C₂ C₃ ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (rootParSign C₂ C₃ ℓ) ℓ s)) : Unifiable t s := by
  rw [rootParTests_eq_image] at hT
  rw [rootPar_eq_image] at hM
  obtain ⟨T₀, hT₀, rfl⟩ := hT
  obtain ⟨M₀, hM₀, rfl⟩ := hM
  rw [← imageSites_rootPar] at hℓ
  obtain ⟨ℓ₀, hℓ₀, rfl⟩ := hℓ
  rw [rootParSign_relocate] at ht hs
  exact unifiable_rightSign_pair (.par C₂ C₃) (3, [.right]) hT₀ hM₀ hℓ₀
    ((rayRef_relocate_iff hT₀.1.2).mp ht) ((rayRef_relocate_iff (interp_sub _ _ _ hM₀).2).mp hs)

end SignNormalForm

/-! ## The iterated case: `t₁ ⊎ u` against the witnesses of `C₁ ⅋ (C₂ ⅋ C₃)` -/

section Iterated

variable {σ : StableSite → Bool} {C₁ C₂ C₃ : Formula}

/-- **The star partition of `t₁ ⊎ u`**, for a test `t₁` of `C₁` at `(0, [])` and a test `u` of
`P₂₃`, is orthogonal to every witness partition of `C₁ ⅋ (C₂ ⅋ C₃)` at the root placement: the
star partition of a union is the union (`starPartition_disjointUnion`), `P(t₁) ∈ W(C₁)^⊥`
(`tests_starPartition_orth`), `P(u)` is orthogonal to the fusions at the roots
(`tests_starPartition_orth_rootPar`), and B1 glues them (`union_orth_rootRight`). -/
theorem tests_starPartition_orth_rootRight (h₁ : HasLeafSigns σ C₁ (0, []))
    (h₂ : HasLeafSigns σ C₂ (1, [])) (h₃ : HasLeafSigns σ C₃ (2, [])) {N : Nat}
    (hN : ∀ ℓ, rootRightSites C₁ C₂ C₃ ℓ → ℓ.key < N) {t₁ u : RawConstellation signature}
    (ht₁ : tests C₁ (0, []) t₁) (hu : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) u) :
    Orth N (rootRightWit C₁ C₂ C₃) (starPartition (t₁.disjointUnion u) (fun ℓ => !σ ℓ)) := by
  rw [starPartition_disjointUnion]
  have p₁ := ((interface_interp_of_hasLeafSigns C₁ _ h₁).test_facts ht₁).1
  have pu := testSide_rootPar h₂ h₃ hu
  exact union_orth_rootRight hN (isPart_starPartition ⟨p₁.uniq⟩) (isPart_starPartition ⟨pu.uniq⟩)
    (fun _ h => p₁.loc.mem_of_starPartition h) (fun _ h => pu.loc.mem_of_starPartition h)
    (tests_starPartition_orth h₁ (fun ℓ h => hN ℓ (.inl h)) ht₁)
    (tests_starPartition_orth_rootPar h₂ h₃ (fun ℓ h => hN ℓ (.inr h)) hu)

end Iterated

end TranscendentalSyntax.MLL.LocalisedStellar.RelocPar
