import Probe.ErasedSeparation

namespace TranscendentalSyntax.MLL.ProbeLinear

open SourceStellar
open LocalisedStellar
open SitePartition (Part IsPart Tree Forest BlockPath Dom DualWitFamily blockIndex siteOf siteOf_key
  canon canon_spec canon_eq rel_of_blockIndex blockIndex_eq dualWitFamily_basic union Setting NoEmpty
  comp tree_of_compose forest_of_singletons forest_symm)

open Classical

/-! ## Colour trees on any partition of the leaves -/

section LeafPartitions

/-- **A partition of exactly the leaves of `Θ`.** -/
structure LeafPart (Θ : Placement) (Q : Part) : Prop where
  part : IsPart Q
  dom : ∀ ℓ, Q ℓ ℓ → placedSites Θ ℓ
  cover : ∀ ℓ, placedSites Θ ℓ → Q ℓ ℓ

variable {Θ : Placement} {Q : Part} {N : Nat} {c : StableSite → Branch}
  {Ψ : RawConstellation signature}

/-- **The members of the dual witness family are partitions of the leaves.** -/
theorem LeafPart.of_dualWitFamily (hΘ : PlacedApart Θ) {W : Part} (hW : DualWitFamily Θ W) :
    LeafPart Θ W :=
  let ⟨h₁, h₂, h₃⟩ := dualWitFamily_basic hΘ hW
  ⟨h₁, h₂, h₃⟩

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

include hQ hN in
/-- **The colour tree of a partition of the leaves has bounded support.** -/
theorem LeafPart.colourTree_supportBelow : (colourTree Θ Q N c).SupportBelow N := fun m hm => by
  obtain ⟨ℓ, hl, rfl⟩ := colourTree_isSome.mp hm
  exact hN _ (hQ.dom _ (IsPart.left hQ.part (canon_spec hl)))

include hQ in
theorem LeafPart.colourTree_located : Located (placedSites Θ) (colourTree Θ Q N c) := by
  intro m i x hx
  rcases colourTree_rayRef hx with rfl | ⟨ℓ, hl, -, -, rfl⟩
  · exact .inr (PlainTerm.var 0)
  · exact .inl ⟨_, _, _, hQ.dom ℓ hl, plainTerm_branchTerm _, rfl⟩

include hQ in
/-- **The colour tree of a partition of the leaves is a test side.** -/
theorem LeafPart.colourTree_testSide :
    TestSide (colourTree Θ Q N c) (placedSites Θ) (placedSign Θ) where
  loc := hQ.colourTree_located
  uniq := fun {ℓ k p k' p' t t'} h h' => by
    obtain ⟨-, rfl, rfl, -⟩ := colourTree_siteRay h
    obtain ⟨-, rfl, rfl, -⟩ := colourTree_siteRay h'
    rfl
  free := fun {ℓ k p k' p' t s} _ h' => by
    obtain ⟨-, -, -, e, -⟩ := colourTree_siteRay h'
    cases hs : placedSign Θ ℓ <;> rw [hs] at e <;> simp at e

include hQ hN in
/-- **The star partition of the colour tree of `Q` is `Q`.** -/
theorem LeafPart.starPartition_colourTree :
    starPartition (colourTree Θ Q N c) (fun ℓ => !placedSign Θ ℓ) = Q := by
  funext x y
  apply propext
  rw [starPartition]
  constructor
  · rintro ⟨m, hx, hy⟩
    obtain ⟨hlx, rfl⟩ := (holdsSite_colourTree_iff hN hQ.dom).mp hx
    obtain ⟨hly, e⟩ := (holdsSite_colourTree_iff hN hQ.dom).mp hy
    exact rel_of_blockIndex hQ.part hlx hly e
  · intro hxy
    exact ⟨blockIndex Q x, (holdsSite_colourTree_iff hN hQ.dom).mpr ⟨hQ.part.left hxy, rfl⟩,
      (holdsSite_colourTree_iff hN hQ.dom).mpr ⟨hQ.part.right hxy, blockIndex_eq hQ.part hxy⟩⟩

include hQ hN in
theorem LeafPart.colourTree_holds {m : Nat} (hm : (colourTree Θ Q N c m).isSome) :
    ∃ ℓ, HoldsSite (colourTree Θ Q N c) (fun ℓ => !placedSign Θ ℓ) m ℓ := by
  obtain ⟨ℓ, hl, rfl⟩ := colourTree_isSome.mp hm
  exact ⟨ℓ, (holdsSite_colourTree_iff hN hQ.dom).mpr ⟨hl, rfl⟩⟩

include hQ hN in
/-- **The colour tree of a partition of the leaves is in the universe**: it has no link. -/
theorem LeafPart.colourTree_universe : Universe (placedSites Θ) (colourTree Θ Q N c) := by
  have ray : ∀ {n q : Nat} {x : Term signature}, (colourTree Θ Q N c).rayRef n q = some x →
      PlainTerm x ∨ ∃ ℓ, placedSites Θ ℓ ∧ x = siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ)) :=
    fun {n q x} hx => by
      rcases colourTree_rayRef hx with rfl | ⟨ℓ, hl, -, -, rfl⟩
      · exact .inl (PlainTerm.var 0)
      · exact .inr ⟨ℓ, hQ.dom ℓ hl, rfl⟩
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hdl => ?_)
    (hQ.colourTree_supportBelow hN), fun k p x hx => ?_⟩
  · rcases ray hx with h | ⟨ℓ, -, rfl⟩
    · exact not_dual_plain_left h hdl
    · rcases ray hy with h | ⟨ℓ', -, rfl⟩
      · exact not_dual_plain_right h hdl
      · obtain ⟨e, rfl, -⟩ :=
          (dual_siteRay_iff (plainTerm_branchTerm _) (plainTerm_branchTerm _)).mp hdl
        cases hs : placedSign Θ ℓ <;> rw [hs] at e <;> simp at e
  · rcases ray hx with h | ⟨ℓ, hℓ, rfl⟩
    · exact .inr h
    · exact .inl ⟨_, ℓ, _, hℓ, plainTerm_branchTerm _, rfl⟩

include hQ hN in
/-- **A member's erased form beside the colour tree of a partition of the leaves**: site-matched,
with at most one partner and bounded support. -/
theorem LeafPart.frame_colourTree_facts (hv : VariableSide Θ Ψ) :
    SiteMatched Ψ (colourTree Θ Q N c) (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N ∧
      (frame Ψ (colourTree Θ Q N c)).AtMostOnePartner selectStable ∧
        ∃ M, (frame Ψ (colourTree Θ Q N c)).SupportBelow M := by
  have pT := hQ.colourTree_testSide (c := c) (N := N)
  obtain ⟨M, hM⟩ := hv.support
  exact ⟨siteMatched_of_varPayloads hv.side (variableSide_varRays hv) pT hN,
    frame_atMostOnePartner hv.side pT,
    ⟨_, ProofStructure.supportBelow_disjointUnion hM (hQ.colourTree_supportBelow hN)⟩⟩

include hQ hN in
/-- **The links beside an unsplit colouring are solved**, one substitution per star: in the
member's star `k`, a variable takes the colour of its chosen leaf. No tree is needed. -/
theorem LeafPart.frame_colourTree_solved (hv : VariableSide Θ Ψ) (hs : ¬ SplitBy c Ψ) :
    (frame Ψ (colourTree Θ Q N c)).LinksSolvedBySubstitutions selectStable
      (unsplitSubst Ψ c) := by
  obtain ⟨H, -, -⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  have κ_even : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {z : Nat},
      Ψ.rayRef k p = some (siteRay b ℓ (.var z)) →
        unsplitSubst Ψ c (2 * k) z = branchTerm (c ℓ) := by
    intro k p b ℓ z hr
    obtain ⟨p', b', hr'⟩ := chosenLeaf_spec hr
    have e : c (chosenLeaf Ψ k z) = c ℓ :=
      Classical.byContradiction fun hne' => hs ⟨k, p', p, b', b, _, ℓ, z, hr', hr, hne'⟩
    show (if 2 * k % 2 = 0 then branchTerm (c (chosenLeaf Ψ (2 * k / 2) z)) else .var z) = _
    rw [ite_eq_left (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega, e]
  have κ_odd : ∀ k, unsplitSubst Ψ c (2 * k + 1) = Term.var := fun k => by
    funext z
    show (if (2 * k + 1) % 2 = 0 then _ else Term.var z) = _
    rw [ite_eq_right (show ¬ (2 * k + 1) % 2 = 0 by omega)]
  intro i j r s hd
  have hl : (frame Ψ (colourTree Θ Q N c)).LinkedRefs selectStable (i, r.index.val)
      (j, s.index.val) := ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩
  obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, hab⟩ := H.links hl
  obtain ⟨b₀, ℓ₀, z, e₀⟩ := variableSide_varRays hv hA
  obtain ⟨-, -, rfl⟩ := siteRay_inj e₀
  obtain ⟨-, -, -, -, rfl⟩ := colourTree_siteRay hB
  have hrA : (frame Ψ (colourTree Θ Q N c)).rayRef (2 * k) p =
      some (siteRay (placedSign Θ ℓ) ℓ (.var z)) := ProofStructure.rayRef_even hA
  have hrB : (frame Ψ (colourTree Θ Q N c)).rayRef (2 * k' + 1) p' =
      some (siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ))) := rayRef_odd hB
  have side : ∀ {a : Nat} {q : IndexedRay (frame Ψ (colourTree Θ Q N c)) a} {n m : Nat}
      {x : Term signature}, (a, q.index.val) = (n, m) →
        (frame Ψ (colourTree Θ Q N c)).rayRef n m = some x → a = n ∧ q.value = x := by
    intro a q n m x e hx
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, hm⟩ := e
    have := q.rayRef_eq
    rw [hm, hx] at this
    exact ⟨rfl, (Option.some.inj this).symm⟩
  have value : Term.subst (unsplitSubst Ψ c (2 * k))
      (Term.underlying (siteRay (placedSign Θ ℓ) ℓ (.var z))) =
      Term.subst (unsplitSubst Ψ c (2 * k' + 1))
        (Term.underlying (siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ)))) := by
    rw [subst_underlying_siteRay _ _ _ (PlainTerm.var z),
      subst_underlying_siteRay _ _ _ (plainTerm_branchTerm _), κ_odd, subst_branchTerm]
    show Term.app _ (fun _ => unsplitSubst Ψ c (2 * k) z) = _
    rw [κ_even hA]
  rcases hab with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · obtain ⟨hi, hrv⟩ := side e₁ hrA
    obtain ⟨hj, hsv⟩ := side e₂ hrB
    have ei : unsplitSubst Ψ c i = unsplitSubst Ψ c (2 * k) := by rw [hi]
    have ej : unsplitSubst Ψ c j = unsplitSubst Ψ c (2 * k' + 1) := by rw [hj]
    rw [hrv, hsv, ei, ej]
    exact value
  · obtain ⟨hi, hrv⟩ := side e₁ hrB
    obtain ⟨hj, hsv⟩ := side e₂ hrA
    have ei : unsplitSubst Ψ c i = unsplitSubst Ψ c (2 * k' + 1) := by rw [hi]
    have ej : unsplitSubst Ψ c j = unsplitSubst Ψ c (2 * k) := by rw [hj]
    rw [hrv, hsv, ei, ej]
    exact value.symm

include hQ hN in
/-- **An unsplit member beside the colour tree of a partition that its star partition is a tree
with has one class.** -/
theorem LeafPart.frame_colourTree_singleClass (hv : VariableSide Θ Ψ)
    (ht : Tree N (starPartition Ψ (placedSign Θ)) Q) (hne : ∃ k, (Ψ k).isSome)
    (hs : ¬ SplitBy c Ψ) : (frame Ψ (colourTree Θ Q N c)).SingleClass selectStable := by
  obtain ⟨H, hone, M, hsupp⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  have hst := hQ.starPartition_colourTree hN (c := c)
  have hac : DependencyAcyclic (frame Ψ (colourTree Θ Q N c)) selectStable :=
    H.dependencyAcyclic (by rw [hst]; exact ht.forest)
  have hreach := H.linkReach (by rw [hst]; exact ht.connected) hv.holds
    (fun _ hm => hQ.colourTree_holds hN hm)
  obtain ⟨k, hk⟩ := hne
  have ho : ((frame Ψ (colourTree Θ Q N c)) (2 * k)).isSome := by
    show (Ψ.disjointUnion _ (2 * k)).isSome
    rw [RawConstellation.disjointUnion_even]
    exact hk
  exact singleClass_of_solvedTreeBySubstitutions hsupp hone hac ⟨⟨_, ho⟩⟩ hreach
    (hQ.frame_colourTree_solved hN hv hs)

end LeafPartitions

/-! ## The double-link test `T_Q` (agent S's family) -/

section Transversal

variable {Θ : Placement} {P : Part} {a b : StableSite} {N : Nat}

/-- **The sites of `q₀`**: `a`, `b`, and the canonical member of every other block of `P`. -/
def tqSites (Θ : Placement) (P : Part) (a b : StableSite) : StableSite → Prop :=
  fun x => x = a ∨ x = b ∨ (placedSites Θ x ∧ canon P x = x ∧ ¬ P x a ∧ ¬ P x b)

/-- **The partition of `T_Q`**: the sites `L₁` as one block, every other leaf alone. -/
def tqPart (Θ : Placement) (L₁ : StableSite → Prop) : Part :=
  union (fun x y => L₁ x ∧ L₁ y) (fun x y => x = y ∧ placedSites Θ x ∧ ¬ L₁ x)

theorem tqSites_site (ha : placedSites Θ a) (hb : placedSites Θ b) {x : StableSite}
    (h : tqSites Θ P a b x) : placedSites Θ x := by
  rcases h with rfl | rfl | ⟨h, -⟩
  · exact ha
  · exact hb
  · exact h

/-- **Every leaf's block meets the sites of `q₀`.** -/
theorem exists_tqSites (hP : IsPart P) (hdom : ∀ ℓ, P ℓ ℓ ↔ placedSites Θ ℓ) {z : StableSite}
    (hz : placedSites Θ z) : ∃ x, tqSites Θ P a b x ∧ P x z := by
  by_cases hza : P z a
  · exact ⟨a, .inl rfl, hP.symm hza⟩
  by_cases hzb : P z b
  · exact ⟨b, .inr (.inl rfl), hP.symm hzb⟩
  have hc : P (canon P z) z := canon_spec ((hdom z).mpr hz)
  exact ⟨canon P z, .inr (.inr ⟨(hdom _).mp (hP.left hc), canon_eq hP hc,
    fun h => hza (hP.trans (hP.symm hc) h), fun h => hzb (hP.trans (hP.symm hc) h)⟩), hc⟩

/-- **The sites of `q₀` meet each block at most once.** -/
theorem tqSites_unique (hP : IsPart P) (hab : ¬ P a b) {x y : StableSite}
    (hx : tqSites Θ P a b x) (hy : tqSites Θ P a b y) (hxy : P x y) : x = y := by
  rcases hx with rfl | rfl | ⟨-, hcx, hxa, hxb⟩ <;>
    rcases hy with rfl | rfl | ⟨-, hcy, hya, hyb⟩
  · rfl
  · exact absurd hxy hab
  · exact absurd (hP.symm hxy) hya
  · exact absurd (hP.symm hxy) hab
  · rfl
  · exact absurd (hP.symm hxy) hyb
  · exact absurd hxy hxa
  · exact absurd hxy hxb
  · rw [← hcx, ← hcy]
    exact canon_eq hP hxy

/-- **`T_Q`'s partition is a partition of the leaves.** -/
theorem leafPart_tqPart {L₁ : StableSite → Prop} (hL₁ : ∀ x, L₁ x → placedSites Θ x) :
    LeafPart Θ (tqPart Θ L₁) where
  part := by
    refine ⟨fun h => h.elim (fun h => .inl ⟨h.2, h.1⟩) (fun ⟨e, h, h'⟩ => .inr ⟨e.symm, e ▸ h, e ▸ h'⟩),
      fun {x y z} h h' => ?_⟩
    rcases h with ⟨hx, hy⟩ | ⟨rfl, hx, hx'⟩
    · rcases h' with ⟨-, hz⟩ | ⟨rfl, -, hy'⟩
      · exact .inl ⟨hx, hz⟩
      · exact absurd hy hy'
    · exact h'
  dom := fun ℓ h => h.elim (fun h => hL₁ ℓ h.1) (fun h => h.2.1)
  cover := fun ℓ h => (Classical.em (L₁ ℓ)).elim (fun h' => .inl ⟨h', h'⟩)
    (fun h' => .inr ⟨rfl, h, h'⟩)

/-- **Through singletons, a block path stays in one block.** -/
theorem blockPath_singletons {Y : Part} (hP : IsPart P) (hY : ∀ x y, Y x y → x = y) :
    ∀ {x y : StableSite}, BlockPath P Y x y → P x x → P x y := by
  intro x y h
  induction h with
  | left h => exact fun _ => h
  | right h =>
      intro hx
      rw [← hY _ _ h]
      exact hx
  | trans _ _ ih₁ ih₂ =>
      intro hx
      have h₁ := ih₁ hx
      exact hP.trans h₁ (ih₂ (hP.right h₁))

/-- **The star partition is a tree with `T_Q`'s partition** when `q₀` meets each block exactly
once: main's composition lemma (`tree_of_compose`), the singletons contracted away. -/
theorem tree_tqPart (hP : IsPart P) (hdom : ∀ ℓ, P ℓ ℓ ↔ placedSites Θ ℓ)
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {L₁ : StableSite → Prop}
    (hex : ∀ z, placedSites Θ z → ∃ x, L₁ x ∧ P x z)
    (huniq : ∀ x y, L₁ x → L₁ y → P x y → x = y) (hne : ∃ x, L₁ x) :
    Tree N P (tqPart Θ L₁) := by
  let X : Part := fun x y => L₁ x ∧ L₁ y
  let Y : Part := fun x y => x = y ∧ placedSites Θ x ∧ ¬ L₁ x
  have hX : IsPart X := ⟨fun h => ⟨h.2, h.1⟩, fun h h' => ⟨h.1, h'.2⟩⟩
  have hY : IsPart Y := ⟨fun ⟨e, h, h'⟩ => ⟨e.symm, e ▸ h, e ▸ h'⟩,
    fun ⟨e, h, h'⟩ ⟨e', _, _⟩ => ⟨e.trans e', h, h'⟩⟩
  have S : Setting L₁ P X Y := ⟨hP, hX, hY, fun _ h => h.1, fun _ h => h.2.2⟩
  have hNd : ∀ ℓ, Dom P Y ℓ → ℓ.key < N := fun ℓ h =>
    hN ℓ (h.elim (fun h => (hdom ℓ).mp h) (fun h => h.2.1))
  have hf : Forest N P Y := forest_of_singletons fun _ _ h => h.1
  have hne' : NoEmpty P Y L₁ := fun z hz => by
    obtain ⟨x, hx, hxz⟩ := hex z (hz.elim (fun h => (hdom z).mp h) (fun h => h.2.1))
    exact ⟨x, hx, hP.left hxz, .left hxz⟩
  have hc : ∀ x y, comp P Y L₁ x y → x = y := fun x y ⟨hx, hxx, hy, _, hp⟩ =>
    huniq x y hx hy (blockPath_singletons hP (fun _ _ h => h.1) hp hxx)
  have ht : Tree N (comp P Y L₁) X := by
    refine ⟨forest_symm (forest_of_singletons hc), fun x y hx hy => ?_, ?_⟩
    · exact .right ⟨hx.elim (fun h => h.1) (fun h => h.1), hy.elim (fun h => h.1) (fun h => h.1)⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, .inr ⟨hx, hx⟩⟩
  exact tree_of_compose S hNd hf hne' ht

end Transversal

/-! ## The verdicts of `T_Q` -/

section Verdicts

variable {Θ : Placement} {Q : Part} {N : Nat} {c : StableSite → Branch}
  {Ψ : RawConstellation signature}

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

include hQ hN in
/-- **Every ray beside the colour tree that has a colour has exactly one partner**: a member's ray
the tree's ray at its leaf, a tree's site ray the member's ray at its leaf. -/
theorem LeafPart.frame_colourTree_uniquePartners (hv : VariableSide Θ Ψ) :
    (frame Ψ (colourTree Θ Q N c)).UniquePartners selectStable := by
  obtain ⟨H, hone, -⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  intro i r hr
  have hx := r.rayRef_eq
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · rename_i hi
    obtain ⟨b, ℓ, z, e⟩ := variableSide_varRays hv hx
    rw [e] at hx
    obtain ⟨-, hℓ, rfl⟩ := hv.side.rayRef_siteRay hx
    have hT := colourTree_ray (Θ := Θ) (c := c) (hQ.cover ℓ hℓ) (hN ℓ hℓ)
    obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := Ψ) hT)
    have hd : Dual selectStable r.value s.value := by
      rw [e, hs]
      exact H.dual hx hT
    exact ⟨_, s, hd, fun j' s' hd' => by
      obtain ⟨e₁, e₂⟩ := hone r s s' hd hd'
      exact ⟨e₁.symm, e₂.symm⟩⟩
  · rcases colourTree_rayRef hx with e | ⟨ℓ, hl, -, -, e⟩
    · exact absurd (e ▸ hr) (PlainTerm.not_hasSelectedColour (PlainTerm.var 0))
    · obtain ⟨k, p, t, hk⟩ := hv.cover ℓ (hQ.dom ℓ hl)
      obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef
        (ProofStructure.rayRef_even (Ψ := colourTree Θ Q N c) hk)
      have hd : Dual selectStable r.value s.value := by
        rw [e, hs]
        exact (H.dual hk (colourTree_ray (Θ := Θ) (c := c) hl (hN ℓ (hQ.dom ℓ hl)))).symm
      exact ⟨_, s, hd, fun j' s' hd' => by
        obtain ⟨e₁, e₂⟩ := hone r s s' hd hd'
        exact ⟨e₁.symm, e₂.symm⟩⟩

include hQ hN in
/-- **A double link to one star of the colour tree gives infinitely many classes**: two leaves in
one star of the member and in one block of `Q` give a closed walk of two distinct links, and every
diagram is correct when the colouring splits no class. -/
theorem LeafPart.frame_colourTree_not_finiteClasses (hv : VariableSide Θ Ψ) (hs : ¬ SplitBy c Ψ)
    {x y : StableSite} (hxy : x ≠ y) (hQxy : Q x y)
    (hP : starPartition Ψ (placedSign Θ) x y) :
    ¬ (frame Ψ (colourTree Θ Q N c)).FiniteClasses selectStable := by
  obtain ⟨H, -, M, hsupp⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  obtain ⟨k, ⟨px, tx, hx⟩, ⟨py, ty, hy⟩⟩ := hP
  have hlx := hQ.part.left hQxy
  have hly := hQ.part.right hQxy
  have hTx := colourTree_ray (Θ := Θ) (c := c) hlx (hN x (hQ.dom x hlx))
  have hTy := colourTree_ray (Θ := Θ) (c := c) hly (hN y (hQ.dom y hly))
  rw [← blockIndex_eq hQ.part hQxy] at hTy
  obtain ⟨rx, -, hrx⟩ := RawConstellation.exists_ray_of_rayRef
    (ProofStructure.rayRef_even (Ψ := colourTree Θ Q N c) hx)
  obtain ⟨sx, hsx₁, hsx⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := Ψ) hTx)
  obtain ⟨ry, -, hry⟩ := RawConstellation.exists_ray_of_rayRef
    (ProofStructure.rayRef_even (Ψ := colourTree Θ Q N c) hy)
  obtain ⟨sy, hsy₁, hsy⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := Ψ) hTy)
  let ex : DependencyEdge (frame Ψ (colourTree Θ Q N c)) selectStable :=
    ⟨_, _, rx, sx, by rw [hrx, hsx]; exact H.dual hx hTx⟩
  let ey : DependencyEdge (frame Ψ (colourTree Θ Q N c)) selectStable :=
    ⟨_, _, ry, sy, by rw [hry, hsy]; exact H.dual hy hTy⟩
  have hw : DependencyWalk (⟨ex, false⟩ : DependencyDart _ _) ⟨ey, true⟩ := by
    refine .cons rfl (fun hrev => hxy ?_) (.single _)
    have e := hrev.2.1
    simp only [DependencyDart.tailPosition, DependencyDart.headPosition, ↓reduceIte] at e
    exact StableSite.key_injective (hsx₁.symm.trans (e.symm.trans hsy₁))
  exact RawConstellation.not_finiteClasses_of_closedWalk_of_diagramsCorrect hsupp
    (hQ.frame_colourTree_uniquePartners hN hv)
    (RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect
      (hQ.frame_colourTree_solved hN hv hs)) hw rfl

include hQ hN in
/-- **An unsplit member whose star partition is a tree with `Q` passes the colour tree of `Q`.** -/
theorem LeafPart.orthogonal_colourTree (hv : VariableSide Θ Ψ)
    (ht : Tree N (starPartition Ψ (placedSign Θ)) Q) (hne : ∃ k, (Ψ k).isSome)
    (hs : ¬ SplitBy c Ψ) : Orthogonal (placedSites Θ) (colourTree Θ Q N c) Ψ := by
  have hsc := hQ.frame_colourTree_singleClass hN hv ht hne hs
  obtain ⟨-, hone, M, hsupp⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  have e := RawConstellation.disjointUnion_comm Ψ (colourTree Θ Q N c)
  have hu : Universe (placedSites Θ) (frame Ψ (colourTree Θ Q N c)) :=
    ⟨⟨⟨M, hsupp⟩, hone, hsc.finiteClasses⟩, frame_located hv.side hQ.colourTree_testSide⟩
  exact ⟨hu.of_equiv (fun _ h => h) e, hsc.of_presentationEquiv e⟩

include hQ hN in
/-- **A member with two leaves in one star and in one block of `Q` fails the colour tree of `Q`**,
when the colouring splits no class: the union has infinitely many classes. -/
theorem LeafPart.not_orthogonal_colourTree (hv : VariableSide Θ Ψ) (hs : ¬ SplitBy c Ψ)
    {x y : StableSite} (hxy : x ≠ y) (hQxy : Q x y)
    (hP : starPartition Ψ (placedSign Θ) x y) :
    ¬ Orthogonal (placedSites Θ) (colourTree Θ Q N c) Ψ := fun ho =>
  hQ.frame_colourTree_not_finiteClasses hN hv hs hxy hQxy hP
    (ho.1.1.2.2.of_presentationEquiv (RawConstellation.disjointUnion_comm _ _))

end Verdicts

/-! ## Case 1: different star partitions -/

section StarPartitions

variable {Θ : Placement} {Φ₁ Φ₂ : RawConstellation signature}

/-- **A constant colouring splits no class.** -/
theorem not_splitBy_const (Ψ : RawConstellation signature) : ¬ SplitBy (fun _ => .left) Ψ :=
  fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h rfl

/-- **Case 1 (agent S's family): different star partitions are separated** by the colour tree of
`T_Q`'s partition. With `a` and `b` in one star of `Φ₂` and in different stars of `Φ₁`, `q₀` holds
`a`, `b` and one leaf of every other star of `Φ₁`: `Φ₁` beside it is one solved tree, and `Φ₂`
beside it has a double link to `q₀`, so infinitely many classes. -/
theorem exists_test_of_starPartition (hΘ : PlacedApart Θ) (h₁ : SignTested Θ Φ₁)
    (h₂ : SignTested Θ Φ₂) {a b : StableSite}
    (h₂ab : starPartition (erasePlain Φ₂) (placedSign Θ) a b)
    (h₁ab : ¬ starPartition (erasePlain Φ₁) (placedSign Θ) a b) :
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₁ ∧
      ¬ Orthogonal (placedSites Θ) T Φ₂ := by
  obtain ⟨hv₁, -⟩ := variableSide_of_signTested hΘ h₁
  obtain ⟨hv₂, -⟩ := variableSide_of_signTested hΘ h₂
  have hP : IsPart (starPartition (erasePlain Φ₁) (placedSign Θ)) :=
    isPart_starPartition ⟨hv₁.side.uniq⟩
  have hdom : ∀ ℓ, starPartition (erasePlain Φ₁) (placedSign Θ) ℓ ℓ ↔ placedSites Θ ℓ :=
    fun ℓ => ⟨fun ⟨_, h, _⟩ => holds_site hv₁ h,
      fun h => let ⟨k, hk⟩ := hv₁.cover ℓ h; ⟨k, hk, hk⟩⟩
  obtain ⟨k₂, ha₂, hb₂⟩ := h₂ab
  have ha : placedSites Θ a := holds_site hv₂ ha₂
  have hb : placedSites Θ b := holds_site hv₂ hb₂
  have hab : a ≠ b := fun e => h₁ab (e ▸ (hdom a).mpr ha)
  have hQ : LeafPart Θ (tqPart Θ (tqSites Θ
      (starPartition (erasePlain Φ₁) (placedSign Θ)) a b)) :=
    leafPart_tqPart fun _ h => tqSites_site ha hb h
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have ht := tree_tqPart (N := N) hP hdom hN (fun z hz => exists_tqSites hP hdom hz)
    (fun x y hx hy hxy => tqSites_unique hP h₁ab hx hy hxy) ⟨a, .inl rfl⟩
  have hQab : tqPart Θ (tqSites Θ (starPartition (erasePlain Φ₁) (placedSign Θ)) a b)
      a b := .inl ⟨.inl rfl, .inr (.inl rfl)⟩
  obtain ⟨k₁, hk₁⟩ := hv₁.cover a ha
  refine ⟨colourTree Θ _ N (fun _ => .left), hQ.colourTree_universe hN, ?_, ?_⟩
  · rw [orthogonal_erasedEquivalent_iff (erasedEquivalent_erasePlain Φ₁)]
    exact hQ.orthogonal_colourTree hN hv₁ ht ⟨k₁, holds_isSome hk₁⟩ (not_splitBy_const _)
  · rw [orthogonal_erasedEquivalent_iff (erasedEquivalent_erasePlain Φ₂)]
    exact hQ.not_orthogonal_colourTree hN hv₂ (not_splitBy_const _) hab hQab ⟨k₂, ha₂, hb₂⟩

end StarPartitions

end TranscendentalSyntax.MLL.ProbeLinear
