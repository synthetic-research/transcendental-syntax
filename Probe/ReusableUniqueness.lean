import Probe.ReusableAssembly
import Probe.ReusablePayloads

/-!
# Research probe (#58, C3), review 29: Theorem D4, uniqueness, and D4 in full

**Never merged into main.** Part of the probe of review 29 on R00 separation and the reusable
objects, branch `research/c3-r00-separation`.

**Step 8, uniqueness** (agent D, §5).
- **Up to `~E`** (`counitCocomm_unique`): one counit law and cocommutativity up to `~E` determine
  `δ` and `ε` up to `~E`: `δ ~E δ_A` and `ε ~E ε_A`. By Fact 0 (`erasedEquivalent_iff_blocks`):
  - the star partitions agree: `δ`'s blocks are the triples (step 4, `starPartition_copy_iff`),
    and so are `δ_A`'s, since `A` is a `⅋` of negative literals (step 7) and then the canonical
    structure satisfies (i) too (`d4_proved`); `ε`'s blocks are single leaves (`counit_discrete`:
    a star of `ε` holding two leaves would join their triples in the counit law's cut, through the
    wires (`counit_reach`), against the counit law's partition), and so are `ε_A`'s;
  - the payloads are one variable per triple and per leaf (step 6), for the pair and for the
    canonical structure alike, so the blocks are variants (`exists_perm_var`).
- **Up to `~ps`** (`commParComonoid_unique`): under (ii) the counit law holds up to `~ps`, and the
  identity has no plain ray (`counit_composite_noPlain`), so neither `δ` nor `ε` has one
  (`commParComonoid_noPlain`: a plain ray of either is a free ray of its component of the cut, so a
  ray of the frozen contraction, `counit_plain_composite`); a constellation with no plain ray is its
  own erasure (`erasePlain_eq_self`), so `~E` is `~ps` there, for the pair and for the canonical
  structure.

**Theorem D4** (`d4 : D4Statement`): (i) ⇔ (iii) and (ii) ⇔ (iii), with the structure unique, up to
`~E` under (i) and up to `~ps` under (ii). (iii) ⇒ (ii) ⇒ (i) is `d4_proved`; (i) ⇒ (iii) is step 7
(`copy_signs`).

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.ProbeR00

open SourceStellar
open LocalisedStellar

open Classical

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## The partitions -/

section Partitions

/-- **The triple of a leaf route.** -/
def InTriple (π : List Branch) (x : StableSite) : Prop :=
  x = .address (0, π) ∨ x = .address (1, π) ∨ x = .address (2, π)

theorem inTriple_address {π : List Branch} {i : Nat} (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    InTriple π (.address (i, π)) := by
  rcases hi with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- **Under (i), the copy's blocks are the triples.** -/
theorem starPartition_copy_iff {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) (x y : StableSite) :
    starPartition δ (placedSign (copyPlacement A)) x y ↔
      ∃ π ∈ A.leafRoutes, InTriple π x ∧ InTriple π y := by
  have htr := copy_triples hMGU A δ ε h
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  constructor
  · rintro ⟨k, hx, hy⟩
    obtain ⟨i, π, hi, hπ, rfl⟩ := copy_leaf (s₀.holds_site hx)
    obtain ⟨k₀, hk₀⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
    have hk₀x := (htr π hπ k₀ hk₀ (.address (i, π))).mpr (inTriple_address hi)
    obtain rfl := AtMostOneRayPerSite.star_eq s₀.uniq hx hk₀x
    exact ⟨π, hπ, (htr π hπ k hk₀ _).mp hx, (htr π hπ k hk₀ _).mp hy⟩
  · rintro ⟨π, hπ, hx, hy⟩
    obtain ⟨k₀, hk₀⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
    exact ⟨k₀, (htr π hπ k₀ hk₀ _).mpr hx, (htr π hπ k₀ hk₀ _).mpr hy⟩

/-- **Under (i), every star of the copy is the triple of a leaf route.** -/
theorem copy_star_triple {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) {k : Nat} (hk : (δ k).isSome) :
    ∃ π ∈ A.leafRoutes, ∀ ℓ, HoldsSite δ (placedSign (copyPlacement A)) k ℓ ↔ InTriple π ℓ := by
  have htr := copy_triples hMGU A δ ε h
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  obtain ⟨ℓ₀, hℓ₀⟩ := s₀.holds k hk
  obtain ⟨i, π, hi, hπ, rfl⟩ := copy_leaf (s₀.holds_site hℓ₀)
  obtain ⟨k₀, hk₀⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
  have hk₀x := (htr π hπ k₀ hk₀ (.address (i, π))).mpr (inTriple_address hi)
  obtain rfl := AtMostOneRayPerSite.star_eq s₀.uniq hℓ₀ hk₀x
  exact ⟨π, hπ, htr π hπ k hk₀⟩

/-- **The leaves of the counit placement.** -/
theorem discard_leaf {A : Formula} {ℓ : StableSite} (h : placedSites (discardPlacement A) ℓ) :
    ∃ π, π ∈ A.leafRoutes ∧ ℓ = .address (0, π) := by
  obtain ⟨c, hc, hcℓ⟩ := h
  simp only [rootPlacement, List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route _ _).mp hcℓ
  exact ⟨π, by rwa [Formula.leafRoutes_dual] at hπ, by simp⟩

/-- **In the counit law's cut, the triple of `π` reaches every star of the counit holding `π`**: through
the wire of `π`. -/
theorem counit_reach {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) {π : List Branch} (hπ : π ∈ A.leafRoutes) {k₀ : Nat}
    (hk₀ : HoldsSite δ (placedSign (copyPlacement A)) k₀ (.address (0, π))) {m : Nat}
    (hm : HoldsSite ε (placedSign (discardPlacement A)) m (.address (0, π))) :
    (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).LinkReach
      (siteColours (cutSites A (2, []) (3, []))) (4 * k₀) (2 * m + 1) := by
  have htr := copy_triples hMGU A δ ε h
  have hΘ := h.1.arrow.apart
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  obtain ⟨hK, hY, -⟩ := counit_cut_facts hMGU h.1 h.2.1
  have hk₂ := (htr π hπ k₀ hk₀ (.address (2, π))).mpr (.inr (.inr rfl))
  obtain ⟨p₂, y, hp₂⟩ := hk₂
  rw [leafSign_copy hΘ hπ (.inr rfl)] at hp₂
  have hy : PlainTerm y := (h.1.arrow.mem.1.2.rayRef_siteRay hp₂).1
  have hR₂ : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (4 * k₀) p₂ =
      some (siteRay (!isNegativeRoute A π) (.address (2, π)) y) := by
    rw [show 4 * k₀ = 2 * (2 * k₀) by omega]
    exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hp₂)
  obtain ⟨j, hw₀, hw₁⟩ := counit_wire hπ
  obtain ⟨p, t, hp⟩ := hm
  rw [leafSign_discard hπ] at hp
  have hp' := rayRef_relocate_of_rayRef (ρ := discardRel A) hp
  rw [discardRel_map] at hp'
  have hR₃ : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (2 * m + 1) p =
      some (siteRay (isNegativeRoute A π) (.address (3, π)) t) := rayRef_odd hp'
  have ht : PlainTerm t := (hY.1.2.rayRef_siteRay hp').1
  have d₁ : Dual (siteColours (cutSites A (2, []) (3, [])))
      (siteRay (!isNegativeRoute A π) (.address (2, π)) y)
      (siteRay (isNegativeRoute A π) (.address (2, π)) X) :=
    (dual_siteColours_iff hy (PlainTerm.var 0)).mpr
      ⟨cutSites_high hπ (.inl rfl), rfl, rfl, unifiable_var_right y 0⟩
  have d₂ : Dual (siteColours (cutSites A (2, []) (3, [])))
      (siteRay (!isNegativeRoute A π) (.address (3, π)) X)
      (siteRay (isNegativeRoute A π) (.address (3, π)) t) :=
    (dual_siteColours_iff (PlainTerm.var 0) ht).mpr
      ⟨cutSites_high hπ (.inr rfl), rfl, rfl, unifiable_var 0 t⟩
  have l₁ := RawConstellation.linked_of_rayRef (a := (4 * k₀, p₂)) (b := (2 * (2 * j + 1), 0))
    hR₂ (ProofStructure.rayRef_even (rayRef_odd hw₀)) d₁
  have l₂ := RawConstellation.linked_of_rayRef (a := (2 * (2 * j + 1), 1)) (b := (2 * m + 1, p))
    (ProofStructure.rayRef_even (rayRef_odd hw₁)) hR₃ d₂
  exact .tail (.tail .refl l₁) l₂

/-- **Under (i), every star of the counit holds one leaf**: a star holding two would join their
triples in the counit law's cut, against the counit law's partition. -/
theorem counit_discrete {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) {m : Nat} {x y : StableSite}
    (hx : HoldsSite ε (placedSign (discardPlacement A)) m x)
    (hy : HoldsSite ε (placedSign (discardPlacement A)) m y) : x = y := by
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  have sε := admissibleShaped_of_isAdmissibleArrow (by simp [rootPlacement]) h.2.1
  have hΘ := h.1.arrow.apart
  obtain ⟨π, hπ, rfl⟩ := discard_leaf (sε.holds_site hx)
  obtain ⟨π', hπ', rfl⟩ := discard_leaf (sε.holds_site hy)
  obtain ⟨k, hk⟩ := s₀.cover _ (leaf_copy hπ (.inl rfl))
  obtain ⟨k', hk'⟩ := s₀.cover _ (leaf_copy hπ' (.inl rfl))
  have hr := (counit_reach hMGU h hπ hk hx).trans (counit_reach hMGU h hπ' hk' hy).symm
  obtain ⟨hK, hY, N, H, he⟩ := counit_cut_facts hMGU h.1 h.2.1
  have hlocδ : Located (placedSites (copyPlacement A)) δ := h.1.arrow.mem.1.2
  have hloc : Located (fun _ => True) (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)) :=
    located_frame (located_frame (hlocδ.mono fun _ _ => trivial) (hK.1.2.mono fun _ _ => trivial))
      (hY.1.2.mono fun _ _ => trivial)
  obtain ⟨p, t, hp⟩ := hk
  obtain ⟨p', t', hp'⟩ := hk'
  rw [placedSign_copy_low hΘ hπ (.inl rfl)] at hp
  rw [placedSign_copy_low hΘ hπ' (.inl rfl)] at hp'
  have hF := (starPartition_frozen_iff hMGU H hloc (not_cutSites_low (.inl rfl) π)
    (not_cutSites_low (.inl rfl) π')).mpr ⟨(4 * k, p), (4 * k', p'), t, t',
      by rw [show 4 * k = 2 * (2 * k) by omega]
         exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hp),
      by rw [show 4 * k' = 2 * (2 * k') by omega]
         exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hp'), hr⟩
  rw [starPartition_presentationEquivalent he] at hF
  rcases (counit_partition hMGU A δ ε h π hπ _).mp hF with e | e <;>
    simp only [StableSite.address.injEq, Prod.mk.injEq] at e
  · rw [e.2]
  · omega

/-- **Under (i), the counit's blocks are single leaves.** -/
theorem starPartition_discard_iff {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) (x y : StableSite) :
    starPartition ε (placedSign (discardPlacement A)) x y ↔
      x = y ∧ placedSites (discardPlacement A) x := by
  have sε := admissibleShaped_of_isAdmissibleArrow (by simp [rootPlacement]) h.2.1
  constructor
  · rintro ⟨m, hx, hy⟩
    exact ⟨counit_discrete hMGU h hx hy, sε.holds_site hx⟩
  · rintro ⟨rfl, hl⟩
    obtain ⟨m, hm⟩ := sε.cover _ hl
    exact ⟨m, hm, hm⟩

end Partitions

/-! ## Step 8: uniqueness up to `~E` -/

section UniqueE

/-- **A permutation sending one variable to another.** -/
theorem exists_perm_var (x x' : Nat) : ∃ ν : VariablePermutation, ν.forward x = x' := by
  obtain ⟨ν, hν⟩ := VariablePermutation.exists_extending [(x, x')] (by
    intro p hp q hq
    simp only [List.mem_singleton] at hp hq
    subst hp hq
    exact ⟨fun _ => rfl, fun _ => rfl⟩)
  exact ⟨ν, hν (x, x') (List.mem_singleton.mpr rfl)⟩

/-- **Step 8, uniqueness up to `~E`**: under (i), `δ ~E δ_A` and `ε ~E ε_A`. -/
theorem counitCocomm_unique {A : Formula} {δ ε : RawConstellation signature}
    (h : CounitCocomm hMGU A δ ε) :
    ErasedEquivalent δ (copyArrow A) ∧ ErasedEquivalent ε (discardArrow A) := by
  have hA := copy_signs hMGU A δ ε h
  have hcan := (d4_proved hMGU A).2.1 hA
  have hne : copyPlacement A ≠ [] := by simp [rootPlacement]
  have hne' : discardPlacement A ≠ [] := by simp [rootPlacement]
  have s₀ := admissibleShaped_of_isAdmissibleArrow hne h.1
  have sc := admissibleShaped_of_isAdmissibleArrow hne hcan.1
  have sε := admissibleShaped_of_isAdmissibleArrow hne' h.2.1
  have sd := admissibleShaped_of_isAdmissibleArrow hne' hcan.2.1
  refine ⟨(erasedEquivalent_iff_blocks s₀ sc).mpr ⟨?_, ?_⟩,
    (erasedEquivalent_iff_blocks sε sd).mpr ⟨?_, ?_⟩⟩
  · funext x y
    exact propext ((starPartition_copy_iff hMGU h x y).trans
      (starPartition_copy_iff hMGU hcan x y).symm)
  · intro k hk
    obtain ⟨π, hπ, hkπ⟩ := copy_star_triple hMGU h hk
    obtain ⟨⟨x, hx⟩, -⟩ := copy_payloads hMGU A δ ε h π hπ
    obtain ⟨⟨x', hx'⟩, -⟩ := copy_payloads hMGU A _ _ hcan π hπ
    obtain ⟨ν, hν⟩ := exists_perm_var x x'
    refine ⟨ν, fun ℓ hℓ => ?_⟩
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 3 ∧ ℓ = .address (i, π) := by
      rcases (hkπ ℓ).mp hℓ with rfl | rfl | rfl
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
    rw [hx i hi, hx' i hi]
    show Term.var x' = Term.var (ν.forward x)
    rw [hν]
  · funext x y
    exact propext ((starPartition_discard_iff hMGU h x y).trans
      (starPartition_discard_iff hMGU hcan x y).symm)
  · intro m hm
    obtain ⟨ℓ₀, hℓ₀⟩ := sε.holds m hm
    obtain ⟨π, hπ, rfl⟩ := discard_leaf (sε.holds_site hℓ₀)
    obtain ⟨-, w, hw⟩ := copy_payloads hMGU A δ ε h π hπ
    obtain ⟨-, w', hw'⟩ := copy_payloads hMGU A _ _ hcan π hπ
    obtain ⟨ν, hν⟩ := exists_perm_var w w'
    refine ⟨ν, fun ℓ hℓ => ?_⟩
    obtain rfl := counit_discrete hMGU h hℓ hℓ₀
    rw [hw, hw']
    show Term.var w' = Term.var (ν.forward w)
    rw [hν]

end UniqueE

/-! ## Step 8: uniqueness up to `~ps` -/

section UniquePs

/-- `decide` of a true proposition, for any decision procedure. -/
theorem decide_true_of {p : Prop} (inst : Decidable p) (hp : p) : @decide p inst = true := by
  cases inst with
  | isFalse hn => exact absurd hp hn
  | isTrue _ => rfl

/-- **A constellation with no plain ray is its own erasure.** -/
theorem erasePlain_eq_self {Φ : RawConstellation signature}
    (h : ∀ k p x, Φ.rayRef k p = some x → ¬ PlainTerm x) : erasePlain Φ = Φ := by
  funext k
  cases hk : Φ k with
  | none =>
      show (Φ k).map _ = _
      rw [hk]
      rfl
  | some s =>
      show (Φ k).map _ = _
      rw [hk]
      simp only [Option.map_some, Option.some.injEq]
      rw [List.filter_eq_self.mpr]
      · exact listStar_ofFn s
      · intro t ht
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
        have hr : Φ.rayRef k i.val = some (s.2 i) := by
          rw [rayRef_of_some hk, dite_eq_left i.isLt]
        exact decide_true_of _ (h _ _ _ hr)

/-- **The composite of the counit law, `~ps` to the identity, has no plain ray**: the identity has
none, and forgetting the sites of plain rays keeps plain rays plain. -/
theorem counit_composite_noPlain {A : Formula} {C : RawConstellation signature}
    (hps : PlainSiteEquivalent C (rootIdent A)) :
    ∀ k p y, C.rayRef k p = some y → ¬ PlainTerm y := by
  intro k p y hy hpl
  obtain ⟨e⟩ := hps
  obtain ⟨κ, β, π, hf, -, -, -⟩ := presentationEquiv_refMap e
  have h₁ : (C.mapRays forgetSite).rayRef k p = some (forgetSite y) := by
    rw [RawConstellation.rayRef_mapRays, hy]
    rfl
  have h₂ := hf h₁
  rw [RawConstellation.rayRef_mapRays] at h₂
  obtain ⟨y', hy', e'⟩ := Option.map_eq_some_iff.mp h₂
  have hpl' : PlainTerm (forgetSite y') := by
    rw [e']
    exact PlainTerm.rename _ (plainTerm_forgetSite_iff.mpr hpl)
  have hpy' := plainTerm_forgetSite_iff.mp hpl'
  unfold rootIdent at hy'
  rw [etaWires_eq_ofPairs] at hy'
  obtain ⟨-, z, -, ez⟩ := rayRef_ofPairs_lt hy'
  rw [ez] at hpy'
  exact siteRay_not_plain hpy'

/-- **A plain ray reached in the counit law's cut is a ray of the composite.** -/
theorem counit_plain_composite {A : Formula} {δ ε : RawConstellation signature}
    (hδ : IsAdmissibleArrow (copyPlacement A) δ) (hε : IsAdmissibleArrow (discardPlacement A) ε)
    {o : Nat} (ho : ((cutUnion A (2, []) (3, []) δ (counitAt3 A ε)) o).isSome) {a : Nat × Nat}
    {x : Term signature} (hx : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef a.1 a.2 = some x)
    (hpl : PlainTerm x)
    (hr : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).LinkReach
      (siteColours (cutSites A (2, []) (3, []))) o a.1) :
    ∃ k p y, (repComp hMGU A [] [] [A.dual, A] [] ε δ).rayRef k p = some y ∧ PlainTerm y := by
  obtain ⟨-, -, N, H, he⟩ := counit_cut_facts hMGU hδ hε
  obtain ⟨q, hq, -⟩ := (contracted_star_rays hMGU H ⟨o, ho⟩).2.2.2 a x hx hr
    (fun _ y _ hd => not_dual_plain_left hpl hd)
  have h₁ := (contracted_star_rays hMGU H ⟨o, ho⟩).1 q
  rw [hq, hx] at h₁
  have hps : PlainTerm (Term.subst (vertexSubst hMGU (forestClass H ⟨o, ho⟩)
      (freePortAt (forestClass H ⟨o, ho⟩) q).val.vertex) x) :=
    hpl.subst_closed _ (plainTerm_vertexSubst hMGU _ _)
  have hF : (frozenContraction hMGU (cutSites A (2, []) (3, []))
      (cutUnion A (2, []) (3, []) δ (counitAt3 A ε))).rayRef
        (forestClass H ⟨o, ho⟩).val.val.natCode q.val =
      some (Term.subst (vertexSubst hMGU (forestClass H ⟨o, ho⟩)
        (freePortAt (forestClass H ⟨o, ho⟩) q).val.vertex) x) := by
    rw [frozenContraction_rayRef, h₁]
    exact congrArg some (freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour hps))
  obtain ⟨e⟩ := he
  obtain ⟨κ, β, π, -, -, hb, -⟩ := presentationEquiv_refMap e
  obtain ⟨k, p, -, -, hkp⟩ := hb hF
  exact ⟨k, p, _, hkp, PlainTerm.rename _ hps⟩

/-- **Under (ii), neither `δ` nor `ε` has a plain ray**: one would be a free ray of a component of the
counit law's cut, so a ray of the composite, which is `~ps` the identity. -/
theorem commParComonoid_noPlain {A : Formula} {δ ε : RawConstellation signature}
    (h : CommParComonoid hMGU A δ ε) :
    (∀ k p x, δ.rayRef k p = some x → ¬ PlainTerm x) ∧
      (∀ k p x, ε.rayRef k p = some x → ¬ PlainTerm x) := by
  have hnp := counit_composite_noPlain (h.2.2.2.1)
  refine ⟨fun k p x hx hpl => ?_, fun m p x hx hpl => ?_⟩
  · have hR : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (4 * k) p = some x := by
      rw [show 4 * k = 2 * (2 * k) by omega]
      exact ProofStructure.rayRef_even (ProofStructure.rayRef_even hx)
    obtain ⟨k', p', y, hy, hpy⟩ := counit_plain_composite hMGU h.1 h.2.1
      (RawConstellation.isSome_of_rayRef hR) (a := (4 * k, p)) hR hpl .refl
    exact hnp _ _ _ hy hpy
  · have hx' : (counitAt3 A ε).rayRef m p = some x := by
      show ((discardRel A).relocate ε).rayRef m p = some x
      show (ε.mapRays (discardRel A).ray).rayRef m p = some x
      rw [RawConstellation.rayRef_mapRays, hx]
      exact congrArg some ((discardRel A).ray_plain hpl)
    have hR : (cutUnion A (2, []) (3, []) δ (counitAt3 A ε)).rayRef (2 * m + 1) p = some x :=
      rayRef_odd hx'
    obtain ⟨k', p', y, hy, hpy⟩ := counit_plain_composite hMGU h.1 h.2.1
      (RawConstellation.isSome_of_rayRef hR) (a := (2 * m + 1, p)) hR hpl .refl
    exact hnp _ _ _ hy hpy

/-- **Step 8, uniqueness up to `~ps`**: under (ii), `δ ~ps δ_A` and `ε ~ps ε_A`. -/
theorem commParComonoid_unique {A : Formula} {δ ε : RawConstellation signature}
    (h : CommParComonoid hMGU A δ ε) :
    PlainSiteEquivalent δ (copyArrow A) ∧ PlainSiteEquivalent ε (discardArrow A) := by
  have hi := counitCocomm_of_commParComonoid hMGU h
  obtain ⟨hδE, hεE⟩ := counitCocomm_unique hMGU hi
  have hA := copy_signs hMGU A δ ε hi
  obtain ⟨n₁, n₂⟩ := commParComonoid_noPlain hMGU h
  obtain ⟨c₁, c₂⟩ := commParComonoid_noPlain hMGU (d4_forward hMGU A hA)
  have e₁ : PlainSiteEquivalent (erasePlain δ) (erasePlain (copyArrow A)) := hδE
  have e₂ : PlainSiteEquivalent (erasePlain ε) (erasePlain (discardArrow A)) := hεE
  rw [erasePlain_eq_self n₁, erasePlain_eq_self c₁] at e₁
  rw [erasePlain_eq_self n₂, erasePlain_eq_self c₂] at e₂
  exact ⟨e₁, e₂⟩

end UniquePs

/-! ## Theorem D4 -/

section D4

/-- **Theorem D4** (agent D, §5; `D4Statement`): a formula carries one counit law and
cocommutativity up to `~E` (i), or a commutative `⅋`-comonoid in 𝐀 (ii), exactly when it is a `⅋`
of negative literals (iii); the structure is then unique, up to `~E` under (i) and up to `~ps`
under (ii). -/
theorem d4 : D4Statement := by
  intro hMGU A
  refine ⟨⟨fun ⟨δ, ε, h⟩ => copy_signs hMGU A δ ε h,
      fun hA => ⟨_, _, (d4_proved hMGU A).2.1 hA⟩⟩,
    ⟨fun ⟨δ, ε, h⟩ => copy_signs hMGU A δ ε (counitCocomm_of_commParComonoid hMGU h),
      fun hA => ⟨_, _, d4_forward hMGU A hA⟩⟩,
    fun δ ε h => counitCocomm_unique hMGU h,
    fun δ ε h => commParComonoid_unique hMGU h⟩

end D4

end TranscendentalSyntax.MLL.ProbeR00
