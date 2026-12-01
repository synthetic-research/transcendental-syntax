import Experiments.CaseTyped.DeterminacyCriterion

/-!
# R_c⁺: composition of case-defined arrows (D-3)

(Module docstring: to be completed.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The relocations of a composite -/

/-- **The transposition of two indices** (support; ledger S0.exec): `m` and `n` exchanged, every
other index kept. -/
def swapIndex (m n i : Nat) : Nat := if i = m then n else if i = n then m else i

theorem swapIndex_injective {m n i j : Nat} (h : swapIndex m n i = swapIndex m n j) : i = j := by
  unfold swapIndex at h
  repeat' split at h
  all_goals omega

/-- **The first factor's relocation** (support; ledger S0.exec): the roots `1` and `2` exchanged,
R00's `rootOut` on the arrows' roots. -/
def compositeOut : SiteRelocation := SiteRelocation.reindex (swapIndex 1 2) swapIndex_injective

/-- **The second factor's relocation** (support; ledger S0.exec): the roots `0` and `3` exchanged,
R00's `rootIn` on the arrows' roots. -/
def compositeIn : SiteRelocation := SiteRelocation.reindex (swapIndex 0 3) swapIndex_injective

/-- **Relocations of a composite exist** (support; ledger S0.exec): `compositeOut` and
`compositeIn`. No choice. -/
theorem compositeRelocations_out_in : CompositeRelocations compositeOut compositeIn :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## The cut union of a composite, star by star -/

section Union

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {A B C : CaseSort S.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The cut union of a composite** (support; ledger S0.exec): `f`, relocated by `ρ₀`, the wire of
`B` from `(2, [])` to `(3, [])`, and `g`, relocated by `ρ₁`. -/
noncomputable def compositeUnion (b : Nat) (ρ₀ ρ₁ : SiteRelocation)
    (f g : RawConstellation signature) : RawConstellation signature :=
  cutUnion (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g)

theorem compositeUnion_rayRef_first (j p : Nat) :
    (compositeUnion b ρ₀ ρ₁ f g).rayRef (4 * j) p = (ρ₀.relocate f).rayRef j p := by
  unfold compositeUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 4 * j % 2 = 1 by omega),
    ite_eq_left (show 4 * j % 4 = 0 by omega), show 4 * j / 4 = j by omega]

theorem compositeUnion_rayRef_second (j p : Nat) :
    (compositeUnion b ρ₀ ρ₁ f g).rayRef (2 * j + 1) p = (ρ₁.relocate g).rayRef j p := by
  unfold compositeUnion
  rw [cutUnion_rayRef, ite_eq_left (show (2 * j + 1) % 2 = 1 by omega),
    show (2 * j + 1) / 2 = j by omega]

theorem compositeUnion_rayRef_wire_zero :
    (compositeUnion b ρ₀ ρ₁ f g).rayRef 2 0 =
      some (LocalisedStellar.siteRay true (rootSite 2) X) := by
  unfold compositeUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_zero b (2, []) (3, [])

theorem compositeUnion_rayRef_wire_one :
    (compositeUnion b ρ₀ ρ₁ f g).rayRef 2 1 =
      some (LocalisedStellar.siteRay false (rootSite 3) X) := by
  unfold compositeUnion
  rw [cutUnion_rayRef, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  exact wire_negAtom_rayRef_one b (2, []) (3, [])

theorem compositeUnion_isSome {k : Nat} (h : (compositeUnion b ρ₀ ρ₁ f g k).isSome = true) :
    (k % 4 = 0 ∧ (f (k / 4)).isSome = true) ∨ k = 2 ∨
      (k % 2 = 1 ∧ (g (k / 2)).isSome = true) := by
  unfold compositeUnion at h
  rw [cutUnion_apply] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁, relocate_isSome] at h
    exact .inr (.inr ⟨h₁, h⟩)
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂, relocate_isSome] at h
      exact .inl ⟨h₂, h⟩
    · rw [ite_eq_right h₂] at h
      have := wire_negAtom_isSome b (2, []) (3, []) h
      exact .inr (.inl (by omega))

theorem compositeUnion_isSome_first {j : Nat} (h : (f j).isSome = true) :
    (compositeUnion b ρ₀ ρ₁ f g (4 * j)).isSome = true := by
  unfold compositeUnion
  rw [cutUnion_apply, ite_eq_right (show ¬ 4 * j % 2 = 1 by omega),
    ite_eq_left (show 4 * j % 4 = 0 by omega), show 4 * j / 4 = j by omega, relocate_isSome]
  exact h

theorem compositeUnion_isSome_wire : (compositeUnion b ρ₀ ρ₁ f g 2).isSome = true := by
  unfold compositeUnion
  rw [cutUnion_apply, ite_eq_right (show ¬ 2 % 2 = 1 by decide),
    ite_eq_right (show ¬ 2 % 4 = 0 by decide)]
  rfl

theorem compositeUnion_isSome_second {j : Nat} (h : (g j).isSome = true) :
    (compositeUnion b ρ₀ ρ₁ f g (2 * j + 1)).isSome = true := by
  unfold compositeUnion
  rw [cutUnion_apply, ite_eq_left (show (2 * j + 1) % 2 = 1 by omega),
    show (2 * j + 1) / 2 = j by omega, relocate_isSome]
  exact h

/-- **The rays of a composite's cut union** (support; ledger S0.exec): at the multiples of four,
`f`'s input, its output moved to `(2, [])`, and its pads; at `2`, the wire `[+(2)(X), −(3)(X)]`; at
the odd indices, `g`'s input moved to `(3, [])`, its output, and its pads. -/
theorem compositeUnion_rayRef_cases (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) {k p : Nat} {x : Term signature}
    (h : (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some x) :
    (k % 4 = 0 ∧ ((∃ π, x = LocalisedStellar.siteRay true (rootSite 0) π ∧
          f.rayRef (k / 4) p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
          PlainTerm π) ∨
        (∃ t, x = LocalisedStellar.siteRay false (rootSite 2) t ∧
          f.rayRef (k / 4) p = some (LocalisedStellar.siteRay false (rootSite 1) t) ∧
          PlainTerm t) ∨
        (PlainTerm x ∧ f.rayRef (k / 4) p = some x))) ∨
      (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
      (k % 2 = 1 ∧ ((∃ u, x = LocalisedStellar.siteRay true (rootSite 3) u ∧
          g.rayRef (k / 2) p = some (LocalisedStellar.siteRay true (rootSite 0) u) ∧
          PlainTerm u) ∨
        (∃ s, x = LocalisedStellar.siteRay false (rootSite 1) s ∧
          g.rayRef (k / 2) p = some (LocalisedStellar.siteRay false (rootSite 1) s) ∧
          PlainTerm s) ∨
        (PlainTerm x ∧ g.rayRef (k / 2) p = some x))) := by
  obtain ⟨h00, h01, h10, h11⟩ := hρ
  unfold compositeUnion at h
  rw [cutUnion_rayRef] at h
  by_cases h₁ : k % 2 = 1
  · rw [ite_eq_left h₁] at h
    refine .inr (.inr ⟨h₁, ?_⟩)
    rcases relocate_arrow_rays hB hg ρ₁ h with ⟨u, rfl, hu, hpu⟩ | ⟨s, rfl, hs, hps⟩ | ⟨hp, hr⟩
    · exact .inl ⟨u, by rw [h10], hu, hpu⟩
    · exact .inr (.inl ⟨s, by rw [h11], hs, hps⟩)
    · exact .inr (.inr ⟨hp, hr⟩)
  · rw [ite_eq_right h₁] at h
    by_cases h₂ : k % 4 = 0
    · rw [ite_eq_left h₂] at h
      refine .inl ⟨h₂, ?_⟩
      rcases relocate_arrow_rays hA hf ρ₀ h with ⟨π, rfl, hπ, hpπ⟩ | ⟨t, rfl, ht, hpt⟩ | ⟨hp, hr⟩
      · exact .inl ⟨π, by rw [h00], hπ, hpπ⟩
      · exact .inr (.inl ⟨t, by rw [h01], ht, hpt⟩)
      · exact .inr (.inr ⟨hp, hr⟩)
    · rw [ite_eq_right h₂] at h
      obtain ⟨hj, hp⟩ := wire_negAtom_rayRef b (2, []) (3, []) h
      exact .inr (.inl ⟨by omega, hp⟩)

theorem oneCutSlot_second (j : Nat) : oneCutSlot (2 * j + 1) = 2 := by
  unfold oneCutSlot
  rw [ite_eq_right (show ¬ (2 * j + 1) % 4 = 0 by omega),
    ite_eq_right (show ¬ (2 * j + 1) % 2 = 0 by omega)]

theorem compositeUnion_slot_of_isSome {k : Nat}
    (h : (compositeUnion b ρ₀ ρ₁ f g k).isSome = true) :
    (oneCutSlot k = 0 ∧ k % 4 = 0 ∧ (f (k / 4)).isSome = true) ∨ (oneCutSlot k = 1 ∧ k = 2) ∨
      (oneCutSlot k = 2 ∧ k % 2 = 1 ∧ (g (k / 2)).isSome = true) := by
  rcases compositeUnion_isSome h with ⟨h₁, h₂⟩ | rfl | ⟨h₁, h₂⟩
  · exact .inl ⟨by simp [oneCutSlot, h₁], h₁, h₂⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · refine .inr (.inr ⟨?_, h₁, h₂⟩)
    rw [← show 2 * (k / 2) + 1 = k by omega]
    exact oneCutSlot_second _

end Union

/-! ## The cut union of a composite is a site chain -/

section Chain

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {A B C : CaseSort S.Base} {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The boundary sites of a composite** (support; ledger S0.exec): the cut's two roots, `f`'s
moved output `(2, [])` and `g`'s moved input `(3, [])`. -/
def compositeSite (j : Nat) : StableSite := if j = 0 then rootSite 2 else rootSite 3

theorem compositeSite_cases (j : Nat) : compositeSite j = rootSite 2 ∨ compositeSite j = rootSite 3 := by
  unfold compositeSite
  split
  · exact .inl rfl
  · exact .inr rfl

/-- **The cut union of a composite is a site chain** (support; ledger S0.exec; VH report §1.2 (a),
ll. 95–98: "A g-star has one linkable ray and a K-star two, so every diagram is a tree with at most
one f-star"): `f — K — g`, linked at `(2, [])` and `(3, [])`, for R_c-shaped `f` and `g` with a
star each. -/
def compositeChain (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : RcShaped κ (arrowPlacement b c) g) (hgne : ∃ j, (g j).isSome = true) :
    SiteChain (compositeUnion b ρ₀ ρ₁ f g) where
  n := 3
  slot := oneCutSlot
  site := compositeSite
  sgn _ := false
  slot_lt k _ := by
    unfold oneCutSlot
    split
    · omega
    · split <;> omega
  nonempty i hi := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · obtain ⟨k, hk⟩ := hfne
      exact ⟨4 * k, compositeUnion_isSome_first hk, oneCutSlot_arrow k⟩
    · exact ⟨2, compositeUnion_isSome_wire, rfl⟩
    · obtain ⟨j, hj⟩ := hgne
      exact ⟨2 * j + 1, compositeUnion_isSome_second hj, oneCutSlot_second j⟩
  site_inj i j hi hj h := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  shape k p x h := by
    rcases compositeUnion_rayRef_cases hρ hA hf hB hg h with
      ⟨-, ⟨π, rfl, -, hπ⟩ | ⟨t, rfl, -, ht⟩ | ⟨hp, -⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ |
        ⟨-, ⟨u, rfl, -, hu⟩ | ⟨s, rfl, -, hs⟩ | ⟨hp, -⟩⟩
    · exact .inr ⟨_, _, _, rfl, hπ⟩
    · exact .inr ⟨_, _, _, rfl, ht⟩
    · exact .inl hp
    · exact .inr ⟨_, _, _, rfl, .var 0⟩
    · exact .inr ⟨_, _, _, rfl, .var 0⟩
    · exact .inr ⟨_, _, _, rfl, hu⟩
    · exact .inr ⟨_, _, _, rfl, hs⟩
    · exact .inl hp
  boundary k p bb i t hi h := by
    have hsite := compositeSite_cases i
    have hi0 : compositeSite i = rootSite 2 → i = 0 := fun hs => by
      refine Decidable.byContradiction fun hi0 => ?_
      have : compositeSite i = rootSite 3 := by simp [compositeSite, hi0]
      rw [this] at hs
      exact absurd hs (by decide)
    have hi1 : compositeSite i = rootSite 3 → i = 1 := fun hs => by
      refine Decidable.byContradiction fun hi1 => ?_
      have : compositeSite i = rootSite 2 := by simp [compositeSite, show i = 0 by omega]
      rw [this] at hs
      exact absurd hs (by decide)
    rcases compositeUnion_rayRef_cases hρ hA hf hB hg h with
      ⟨h₄, ⟨π, he, -⟩ | ⟨t', he, -⟩ | ⟨hp, -⟩⟩ | ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ |
        ⟨h₂, ⟨u, he, -⟩ | ⟨s, he, -⟩ | ⟨hp, -⟩⟩
    · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
      rcases hsite with hs' | hs' <;> rw [hs'] at hs <;> exact absurd hs (by decide)
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      obtain rfl := hi0 hs
      exact .inl ⟨by simp [oneCutSlot, h₄], rfl⟩
    · exact absurd hp LocalisedStellar.siteRay_not_plain
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      obtain rfl := hi0 hs
      exact .inr ⟨rfl, rfl⟩
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      obtain rfl := hi1 hs
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, hs, -⟩ := LocalisedStellar.siteRay_inj he
      obtain rfl := hi1 hs
      refine .inr ⟨?_, rfl⟩
      rw [← show 2 * (k / 2) + 1 = k by omega]
      exact oneCutSlot_second _
    · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
      rcases hsite with hs' | hs' <;> rw [hs'] at hs <;> exact absurd hs (by decide)
    · exact absurd hp LocalisedStellar.siteRay_not_plain
  opposite k p bb ℓ t k' p' t' h h' := by
    by_cases h₂ : ℓ = rootSite 2
    · exact ⟨0, by decide, h₂⟩
    by_cases h₃ : ℓ = rootSite 3
    · exact ⟨1, by decide, h₃⟩
    -- at any other site every ray has the sign `decide (ℓ = rootSite 0)`
    have quiet : ∀ {k p : Nat} {bb : Bool} {t : Term signature},
        (compositeUnion b ρ₀ ρ₁ f g).rayRef k p = some (LocalisedStellar.siteRay bb ℓ t) →
          bb = decide (ℓ = rootSite 0) := by
      intro k p bb t h
      rcases compositeUnion_rayRef_cases hρ hA hf hB hg h with
        ⟨-, ⟨π, he, -⟩ | ⟨t', he, -⟩ | ⟨hp, -⟩⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ |
          ⟨-, ⟨u, he, -⟩ | ⟨s, he, -⟩ | ⟨hp, -⟩⟩
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        simp
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₂
      · exact absurd hp LocalisedStellar.siteRay_not_plain
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₂
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₃
      · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        exact absurd rfl h₃
      · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
        simp [show rootSite 1 ≠ rootSite 0 by decide]
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    have e₁ := quiet h
    have e₂ := quiet h'
    rw [← e₁] at e₂
    cases bb <;> simp at e₂
  unique k p p' bb i t t' hi h h' := by
    have hsite := compositeSite_cases i
    -- the rays at a boundary site: `f`'s output, the wire's two, `g`'s input
    have pos : ∀ {q : Nat} {t₀ : Term signature},
        (compositeUnion b ρ₀ ρ₁ f g).rayRef k q =
          some (LocalisedStellar.siteRay bb (compositeSite i) t₀) →
          (k % 4 = 0 ∧ f.rayRef (k / 4) q = some (LocalisedStellar.siteRay false (rootSite 1) t₀)) ∨
            (k = 2 ∧ q = if bb then 0 else 1) ∨
            (k % 2 = 1 ∧ g.rayRef (k / 2) q = some (LocalisedStellar.siteRay true (rootSite 0) t₀)) := by
      intro q t₀ hq
      rcases compositeUnion_rayRef_cases hρ hA hf hB hg hq with
        ⟨h₄, ⟨π, he, -⟩ | ⟨t', he, ht', -⟩ | ⟨hp, -⟩⟩ | ⟨rfl, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ |
          ⟨h₂, ⟨u, he, hu', -⟩ | ⟨s, he, -⟩ | ⟨hp, -⟩⟩
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        rcases hsite with hs' | hs' <;> rw [hs'] at hs <;> exact absurd hs (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        exact .inl ⟨h₄, ht'⟩
      · exact absurd hp LocalisedStellar.siteRay_not_plain
      · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
        exact .inr (.inl ⟨rfl, rfl⟩)
      · obtain ⟨rfl, -, -⟩ := LocalisedStellar.siteRay_inj he
        exact .inr (.inl ⟨rfl, rfl⟩)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        exact .inr (.inr ⟨h₂, hu'⟩)
      · obtain ⟨-, hs, -⟩ := LocalisedStellar.siteRay_inj he
        rcases hsite with hs' | hs' <;> rw [hs'] at hs <;> exact absurd hs (by decide)
      · exact absurd hp LocalisedStellar.siteRay_not_plain
    rcases pos h with ⟨h₄, e⟩ | ⟨h₂, e⟩ | ⟨h₁, e⟩ <;>
      rcases pos h' with ⟨h₄', e'⟩ | ⟨h₂', e'⟩ | ⟨h₁', e'⟩
    · exact arrow_ray_unique hA hf e e'
    · omega
    · omega
    · omega
    · rw [e, e']
    · omega
    · omega
    · omega
    · exact arrow_ray_unique hB hg e e'
  right k hk hs := by
    rcases compositeUnion_slot_of_isSome hk with ⟨h0, h₄, hfk⟩ | ⟨h1, rfl⟩ | ⟨h2, -⟩
    · obtain ⟨p, t, hp⟩ := arrow_output_exists hA hf hfk
      refine ⟨p, t, ?_⟩
      rw [h0, ← show 4 * (k / 4) = k by omega, compositeUnion_rayRef_first]
      have e := relocate_rayRef_siteRay ρ₀ hp
      rw [hρ.2.1] at e
      exact e
    · exact ⟨1, X, compositeUnion_rayRef_wire_one⟩
    · simp [h2] at hs
  left k hk hs := by
    rcases compositeUnion_slot_of_isSome hk with ⟨h0, -, -⟩ | ⟨h1, rfl⟩ | ⟨h2, h₁, hgk⟩
    · simp [h0] at hs
    · exact ⟨0, X, compositeUnion_rayRef_wire_zero⟩
    · obtain ⟨p, u, hp⟩ := arrow_input_exists hB hg hgk
      refine ⟨p, u, ?_⟩
      rw [h2, ← show 2 * (k / 2) + 1 = k by omega, compositeUnion_rayRef_second]
      have e := relocate_rayRef_siteRay ρ₁ hp
      rw [hρ.2.2.1] at e
      exact e
  unify k j p q t u hjk hj hp hq := by
    rcases compositeUnion_rayRef_cases hρ hA hf hB hg hq with
      ⟨h₄, -⟩ | ⟨rfl, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h₁, -⟩
    · have hj0 : oneCutSlot j = 0 := by simp [oneCutSlot, h₄]
      exact absurd (hjk.symm.trans hj0) (Nat.succ_ne_zero _)
    · rw [(LocalisedStellar.siteRay_inj he).2.2]
      exact (LocalisedStellar.unifiable_X t).symm
    · rw [(LocalisedStellar.siteRay_inj he).2.2]
      exact (LocalisedStellar.unifiable_X t).symm
    · -- the left port of a star of `g` faces the wire's `−(3)(X)`
      have hk2 : oneCutSlot k = 1 := by
        have := oneCutSlot_second (j / 2)
        rw [show 2 * (j / 2) + 1 = j by omega] at this
        omega
      have hk : k = 2 := by
        rcases compositeUnion_slot_of_isSome (RawConstellation.isSome_of_rayRef hp) with
          ⟨h0, -⟩ | ⟨-, rfl⟩ | ⟨h2, -⟩
        · omega
        · rfl
        · omega
      subst hk
      rcases compositeUnion_rayRef_cases hρ hA hf hB hg hp with
        ⟨h₄, -⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨h₁', -⟩
      · exact absurd h₄ (by decide)
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact LocalisedStellar.unifiable_X u
      · rw [(LocalisedStellar.siteRay_inj he).2.2]
        exact LocalisedStellar.unifiable_X u
      · exact absurd h₁' (by decide)

end Chain

end TranscendentalSyntax.MLL.CaseTyped
