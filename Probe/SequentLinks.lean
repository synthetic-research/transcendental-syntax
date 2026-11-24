import Experiments.LocalisedStellar.Soundness
import Probe.SequentNoNegativeRay
import Probe.SequentRightSignPairs

/-!
# Probe (research only, #58 C3): the links of a sequent member with a test of the sequent

Stage 5 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`): the
link structure of `Φ ⊎ T` for a member `Φ` of `placed Θ`, `Θ` apart, and every test `T` of the
placement (`placedTests Θ T`), and so for every member of `⟦⊢ Γ⟧ᵒ` and every test of `⊢ Γ`.

- The signs at a site (`placed_no_negativeRay_of_placedSign`, `placedTests_no_negativeRay`,
  `placed_no_wrongSign_pair`). At a site where the member sign `placedSign Θ ℓ` is `+` (a leaf of a
  positive literal), the member carries no negative ray (stage 2); where it is `−` (a leaf of a
  negative literal), the test carries no negative ray (the tests' sign normal form,
  `SignNormalForm`'s second clause, formula by formula). So a test-sign ray of the member and a
  member-sign ray of the test never meet at one site. Each kind may exist alone: the member may
  carry inert test-sign rays (positive, at negative leaves), the test inert member-sign rays
  (positive, at positive leaves); neither is excluded.
- (a) Designated links (`placed_links`, `sequent_links`). Every link of `Φ ⊎ T` for the site
  colours joins `Φ`'s ray of the member sign `placedSign Θ ℓ` and `T`'s ray of the test sign
  `!placedSign Θ ℓ` at one site `ℓ`. Inside `Φ` there is no link (stage 1, `TestSide.free`), inside
  `T` none (`placedTests_facts`' test side), and across, the wrong-sign pairs never meet.
- (b) Site matching (`placed_siteMatched`, `sequent_siteMatched`). For every `N` bounding the keys
  of the placement's sites (`SitePartition.placed_keys_bounded` gives one),
  `SiteMatched Φ T (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N`: at most one member-sign ray of
  `Φ` at each site (stage 1), one test-sign ray of `T` (`placedTests_facts`), the links of (a), the
  duality of every designated pair (stage 4, (A4)), and the keys of their sites below `N`.

Nothing here is about partitions: whether `G(P(Φ), P(T))` is a forest, which `SiteMatched` would
bring down to `Φ ⊎ T`, is not touched.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar

/-! ## The signs at a site -/

section Signs

/-- **A member carries no negative ray where the member sign is `+`**: stage 2, at the leaf of a
positive literal that the site is. -/
theorem placed_no_negativeRay_of_placedSign {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {ℓ : StableSite}
    (hσ : placedSign Θ ℓ = true) {k p : Nat} {q : Term signature}
    (hq : Φ.rayRef k p = some (siteRay false ℓ q)) : False := by
  obtain ⟨⟨C, w⟩, hc, hℓ⟩ := (h.1.2.rayRef_siteRay hq).2
  have hs := placedSign_eq_leafSign hΘ hc hℓ
  rw [hσ] at hs
  have hneg : isNegativeLeaf C w ℓ = false := by
    cases e : isNegativeLeaf C w ℓ
    · rfl
    · simp [leafSign, e] at hs
  have hd : isNegativeLeaf C.dual w ℓ = true := by
    rw [isNegativeLeaf_dual C w ℓ hℓ, hneg]; rfl
  obtain ⟨i, hi⟩ := exists_negAtomAt_of_isNegativeLeaf C.dual w ℓ hd
  exact placed_no_negativeRay_at_atom hΘ h hc hi hq

/-- **A test of the placement carries no negative ray where the member sign is `−`**: the tests'
sign normal form (`SignNormalForm`, second clause), for the formula that owns the site. -/
theorem placedTests_no_negativeRay : ∀ (Θ : Placement), PlacedApart Θ →
    ∀ {T : RawConstellation signature}, placedTests Θ T → ∀ {ℓ : StableSite},
      placedSign Θ ℓ = false → ∀ {k p : Nat} {q : Term signature},
        T.rayRef k p = some (siteRay false ℓ q) → False
  | [], _, _, rfl, _, _, _, _, _, hq => by simp [rayRef_emptySide] at hq
  | (C, w) :: Θ, hΘ, _, ⟨T₁, T', hT₁, hT', rfl⟩, ℓ, hσ, k, p, q, hq => by
      rw [RawConstellation.rayRef_disjointUnion] at hq
      split at hq
      · have hℓ : formulaSites C w ℓ := (hT₁.1.2.rayRef_siteRay hq).2
        have hs := placedSign_eq_leafSign hΘ List.mem_cons_self hℓ
        rw [hσ] at hs
        have hneg : isNegativeLeaf C w ℓ = true := by
          cases e : isNegativeLeaf C w ℓ
          · simp [leafSign, e] at hs
          · rfl
        exact ((signNormalForm_and_dual C).1 w).2 ℓ hℓ hneg T₁ hT₁ _ _ _ hq
      · have hℓ : placedSites Θ ℓ := ((placedTests_located Θ hT').rayRef_siteRay hq).2
        rw [placedSign_cons_of_placedSites hΘ hℓ] at hσ
        exact placedTests_no_negativeRay Θ hΘ.tail hT' hσ hq

/-- **No wrong-sign pair at a site**: a ray of a test of the placement of the member sign and a
ray of a member of the test sign never coexist at one site. Either may exist alone. -/
theorem placed_no_wrongSign_pair {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ T : RawConstellation signature} (h : placed Θ Φ) (hT : placedTests Θ T) {ℓ : StableSite}
    {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t))
    (hs : Φ.rayRef k' p' = some (siteRay (!placedSign Θ ℓ) ℓ s)) : False := by
  cases e : placedSign Θ ℓ
  · rw [e] at ht
    exact placedTests_no_negativeRay Θ hΘ hT e ht
  · rw [e] at hs
    exact placed_no_negativeRay_of_placedSign hΘ h e hs

end Signs

/-! ## (a) The links of `Φ ⊎ T` are the designated pairs -/

section Links

/-- **(a), for an apart placement.** Every link of `Φ ⊎ T` joins `Φ`'s ray of the member sign and
`T`'s ray of the test sign at one site, `Φ`'s end at an even reference, `T`'s at an odd one. -/
theorem placed_links {Θ : Placement} (hΘ : PlacedApart Θ) {Φ T : RawConstellation signature}
    (h : placed Θ Φ) (hT : placedTests Θ T) {a b : Nat × Nat}
    (hl : (Φ.disjointUnion T).LinkedRefs selectStable a b) :
    ∃ ℓ k p k' p' t t', Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t) ∧
      T.rayRef k' p' = some (siteRay (!placedSign Θ ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p))) := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have pT : TestSide T (placedSites Θ) (placedSign Θ) := (placedTests_facts Θ hΘ hN hT).1
  have pΦ := placed_testSide hΘ h
  have lT : Located (placedSites Θ) T := placedTests_located Θ hT
  have hU : Located (placedSites Θ) (Φ.disjointUnion T) := fun n q x hx => by
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · exact h.1.2 _ _ _ hx
    · exact lT _ _ _ hx
  obtain ⟨x, y, hx, hy, hd⟩ := hl
  obtain ⟨c, ℓ, t₁, t₂, -, -, -, -, rfl, rfl, hu⟩ := dual_located (hU _ _ _ hx) (hU _ _ _ hy) hd
  have Φfree : ∀ {k p k' p' : Nat} {t s : Term signature},
      Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t) →
        Φ.rayRef k' p' = some (siteRay (!placedSign Θ ℓ) ℓ s) → ¬ Unifiable t s :=
    fun h1 h2 => pΦ.free (by rw [Bool.not_not]; exact h1) h2
  have hc : c = placedSign Θ ℓ ∨ c = !placedSign Θ ℓ := by
    cases c <;> cases placedSign Θ ℓ <;> simp
  rw [RawConstellation.rayRef_disjointUnion] at hx hy
  split at hx <;> split at hy <;> rcases hc with rfl | rfl
  · exact (Φfree hx hy hu).elim
  · rw [Bool.not_not] at hy
    exact (Φfree hy hx hu.symm).elim
  · exact ⟨ℓ, _, _, _, _, _, _, hx, hy, .inl ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · rw [Bool.not_not] at hy
    exact (placed_no_wrongSign_pair hΘ h hT hy hx).elim
  · exact (placed_no_wrongSign_pair hΘ h hT hx hy).elim
  · rw [Bool.not_not] at hy
    exact ⟨ℓ, _, _, _, _, _, _, hy, hx, .inr ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · exact (pT.free hy hx hu.symm).elim
  · rw [Bool.not_not] at hy
    exact (pT.free hx hy hu).elim

/-- **(a), for a sequent**, at its root placement. -/
theorem sequent_links {Γ : List Formula} {Φ T : RawConstellation signature} (h : sequent Γ Φ)
    (hT : placedTests (rootPlacement Γ 0) T) {a b : Nat × Nat}
    (hl : (Φ.disjointUnion T).LinkedRefs selectStable a b) :
    ∃ ℓ k p k' p' t t', Φ.rayRef k p = some (siteRay (placedSign (rootPlacement Γ 0) ℓ) ℓ t) ∧
      T.rayRef k' p' = some (siteRay (!placedSign (rootPlacement Γ 0) ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p))) :=
  placed_links (rootPlacement_apart Γ 0) h hT hl

end Links

/-! ## (b) `Φ ⊎ T` is site-matched -/

section Matched

/-- **(b), for an apart placement.** For every `N` bounding the keys of the placement's sites,
`Φ ⊎ T` is site-matched, for the member signs on `Φ` and the test signs on `T`. -/
theorem placed_siteMatched {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ T : RawConstellation signature} (h : placed Θ Φ) (hT : placedTests Θ T) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) :
    SiteMatched Φ T (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N where
  uniqueA := ⟨fun h₁ h₂ => placed_memberSign_unique hΘ h h₁ h₂⟩
  uniqueB := ⟨(placedTests_facts Θ hΘ hN hT).1.uniq⟩
  links := fun hl => placed_links hΘ h hT hl
  dual := fun {_ _ _ _ _ _ _} hs ht =>
    dual_siteRay_not_right (h.1.2.rayRef_siteRay hs).1
      ((placedTests_located Θ hT).rayRef_siteRay ht).1
      (placed_unifiable_rightSign_pair hΘ h hT ht hs).symm
  keyA := fun ⟨_, _, h'⟩ => hN _ (h.1.2.rayRef_siteRay h').2
  keyB := fun ⟨_, _, h'⟩ => hN _ ((placedTests_located Θ hT).rayRef_siteRay h').2

/-- **(b), for a sequent**, at its root placement. -/
theorem sequent_siteMatched {Γ : List Formula} {Φ T : RawConstellation signature}
    (h : sequent Γ Φ) (hT : placedTests (rootPlacement Γ 0) T) {N : Nat}
    (hN : ∀ ℓ, placedSites (rootPlacement Γ 0) ℓ → ℓ.key < N) :
    SiteMatched Φ T (placedSign (rootPlacement Γ 0)) (fun ℓ => !placedSign (rootPlacement Γ 0) ℓ)
      N :=
  placed_siteMatched (rootPlacement_apart Γ 0) h hT hN

end Matched

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
