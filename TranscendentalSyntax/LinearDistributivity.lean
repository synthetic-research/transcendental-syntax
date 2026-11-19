import TranscendentalSyntax.LinearAssociativity

/-!
# Linear distributivity of the indexed connectives in the linear universe

The step of #58's C3 programme after #304, needed for η-expansion (`EtaExpansion`) and for the ⊗
case of a reconstructed ES2022 Thm 6.7. This module is a reconstruction (#58's evidence label 6),
on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable
sites (`stableLocations`, `selectStable`), in #292's linear base (`linearBase`: finite support, at
most one partner for each ray, finitely many correct saturated classes; the counting-classes
reading). It is not the sources' semantics, and not an instance of a printed result.

**The result: linear distributivity holds** (`tensorAt_parAt_subset_linear`). For pairwise apart
sets of sites `L₁`, `L₂`, `L₃`, any pre-behaviour `A`, a behaviour `B` at `L₂` and a pre-behaviour
`C` of `𝒰_{L₃}`, `(A ⅋ B) ⊗ C ⊆ A ⅋ (B ⊗ C)`, with #299's indexed tensor and par, each orthogonal
at its operand's sites. An inclusion of sets of constellations, proved; nothing is added to the
hypotheses beyond apart sites and `B` being a behaviour. ES2022 Lemma 6.4 (rendered from page 54)
states the four-operand form `(⟦⊢ Γ⟧ ⅋ ⟦A⟧) ⊗ (⟦⊢ Δ⟧ ⅋ ⟦B⟧) ⊆ ⟦⊢ Γ⟧ ⅋ ⟦⊢ Δ⟧ ⅋ ⟦A ⊗ B⟧`; that
form follows from this one twice, with #299's commutativity and #301's associativity
(`IndexedBehaviour.tensor_par_par_subset_linear`, in `EtaExpansion`). The printed proof goes through
linear implications, "each function will take their argument separately"; neither `⊸` nor that
argument is formalised, and the proof here is a different one.

**Why the unlocated argument does not apply.** With one universe, a test `a ⊎ t` of `A ⅋ (B ⊗ C)`
(`a ∈ A^⊥`, `t ∈ (B ⊙ C)^⊥`) meets `p ⊎ c` (`p ∈ A ⅋ B`, `c ∈ C`) because `t ⊎ c ∈ B^⊥` and so
`a ⊎ (t ⊎ c)` is a test of `A ⅋ B`. Here `B^⊥` is taken at `L₂`, and `t ⊎ c` has rays at `L₃`: it
passes every member of `B` but is not a test of `B`. Nor is #301's `SitesEliminable` enough by
itself, by hand: it turns `t ⊎ c` into a constellation at `L₁ ∪ L₂` that `p ⊎ a` meets alike, but
says nothing of where in `L₁ ∪ L₂` its rays are, and one with rays at `L₁` need not be a test of
`B`.

**The proof.**
- **Located elimination** (`eliminatesWithin_of_universeAt`, `EliminatesWithin`). #301's
  elimination, run again with two changes: no inclusion `M ⊆ L` is asked, and the result `σ` is
  located at `L` as well as `M`. Every member `τ` of `𝒰_L` has a member `σ` of `𝒰_M`, located at
  `L` too, that every member of `𝒰_M` meets as it meets `τ`. The construction is #301's (merging a
  link at a site outside `M`, then erasing the rays left there), and neither step adds a ray at a
  new site. The step repeats #301's private `eliminate_step`, so #301's statements are unchanged.
- **Crossing a behaviour's sites** (`linear_cross`). If `X` at `P ∪ Q` passes every test of `B`
  (at `Q`), `w` at `Q ∪ R` passes every member of `B`, and `P`, `R` are apart, then `X ⊎ w` is
  linear. Located elimination of `w` to `M = P ∪ Q` gives `σ` at `P ∪ Q` and at `Q ∪ R`, so at `Q`
  (a ray of a site colour is at one site, `at_unique`); `σ` passes every member of `B`, so it is a
  test of `B`, and `X ⊎ σ` is linear; `X` meets `σ` as it meets `w`.
- **Distributivity.** `B ⊗ C` and the outer tensor are closures of pre-tensors, so it suffices that
  `(p ⊎ c) ⊎ (a ⊎ t)` be linear. That is `linear_cross` for `X = p ⊎ a` (at `L₁ ∪ L₂`; it passes
  each test `y` of `B`, as `a ⊎ y` lies in `A^⊥ ⊗ B^⊥`) and `w = t ⊎ c` (at `L₂ ∪ L₃`; it passes
  each member `b` of `B`, as `b ⊎ c` lies in `B ⊙ C`), with `L₁`, `L₃` apart.
The gluing of #304 (`linearBase_glued`, `ConnectorAdequate.mix`) is not used.

**What is not claimed.** Nothing for the normalising constellations, counting classes or on sets of
entries, where #301's elimination is not available; no linear implication, no units, no
`*`-autonomous structure. The result is for the stable sites, the linear base, and #299's
connectives, whose relation to ES2022's Defs 5.16 and 5.18 is #299's and #298's.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Eliminating foreign sites, keeping the sites of the test -/

section LocatedElimination

variable {M L : StableSite → Prop}

/-- **The conclusion of the located elimination**, for a test `τ`: a member `σ'` of `𝒰_M` that
is also located at `L`, and that every member of `𝒰_M` meets as it meets `τ`. -/
def EliminatesWithin (M L : StableSite → Prop) (τ : RawConstellation signature) : Prop :=
  ∃ σ', stableLocations.UniverseAt selectStable linearBase M σ' ∧
    stableLocations.LocatedAt L selectStable σ' ∧
    ∀ Φ, stableLocations.UniverseAt selectStable linearBase M Φ →
      (linearBase (Φ.disjointUnion τ) ↔ linearBase (Φ.disjointUnion σ'))

/-- **One step** of `eliminatesTo`'s induction (#301), for any `M` and `L`, with no inclusion: the
merged or erased test stays located at `L`. -/
private theorem eliminateWithin_step (τ : RawConstellation signature) (N : Nat)
    (hN : τ.SupportBelow N) (hτ : stableLocations.UniverseAt selectStable linearBase L τ)
    (ih : ∀ τ', τ'.SupportBelow N → τ'.occCount N < τ.occCount N →
      stableLocations.UniverseAt selectStable linearBase L τ' → EliminatesWithin M L τ') :
    EliminatesWithin M L τ := by
  have hl : stableLocations.LocatedAt L selectStable τ := hτ.2
  have hone := (RawConstellation.atMostOnePartner_iff_refs (R := τ) (S := selectStable)).mp
    hτ.1.2.1
  have hlocΦ : ∀ Φ, stableLocations.UniverseAt selectStable linearBase M Φ →
      stableLocations.LocatedAt (sitesUnion M L) selectStable (Φ.disjointUnion τ) := fun Φ hΦ =>
    Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono (h := hΦ.2) fun _ => Or.inl)
      (Locations.LocatedAt.mono (h := hl) fun _ => Or.inr)
  by_cases hF : ∃ (a b : Nat × Nat) (v w : Term signature) (ℓ : StableSite),
      τ.rayRef a.1 a.2 = some v ∧ τ.rayRef b.1 b.2 = some w ∧ Dual selectStable v w ∧
      ¬ M ℓ ∧ stableLocations.At ℓ v
  · obtain ⟨⟨i₁, p⟩, ⟨i₂, q⟩, v, w, ℓ, hv, hw, hd, hℓ, hat⟩ := hF
    have onlyL : ∀ (c : Nat × Nat) (w' : Term signature), τ.rayRef c.1 c.2 = some w' →
        Dual selectStable v w' → c = (i₂, q) :=
      fun c w' hc hd' => (hone (i₁, p) (i₂, q) c v w w' hv hw hc hd hd').symm
    have onlyR : ∀ (c : Nat × Nat) (v' : Term signature), τ.rayRef c.1 c.2 = some v' →
        Dual selectStable w v' → c = (i₁, p) :=
      fun c v' hc hd' => (hone (i₂, q) (i₁, p) c w v v' hw hv hc hd.symm hd').symm
    have hne : i₁ ≠ i₂ := by
      intro e
      subst e
      obtain ⟨d, hd₁, hd₂⟩ := DependencyDart.exists_of_linked (S := selectStable) hv hw hd
      exact Locations.LinearAt.dependencyAcyclic hτ d d (.single d)
        (show d.headRef.1 = d.tailRef.1 by rw [hd₁, hd₂])
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hv)
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hw)
    have hwℓ : stableLocations.At ℓ w := at_of_dual hl hat hw hd
    have H : MergeSetup selectStable (.var 0) τ i₁ i₂ p q s₁ s₂ v w :=
      ⟨hs₁, hs₂, hne, hv, hw, hd, not_selected_var 0, onlyL, onlyR⟩
    have hτ' : stableLocations.UniverseAt selectStable linearBase L
        (τ.replaceTwo i₁ i₂ (RawStar.mergeErasing (.var 0) s₁ p s₂ q)) :=
      ⟨(H.linearConstellations_iff hl).mp hτ.1, H.locatedAt hl⟩
    obtain ⟨σ', hσ', hσL, hiff⟩ := ih _ (H.supportBelow hN)
      (RawConstellation.occCount_replaceTwo_lt hN (by rw [hs₁]; rfl) (by rw [hs₂]; rfl)) hτ'
    refine ⟨σ', hσ', hσL, fun Φ hΦ => ?_⟩
    rw [← hiff Φ hΦ, ← RawConstellation.disjointUnion_replaceTwo]
    have only : ∀ {x y : Term signature} {c₀ : Nat × Nat}, stableLocations.At ℓ x →
        (∀ (c : Nat × Nat) (y' : Term signature), τ.rayRef c.1 c.2 = some y' →
          Dual selectStable x y' → c = c₀) →
        ∀ (c : Nat × Nat) (y' : Term signature), (Φ.disjointUnion τ).rayRef c.1 c.2 = some y' →
          Dual selectStable x y' → c = (2 * c₀.1 + 1, c₀.2) := by
      intro x y c₀ hx honly c y' hc hd'
      obtain ⟨k, t⟩ := c
      obtain ⟨c₁, c₂⟩ := c₀
      rw [RawConstellation.rayRef_disjointUnion] at hc
      by_cases hk : k % 2 = 0
      · simp only [hk, ↓reduceIte] at hc
        exact absurd hd' (not_dual_of_foreign (b := (k / 2, t)) hΦ.2 hℓ hx hc)
      · simp only [hk, ↓reduceIte] at hc
        have e := honly (k / 2, t) y' hc hd'
        simp only [Prod.mk.injEq] at e ⊢
        omega
    have HU : MergeSetup selectStable (.var 0) (Φ.disjointUnion τ) (2 * i₁ + 1) (2 * i₂ + 1) p q
        s₁ s₂ v w :=
      ⟨by rw [RawConstellation.disjointUnion_odd]; exact hs₁,
        by rw [RawConstellation.disjointUnion_odd]; exact hs₂, by omega,
        by rw [rayRef_union_odd]; exact hv, by rw [rayRef_union_odd]; exact hw, hd,
        not_selected_var 0, only (y := w) hat onlyL, only (y := v) hwℓ onlyR⟩
    exact HU.linearConstellations_iff (hlocΦ Φ hΦ)
  · -- no link at a site outside `M`: erase the rays there
    have hfτ : ∀ (a : Nat × Nat) (v : Term signature), τ.rayRef a.1 a.2 = some v →
        eraseForeign M v = v ∨ (¬ HasSelectedColour selectStable (eraseForeign M v) ∧
          ∀ (b : Nat × Nat) (w : Term signature), τ.rayRef b.1 b.2 = some w →
            ¬ Dual selectStable v w) := by
      intro a v hv
      rcases eraseForeign_cases (M := M) v with h | ⟨h₁, -, ℓ, hℓ, hat⟩
      · exact .inl h.1
      · refine .inr ⟨by rw [h₁]; exact not_selected_var 0, fun b w hw hd => ?_⟩
        exact hF ⟨a, b, v, w, ℓ, hv, hw, hd, hℓ, hat⟩
    have hray : ∀ a : Nat × Nat, (τ.mapRays (eraseForeign M)).rayRef a.1 a.2 =
        (τ.rayRef a.1 a.2).map (eraseForeign M) := fun a =>
      RawConstellation.rayRef_mapRays _ _ _ _
    have hocc : ∀ i, (τ i).isSome = ((τ.mapRays (eraseForeign M)) i).isSome := fun i => by
      simp [RawConstellation.mapRays]
    -- a selected ray of the erased test is a kept ray of `τ`, at a site of `M` and of `L`
    have hkept : ∀ {i : Nat} (r : IndexedRay (τ.mapRays (eraseForeign M)) i),
        HasSelectedColour selectStable r.value → ∃ ℓ, M ℓ ∧ L ℓ ∧ stableLocations.At ℓ r.value := by
      intro i r hr
      have h := r.rayRef_eq
      rw [RawConstellation.rayRef_mapRays] at h
      cases hv : τ.rayRef i r.index.val with
      | none => rw [hv] at h; cases h
      | some v =>
        rw [hv] at h
        have ev : eraseForeign M v = r.value := Option.some.inj h
        rcases eraseForeign_cases (M := M) v with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
        · rw [← ev, h₁] at hr ⊢
          obtain ⟨r₀, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hv
          obtain ⟨ℓ, hL, hat⟩ := hl r₀ hr
          exact ⟨ℓ, Classical.byContradiction fun hM => h₂ ⟨hr, ℓ, hM, hat⟩, hL, hat⟩
        · rw [← ev, h₁] at hr
          exact absurd hr (not_selected_var 0)
    have hlocM : stableLocations.LocatedAt M selectStable (τ.mapRays (eraseForeign M)) :=
      fun r hr => let ⟨ℓ, hM, _, hat⟩ := hkept r hr; ⟨ℓ, hM, hat⟩
    have hlocL : stableLocations.LocatedAt L selectStable (τ.mapRays (eraseForeign M)) :=
      fun r hr => let ⟨ℓ, _, hL, hat⟩ := hkept r hr; ⟨ℓ, hL, hat⟩
    have hσ : linearBase (τ.mapRays (eraseForeign M)) :=
      (linearConstellations_iff_of_linked hl hlocM hocc (linkedRefs_iff_of_erase hray hfτ)).mp hτ.1
    refine ⟨τ.mapRays (eraseForeign M), ⟨hσ, hlocM⟩, hlocL, fun Φ hΦ => ?_⟩
    refine linearConstellations_iff_of_linked (hlocΦ Φ hΦ)
      (Locations.LocatedAt.disjointUnion hΦ.2 hlocM) (fun k => ?_)
      (linkedRefs_iff_of_erase (f := eraseForeign M) (fun a => ?_) (fun a v hv => ?_))
    · by_cases hk : k % 2 = 0
      · simp [RawConstellation.disjointUnion, hk]
      · simp [RawConstellation.disjointUnion, hk, RawConstellation.mapRays]
    · obtain ⟨k, t⟩ := a
      rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
      by_cases hk : k % 2 = 0
      · simp only [hk, ↓reduceIte]
        cases hw : Φ.rayRef (k / 2) t with
        | none => rfl
        | some w =>
          simp only [Option.map_some]
          rw [eraseForeign_of_located (b := (k / 2, t)) hΦ.2 hw]
      · simp only [hk, ↓reduceIte]
        exact RawConstellation.rayRef_mapRays _ _ _ _
    · obtain ⟨k, t⟩ := a
      rw [RawConstellation.rayRef_disjointUnion] at hv
      by_cases hk : k % 2 = 0
      · simp only [hk, ↓reduceIte] at hv
        exact .inl (eraseForeign_of_located (b := (k / 2, t)) hΦ.2 hv)
      · simp only [hk, ↓reduceIte] at hv
        rcases eraseForeign_cases (M := M) v with h | ⟨h₁, -, ℓ, hℓ, hat⟩
        · exact .inl h.1
        · refine .inr ⟨by rw [h₁]; exact not_selected_var 0, fun b w hw hd => ?_⟩
          obtain ⟨k', t'⟩ := b
          rw [RawConstellation.rayRef_disjointUnion] at hw
          by_cases hk' : k' % 2 = 0
          · simp only [hk', ↓reduceIte] at hw
            exact not_dual_of_foreign (b := (k' / 2, t')) hΦ.2 hℓ hat hw hd
          · simp only [hk', ↓reduceIte] at hw
            exact hF ⟨(k / 2, t), (k' / 2, t'), v, w, ℓ, hv, hw, hd, hℓ, hat⟩

/-- **Every test at `L` eliminates to one at `M`, located at `L` too**, by induction on its
occurrences, for any `M` and `L`. -/
theorem eliminatesWithin :
    ∀ (n : Nat) (τ : RawConstellation signature) (N : Nat), τ.SupportBelow N → τ.occCount N ≤ n →
      stableLocations.UniverseAt selectStable linearBase L τ → EliminatesWithin M L τ := by
  intro n
  induction n with
  | zero =>
      intro τ N hN hc hτ
      exact eliminateWithin_step τ N hN hτ fun _ _ hlt _ => absurd hlt (by omega)
  | succ n ih =>
      intro τ N hN hc hτ
      exact eliminateWithin_step τ N hN hτ fun τ' hN' hlt hτ' => ih τ' N hN' (by omega) hτ'

/-- **Located elimination**: a member `τ` of `𝒰_L` has a member `σ` of `𝒰_M`, located at `L`
too, that every member of `𝒰_M` meets as it meets `τ`. No inclusion of `M` in `L` is asked. -/
theorem eliminatesWithin_of_universeAt {τ : RawConstellation signature}
    (hτ : stableLocations.UniverseAt selectStable linearBase L τ) : EliminatesWithin M L τ := by
  obtain ⟨N, hN⟩ := hτ.1.1
  exact eliminatesWithin _ τ N hN (Nat.le_refl _) hτ

end LocatedElimination

/-! ## Crossing a behaviour's sites -/

section Crossing

/-- `(a ⊎ b) ⊎ (c ⊎ d)` presents `(a ⊎ c) ⊎ (b ⊎ d)`. -/
noncomputable def unionInterchange (a b c d : RawConstellation signature) :
    ((a.disjointUnion b).disjointUnion (c.disjointUnion d)).PresentationEquiv
      ((a.disjointUnion c).disjointUnion (b.disjointUnion d)) :=
  (RawConstellation.disjointUnion_assoc a b (c.disjointUnion d)).trans
    (((RawConstellation.PresentationEquiv.refl a).disjointUnion
      ((RawConstellation.disjointUnion_assoc b c d).symm.trans
        (((RawConstellation.disjointUnion_comm b c).disjointUnion
          (RawConstellation.PresentationEquiv.refl d)).trans
          (RawConstellation.disjointUnion_assoc c b d)))).trans
      (RawConstellation.disjointUnion_assoc a c (b.disjointUnion d)).symm)

variable {P Q R : StableSite → Prop} {B : PreBehaviour signature}
  {X w : RawConstellation signature}

/-- **Two constellations meeting at the sites of a behaviour**: `X`, at `P ∪ Q`, passes every
test of `B` (at `Q`); `w`, at `Q ∪ R`, passes every member of `B`; and `P`, `R` are apart. Then
`X ⊎ w` is linear. The located elimination turns `w` into a test `σ` of `B` at `Q` that `X`
meets as it meets `w`. -/
theorem linear_cross (hPR : Apart P R)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase Q Φ)
    (hX : stableLocations.UniverseAt selectStable linearBase (sitesUnion P Q) X)
    (hXB : ∀ y, negAt linearBase Q B y → linearBase (X.disjointUnion y))
    (hw : stableLocations.UniverseAt selectStable linearBase (sitesUnion Q R) w)
    (hwB : ∀ b, B b → linearBase (b.disjointUnion w)) :
    linearBase (X.disjointUnion w) := by
  obtain ⟨σ, hσ, hσL, hiff⟩ := eliminatesWithin_of_universeAt (M := sitesUnion P Q) hw
  have hσQ : stableLocations.LocatedAt Q selectStable σ := fun r hr => by
    obtain ⟨ℓ, h₁, a₁⟩ := hσ.2 r hr
    obtain ⟨ℓ', h₂, a₂⟩ := hσL r hr
    obtain rfl := at_unique hr a₁ a₂
    rcases h₁ with hP | hQ
    · rcases h₂ with hQ | hR
      · exact ⟨ℓ, hQ, a₁⟩
      · exact absurd hR (hPR ℓ hP)
    · exact ⟨ℓ, hQ, a₁⟩
  have hσB : negAt linearBase Q B σ :=
    ⟨⟨hσ.1, hσQ⟩, fun b hb => ⟨(hiff b (Locations.UniverseAt.mono (fun _ => Or.inr) (hB b hb))).mp
      (hwB b hb), Locations.LocatedAt.disjointUnion (hB b hb).2 hσQ⟩⟩
  exact (hiff X hX).mpr (hXB σ hσB)

end Crossing

/-! ## Linear distributivity -/

section Distributivity

variable {L₁ L₂ L₃ : StableSite → Prop} {A B C : PreBehaviour signature}

/-- **Linear distributivity: `(A ⅋ B) ⊗ C ⊆ A ⅋ (B ⊗ C)`**, for `A` any pre-behaviour, `B` a
behaviour at `L₂` and `C` a pre-behaviour of `𝒰_{L₃}`, at pairwise apart `L₁`, `L₂`, `L₃`: #299's
indexed connectives in the linear base (counting classes), an inclusion of sets of constellations.
A reconstruction of the two-operand core of ES2022 Lemma 6.4, by another proof. -/
theorem tensorAt_parAt_subset_linear (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃) (h₁₃ : Apart L₁ L₃)
    (hB : IsBehaviourAt linearBase L₂ B)
    (hC : ∀ Φ, C Φ → stableLocations.UniverseAt selectStable linearBase L₃ Φ) :
    ∀ Ψ, tensorAt linearBase (sitesUnion L₁ L₂) L₃ (parAt linearBase L₁ L₂ A B) C Ψ →
      parAt linearBase L₁ (sitesUnion L₂ L₃) A (tensorAt linearBase L₂ L₃ B C) Ψ := by
  intro Ψ hΨ
  have hU := baseUniverse_linearBase
  have hBU := hB.subset
  have hA₂₃ : Apart L₁ (sitesUnion L₂ L₃) := fun ℓ h₁ h => h.elim (h₁₂ ℓ h₁) (h₁₃ ℓ h₁)
  have hA₁₂₃ : Apart (sitesUnion L₁ L₂) L₃ := fun ℓ h h₃ =>
    h.elim (fun h₁ => h₁₃ ℓ h₁ h₃) fun h₂ => h₂₃ ℓ h₂ h₃
  have eL : sitesUnion (sitesUnion L₁ L₂) L₃ = sitesUnion L₁ (sitesUnion L₂ L₃) :=
    (sitesUnion_assoc L₁ L₂ L₃).symm
  -- the tests of `B ⊗ C` are those of `B ⊙ C`
  have eBC : negAt linearBase (sitesUnion L₂ L₃) (tensorAt linearBase L₂ L₃ B C) =
      negAt linearBase (sitesUnion L₂ L₃) (B.pretensor C) :=
    Locations.orthogonalIn_tensorIn_universeAt hU h₂₃ (fun _ => Or.inl) (fun _ => Or.inr) hBU hC
  have eT : negAt linearBase (sitesUnion L₁ (sitesUnion L₂ L₃))
        (tensorAt linearBase L₁ (sitesUnion L₂ L₃) (negAt linearBase L₁ A)
          (negAt linearBase (sitesUnion L₂ L₃) (tensorAt linearBase L₂ L₃ B C))) =
      negAt linearBase (sitesUnion L₁ (sitesUnion L₂ L₃))
        ((negAt linearBase L₁ A).pretensor
          (negAt linearBase (sitesUnion L₂ L₃) (tensorAt linearBase L₂ L₃ B C))) :=
    Locations.orthogonalIn_tensorIn_universeAt hU hA₂₃ (fun _ => Or.inl) (fun _ => Or.inr)
      (fun _ h => h.1) (fun _ h => h.1)
  rw [parAt_eq, eT]
  refine ⟨eL ▸ hΨ.1, ?_⟩
  rintro _ ⟨a, t, ha, ht, rfl⟩
  rw [eBC] at ht
  -- `a ⊎ t` is a test of `(A ⅋ B) ⊙ C`
  have hat : negAt linearBase (sitesUnion (sitesUnion L₁ L₂) L₃)
      ((parAt linearBase L₁ L₂ A B).pretensor C) (a.disjointUnion t) := by
    refine ⟨eL ▸ Locations.UniverseAt.disjointUnion hU hA₂₃ ha.1 ht.1, ?_⟩
    rintro _ ⟨p, c, hp, hc, rfl⟩
    -- `p ⊎ a` passes the tests of `B`
    have hpa : ∀ y, negAt linearBase L₂ B y → linearBase ((p.disjointUnion a).disjointUnion y) :=
      fun y hy => by
        have hmem := Locations.pretensor_subset_tensorIn_universeAt hU h₁₂ (fun _ => Or.inl)
          (fun _ => Or.inr) (fun _ h => h.1) (fun _ h => h.1) (a.disjointUnion y)
          ⟨a, y, ha, hy, rfl⟩
        have h₀ := (hp.2 _ hmem).1
        exact (hU.congr (((RawConstellation.disjointUnion_comm _ p).trans
          (RawConstellation.disjointUnion_assoc p a y).symm))).mp h₀
    have hy₀ : negAt linearBase L₂ B (emptyConstellation signature) :=
      PreBehaviour.empty_mem_of_isBehaviourIn
        (Locations.isPole_universeAt hU L₂).hasEmptyTest (isBehaviourAt_negAt hBU)
    have hpaU : stableLocations.UniverseAt selectStable linearBase (sitesUnion L₁ L₂)
        (p.disjointUnion a) :=
      ⟨(hU.congr (RawConstellation.disjointUnion_empty_right _)).mp (hpa _ hy₀),
        Locations.LocatedAt.disjointUnion hp.1.2
          (Locations.LocatedAt.mono (h := ha.1.2) fun _ => Or.inl)⟩
    -- `t ⊎ c` passes the members of `B`
    have htc : ∀ b, B b → linearBase (b.disjointUnion (t.disjointUnion c)) := fun b hb => by
      have h₀ := (ht.2 _ ⟨b, c, hb, hc, rfl⟩).1
      exact (hU.congr ((RawConstellation.disjointUnion_assoc b c t).trans
        ((RawConstellation.PresentationEquiv.refl b).disjointUnion
          (RawConstellation.disjointUnion_comm c t)))).mp h₀
    have hb₀ : B (emptyConstellation signature) := PreBehaviour.empty_mem_of_isBehaviourIn
      (Locations.isPole_universeAt hU L₂).hasEmptyTest hB
    have htcU : stableLocations.UniverseAt selectStable linearBase (sitesUnion L₂ L₃)
        (t.disjointUnion c) :=
      ⟨(hU.congr (RawConstellation.disjointUnion_empty_left _)).mp (htc _ hb₀),
        Locations.LocatedAt.disjointUnion ht.1.2
          (Locations.LocatedAt.mono (h := (hC c hc).2) fun _ => Or.inr)⟩
    have hlin := linear_cross h₁₃ hBU hpaU hpa htcU htc
    refine ⟨(hU.congr ((((RawConstellation.PresentationEquiv.refl _).disjointUnion
      (RawConstellation.disjointUnion_comm t c))).trans (unionInterchange p a c t))).mp hlin, ?_⟩
    exact Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono (h := hp.1.2) fun _ => Or.inl)
        (Locations.LocatedAt.mono (h := (hC c hc).2) fun _ => Or.inr))
      (Locations.LocatedAt.disjointUnion
        (Locations.LocatedAt.mono (h := ha.1.2) fun _ h => Or.inl (Or.inl h))
        (Locations.LocatedAt.mono (h := ht.1.2) fun _ h =>
          h.elim (fun h => Or.inl (Or.inr h)) Or.inr))
  have h₀ := hΨ.2 _ hat
  exact eL ▸ h₀

end Distributivity

end TranscendentalSyntax.MLL
