import Experiments.LocalisedStellar.MemberCount
import Experiments.LocalisedStellar.FusedWires
import Experiments.LocalisedStellar.FormulaAssociativity

/-!
# The localised stellar model: variable pairing, and the definable arrows by a count

**Variable pairing** (`VariablePairing`): every ray is a site ray with a variable for payload, and
in its star that variable is in exactly one other ray, of the opposite sign. Wires pair their
variables (`variablePairing_of_wireShaped`). In the localised stellar model ((V0) in #58, C3). Like
the rest of the model, this is an experimental alternative in the blueprint's sense (role X), not
ES2022 as printed; (c) stays the established reconstruction in the main library.

**The pigeonhole** (`wireShaped_of_pairing`): an admissible arrow over a nonempty placement that
pairs its variables and meets the zero-defect condition `2(k⊗ + 1) = n` is wire-shaped. Being
admissible, it has `k⊗ + 1` stars (`admissible_starCount`) and only rays of the members' sign
(`sign_of_admissible`); pairing gives each star two leaves at least, and no leaf is held twice; so
`2·#stars ≤ n`, with one more if a star held three (`blockCount_two`). With `n = 2(k⊗ + 1)`, each
star has exactly two rays, which are partners: a wire. Conversely, a wire-shaped admissible arrow
meets the condition (`pairing_count_of_wireShaped`). The condition keeps the probes' form,
`2 * (placedTensors Θ + 1) = placedLeafCount Θ`.

**The definable arrows** (`IsDefinableArrow`: admissible and wire-shaped) over a nonempty placement
are the members that are admissible, pair their variables and meet the zero-defect condition
(`isDefinableArrow_iff_pairing`). Under pairing `n` is even, so the condition is `k⊗ + 1 = n/2`.
Through `definable_iff_wireShaped`, for derivations with cut and the interpretation up to the sites
of plain rays: the interpretations of the derivations of a nonempty `⊢ Γ` are the members that are
admissible at every entry, pair their variables and meet the condition (`interp_iff_pairing`, under
`hMGU`, the interpretation's argument, its first explicit one). The derivation that
`definable_iff_wireShaped` builds has no cut, but its statement, and so this one, is for derivations
with cut.

**The corollary** (`mixFree_linking_length`): a derivation of a nonempty sequent without MIX has
`k⊗ + 1` axioms. Its vehicle is a member (`oneVehicle_mem_sequent`) with one star per axiom, which
misses no leaf (`oneVehicle_missingCount`), so the count `m + d = k⊗ + 1` of
`LocalisedStellar.MemberCount` applies. The same follows by induction on derivations [hand]; here it
comes from the model. **Negative:** so `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`, which has no tensor and whose
linkings have two axioms, has no derivation without MIX (`fusedSequent_not_mixFree`), while the
fused-wires star of `LocalisedStellar.FusedWires` is an admissible member of it.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.MemberCount`, `LocalisedStellar.FusedWires`, `LocalisedStellar.DefinableArrows`
and `LocalisedStellar.CutDerivationImage`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryPairing.lean`, of branch `research/c3-v0-profiles` at 2a1c06f (the same file at
`research/c3-v0-multiplicative` 97f7640), unchanged but for the names: `placedLeaves` is
`placedLeafCount` (see `LocalisedStellar.MemberCount`). `hMGU` is taken by `interp_iff_pairing`
only.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart siteOf siteOf_key keyCount ite_one_pos ite_one_neg keyCount_succ
  keyCount_congr siteCount siteCount_congr siteCount_or siteCount_eq_zero siteCount_single
  siteCount_erase Rep blockCount exists_rep rep_unique otherIn otherIn_spec)

open Classical

/-! ## Counting along a map -/

section Maps

theorem keyCount_mono : ∀ {N : Nat} {S T : Nat → Prop}, (∀ k, k < N → S k → T k) →
    keyCount N S ≤ keyCount N T
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, S, T, h => by
      rw [keyCount_succ, keyCount_succ]
      have := keyCount_mono (N := n) fun k hk => h k (by omega)
      by_cases hs : S n
      · rw [ite_one_pos hs, ite_one_pos (h n (by omega) hs)]
        omega
      · rw [ite_one_neg hs]
        split <;> omega

theorem siteCount_mono {N : Nat} {A B : StableSite → Prop} (h : ∀ x, x.key < N → A x → B x) :
    siteCount N A ≤ siteCount N B :=
  keyCount_mono fun _ hk ⟨x, hx, e⟩ => ⟨x, h x (e ▸ hk) hx, e⟩

/-- **The image of an injective map has as many sites.** -/
theorem siteCount_image {N : Nat} {A : StableSite → Prop} {g : StableSite → StableSite}
    (hA : ∀ x, A x → x.key < N) (hg : ∀ x, A x → (g x).key < N)
    (hinj : ∀ x y, A x → A y → g x = g y → x = y) :
    siteCount N (fun y => ∃ x, A x ∧ g x = y) = siteCount N A := by
  unfold siteCount
  refine (keyCount_congr fun j _ => ⟨fun ⟨y, ⟨x, hx, e⟩, e'⟩ => ⟨x.key, hA x hx, ⟨x, hx, rfl⟩,
    by rw [siteOf_key, e, e']⟩, fun ⟨k, _, ⟨x, hx, e⟩, e'⟩ => ⟨g x, ⟨x, hx, rfl⟩,
    by rw [← e', ← e, siteOf_key]⟩⟩).trans
    (keyCount_image (S := fun k => ∃ x, A x ∧ x.key = k) (f := fun k => (g (siteOf k)).key)
      (fun k _ ⟨x, hx, e⟩ => by rw [← e, siteOf_key]; exact hg x hx)
      (fun k k' _ _ ⟨x, hx, e⟩ ⟨x', hx', e'⟩ hf => by
        rw [← e, ← e', siteOf_key, siteOf_key] at hf
        rw [← e, ← e', hinj x x' hx hx' (StableSite.key_injective hf)])).symm

/-- **Keys below `n`.** -/
theorem keyCount_lt : ∀ {n m : Nat}, n ≤ m → keyCount n (· < m) = n
  | 0, _, _ => rfl
  | n + 1, m, h => by
      rw [keyCount_succ, keyCount_lt (by omega), ite_one_pos (show n < m by omega)]

end Maps

/-! ## Blocks of two sites -/

section TwoSites

variable {N : Nat} {P : Part}

/-- **Blocks of two sites or more, of exactly two, and one of three.** With every block of two
sites or more, there are at least twice as many sites as blocks; one more if a block has three;
exactly twice as many if every block has two. A representative is sent to another site of its
block, injectively. -/
theorem blockCount_two (hP : IsPart P) (hN : ∀ x, P x x → x.key < N)
    (h2 : ∀ x, P x x → ∃ y, P x y ∧ y ≠ x) :
    2 * blockCount N P ≤ siteCount N (fun x => P x x) ∧
      ((∃ x y z, P x y ∧ P x z ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z) →
        2 * blockCount N P + 1 ≤ siteCount N (fun x => P x x)) ∧
      ((∀ x y z, P x y → P x z → y ≠ x → z ≠ x → y = z) →
        2 * blockCount N P = siteCount N (fun x => P x x)) := by
  have split : siteCount N (fun x => P x x) =
      blockCount N P + siteCount N (fun x => P x x ∧ ¬ Rep P x) := by
    unfold blockCount
    rw [← siteCount_or fun x h h' => h'.2 h]
    refine siteCount_congr fun x _ => ⟨fun h => ?_, fun h => h.elim (·.1) (·.1)⟩
    by_cases hr : Rep P x
    · exact .inl hr
    · exact .inr ⟨h, hr⟩
  -- another site of each block
  have og : ∀ r, Rep P r → P r (otherIn P r) ∧ otherIn P r ≠ r := fun r hr =>
    otherIn_spec (h2 r hr.1)
  have hinj : ∀ r r', Rep P r → Rep P r' → otherIn P r = otherIn P r' → r = r' :=
    fun r r' hr hr' e => rep_unique hP hr hr'
      (hP.trans (og r hr).1 (hP.symm (e ▸ (og r' hr').1)))
  have himg : siteCount N (fun y => ∃ r, Rep P r ∧ otherIn P r = y) = blockCount N P :=
    siteCount_image (fun r hr => hN r hr.1) (fun r hr => hN _ (hP.right (og r hr).1)) hinj
  have hsub : ∀ y, (∃ r, Rep P r ∧ otherIn P r = y) → P y y ∧ ¬ Rep P y := by
    rintro y ⟨r, hr, rfl⟩
    exact ⟨hP.right (og r hr).1, fun h => (og r hr).2 (rep_unique hP h hr (hP.symm (og r hr).1))⟩
  have hle : blockCount N P ≤ siteCount N (fun x => P x x ∧ ¬ Rep P x) := by
    rw [← himg]
    exact siteCount_mono fun y _ h => hsub y h
  refine ⟨by omega, ?_, ?_⟩
  · rintro ⟨x, y, z, hy, hz, hyx, hzx, hyz⟩
    obtain ⟨r, xr, hr⟩ := exists_rep hP (hP.left hy)
    -- a third site of the block, neither its representative nor the other one
    have hw : ∃ w, P r w ∧ w ≠ r ∧ w ≠ otherIn P r := by
      have hxr : P r x := hP.symm xr
      have hyr : P r y := hP.trans hxr hy
      have hzr : P r z := hP.trans hxr hz
      by_cases ex : x ≠ r ∧ x ≠ otherIn P r
      · exact ⟨x, hxr, ex⟩
      by_cases ey : y ≠ r ∧ y ≠ otherIn P r
      · exact ⟨y, hyr, ey⟩
      refine ⟨z, hzr, fun e => ?_, fun e => ?_⟩
      · subst e
        by_cases e1 : x = z
        · exact hzx e1.symm
        · exact ey ⟨hyz, fun e2 => ex ⟨e1, fun e3 => hyx (e2.trans e3.symm)⟩⟩
      · subst e
        by_cases e1 : x = r
        · exact ey ⟨fun e2 => hyx (e2.trans e1.symm), hyz⟩
        · exact ex ⟨e1, fun e3 => hzx e3.symm⟩
    obtain ⟨w, hrw, hwr, hwo⟩ := hw
    have hwB : P w w ∧ ¬ Rep P w :=
      ⟨hP.right hrw, fun h => hwr (rep_unique hP h hr (hP.symm hrw))⟩
    have hwi : ¬ ∃ r', Rep P r' ∧ otherIn P r' = w := by
      rintro ⟨r', hr', e⟩
      obtain rfl : r' = r := rep_unique hP hr' hr
        (hP.trans (e ▸ (og r' hr').1) (hP.symm hrw))
      exact hwo e.symm
    have h1 : blockCount N P + 1 ≤ siteCount N (fun x => P x x ∧ ¬ Rep P x) := by
      rw [← himg, ← siteCount_single (hN w hwB.1),
        ← siteCount_or fun y (h : ∃ r, Rep P r ∧ otherIn P r = y) (e : y = w) => hwi (e ▸ h)]
      exact siteCount_mono fun y _ h => h.elim (hsub y) (fun e => e ▸ hwB)
    omega
  · intro h3
    have hge : siteCount N (fun x => P x x ∧ ¬ Rep P x) ≤ blockCount N P := by
      rw [← himg]
      refine siteCount_mono fun y _ ⟨hy, hny⟩ => ?_
      obtain ⟨r, yr, hr⟩ := exists_rep hP hy
      have hyr : y ≠ r := fun e => hny (e ▸ hr)
      exact ⟨r, hr, h3 r _ _ (og r hr).1 (hP.symm yr) (og r hr).2 hyr⟩
    omega

end TwoSites

/-! ## Variable pairing, and the pigeonhole -/

section Pairing

variable {Θ : Placement} {Φ : RawConstellation signature}

/-- **Variable pairing**: every ray of `Φ` is a site ray with a variable for payload, and in its
star the variable is in exactly one other ray, which has the opposite sign. -/
def VariablePairing (Φ : RawConstellation signature) : Prop :=
  ∀ k p x, Φ.rayRef k p = some x → ∃ b ℓ v, x = siteRay b ℓ (.var v) ∧
    ∃ p' ℓ', p' ≠ p ∧ Φ.rayRef k p' = some (siteRay (!b) ℓ' (.var v)) ∧
      ∀ q b' ℓ'', q ≠ p → Φ.rayRef k q = some (siteRay b' ℓ'' (.var v)) → q = p'

/-- **The rays of a star**, by position. -/
theorem rayRef_of_star {k : Nat} {s : RawStar signature} (hs : Φ k = some s) (p : Nat) :
    Φ.rayRef k p = if h : p < s.1 then some (s.2 ⟨p, h⟩) else none := by
  unfold RawConstellation.rayRef
  rw [hs]

/-- **The rays of a wire.** -/
theorem rayRef_binary {k : Nat} {t u : Term signature} (hs : Φ k = some (binaryStar t u))
    {p : Nat} {x : Term signature} (h : Φ.rayRef k p = some x) :
    (p = 0 ∧ x = t) ∨ (p = 1 ∧ x = u) := by
  rw [rayRef_of_star hs] at h
  by_cases hp : p < 2
  · simp only [binaryStar, hp, ↓reduceDIte, Option.some.injEq] at h
    by_cases e : p = 0
    · simp only [e, ↓reduceIte] at h
      exact .inl ⟨e, h.symm⟩
    · simp only [e, ↓reduceIte] at h
      exact .inr ⟨by omega, h.symm⟩
  · simp [binaryStar, hp] at h

theorem rayRef_binary_zero {k : Nat} {t u : Term signature} (hs : Φ k = some (binaryStar t u)) :
    Φ.rayRef k 0 = some t := by
  rw [rayRef_of_star hs]; rfl

theorem rayRef_binary_one {k : Nat} {t u : Term signature} (hs : Φ k = some (binaryStar t u)) :
    Φ.rayRef k 1 = some u := by
  rw [rayRef_of_star hs]; rfl

/-- **Wires pair their variables.** -/
theorem variablePairing_of_wireShaped (h : WireShaped Φ) : VariablePairing Φ := by
  intro k p x hx
  obtain ⟨s, hs⟩ : ∃ s, Φ k = some s := by
    unfold RawConstellation.rayRef at hx
    split at hx
    · exact ⟨_, by assumption⟩
    · cases hx
  obtain ⟨b, ℓ, ℓ', v, rfl⟩ := h k s hs
  rcases rayRef_binary hs hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨b, ℓ, v, rfl, 1, ℓ', by decide, rayRef_binary_one hs, fun q b' ℓ'' hq h' => ?_⟩
    rcases rayRef_binary hs h' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd rfl hq
    · rfl
  · refine ⟨!b, ℓ', v, rfl, 0, ℓ, by decide, ?_, fun q b' ℓ'' hq h' => ?_⟩
    · rw [Bool.not_not]; exact rayRef_binary_zero hs
    · rcases rayRef_binary hs h' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      · exact absurd rfl hq

/-- **An admissible arrow has only rays of the members' sign**, at the placement's sites. -/
theorem sign_of_admissible (hΘ : PlacedApart Θ) (h : IsAdmissibleArrow Θ Φ) {k p : Nat}
    {b : Bool} {ℓ : StableSite} {t : Term signature} (hx : Φ.rayRef k p = some (siteRay b ℓ t)) :
    b = placedSign Θ ℓ ∧ placedSites Θ ℓ := by
  have hℓ : placedSites Θ ℓ := (h.arrow.mem.1.2.rayRef_siteRay hx).2
  refine ⟨?_, hℓ⟩
  obtain ⟨c, hc, hcℓ⟩ := hℓ
  have hsign := placedSign_eq_leafSign hΘ hc hcℓ
  obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route c.1 c.2).mp hcℓ
  rw [hsign, leafSign_route c.1 c.2 hπ]
  refine Bool.eq_not.mpr fun e => (h.admissible c hc).rightSigns π hπ ⟨k, p, t, ?_⟩
  rw [← e]
  exact hx

/-- **The pigeonhole**: an admissible arrow over a nonempty placement whose variables are paired,
with `2(k⊗ + 1) = n`, is wire-shaped. It has `k⊗ + 1 = n/2` stars (`admissible_starCount`); each
star holds two leaves at least, and no leaf is held twice; so each star holds exactly two, and its
two rays are a wire. -/
theorem wireShaped_of_pairing (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : IsAdmissibleArrow Θ Φ)
    (hv : VariablePairing Φ) (hn : 2 * (placedTensors Θ + 1) = placedLeafCount Θ) :
    WireShaped Φ := by
  obtain ⟨M, hM⟩ := h.arrow.mem.1.1.1
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have hmem := h.arrow.mem
  have hu := placed_atMostOneRayPerSite hΘ hmem
  have hP := isPart_starPartition hu
  have hl : Located (placedSites Θ) Φ := hmem.1.2
  have hm := admissible_starCount hΘ hne h hM hN
  have hb := blockCount_starPartition hΘ hne hmem hM hN
  -- every leaf is held
  have hd0 := missingCount_eq_zero hΘ h N
  have hheld : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Φ (placedSign Θ) k ℓ := fun ℓ hℓ =>
    Classical.byContradiction fun hn' => by
      have := siteCount_erase (N := N) (A := fun ℓ => placedSites Θ ℓ ∧
        ¬ ∃ k, HoldsSite Φ (placedSign Θ) k ℓ) ⟨hℓ, hn'⟩ (hN ℓ hℓ)
      unfold missingCount at hd0
      omega
  have hdom : siteCount N (fun x => starPartition Φ (placedSign Θ) x x) = placedLeafCount Θ := by
    rw [← siteCount_placedSites Θ hΘ hN]
    exact siteCount_congr fun x _ => ⟨hl.mem_of_starPartition, fun hx => by
      obtain ⟨k, hk⟩ := hheld x hx
      exact starPartition_self hk⟩
  -- every ray is a designated site ray with a variable for payload
  have hray : ∀ {k p x}, Φ.rayRef k p = some x → ∃ ℓ v, x = siteRay (placedSign Θ ℓ) ℓ (.var v) :=
    fun {k p x} hx => by
      obtain ⟨b, ℓ, v, rfl, -⟩ := hv k p x hx
      obtain ⟨rfl, -⟩ := sign_of_admissible hΘ h hx
      exact ⟨ℓ, v, rfl⟩
  -- every block has two sites
  have h2 : ∀ x, starPartition Φ (placedSign Θ) x x →
      ∃ y, starPartition Φ (placedSign Θ) x y ∧ y ≠ x := fun x hx => by
    obtain ⟨k, ⟨p, t, hp⟩, -⟩ := hx
    obtain ⟨b, ℓ, v, e, p', ℓ', -, hp', -⟩ := hv k p _ hp
    obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj e
    obtain ⟨e', -⟩ := sign_of_admissible hΘ h hp'
    refine ⟨ℓ', ⟨k, ⟨p, _, hp⟩, ⟨p', .var v, by rw [← e']; exact hp'⟩⟩, fun e'' => ?_⟩
    subst e''
    exact (Bool.eq_not_self _).mp e'.symm
  have hcount := blockCount_two hP (fun x hx => hN x (hl.mem_of_starPartition hx)) h2
  rw [hb, hdom] at hcount
  -- so no star holds three sites
  have h3 : ¬ ∃ x y z, starPartition Φ (placedSign Θ) x y ∧ starPartition Φ (placedSign Θ) x z ∧
      y ≠ x ∧ z ≠ x ∧ y ≠ z := fun hxyz => by
    have := hcount.2.1 hxyz
    omega
  intro k s hs
  have hrs := rayRef_of_star hs
  -- the star's rays are at distinct sites, all held by it
  have hsite : ∀ p (hp : p < s.1), ∃ ℓ v, s.2 ⟨p, hp⟩ = siteRay (placedSign Θ ℓ) ℓ (.var v) :=
    fun p hp => hray (by rw [hrs, dite_eq_left hp])
  have hk : (Φ k).isSome := by rw [hs]; rfl
  obtain ⟨ℓ₀, ⟨p₀, t₀, h₀⟩⟩ := placed_holdsSite hΘ hne hmem hk
  have hp₀ : p₀ < s.1 := by
    rw [hrs] at h₀
    by_cases hp : p₀ < s.1
    · exact hp
    · simp [hp] at h₀
  -- at most two rays
  have hle : s.1 ≤ 2 := by
    refine Nat.le_of_not_lt fun hgt => h3 ?_
    obtain ⟨x₀, v₀, e₀⟩ := hsite 0 (by omega)
    obtain ⟨x₁, v₁, e₁⟩ := hsite 1 (by omega)
    obtain ⟨x₂, v₂, e₂⟩ := hsite 2 hgt
    have r₀ : Φ.rayRef k 0 = some (siteRay (placedSign Θ x₀) x₀ (.var v₀)) := by
      rw [hrs, dite_eq_left (by omega), e₀]
    have r₁ : Φ.rayRef k 1 = some (siteRay (placedSign Θ x₁) x₁ (.var v₁)) := by
      rw [hrs, dite_eq_left (by omega), e₁]
    have r₂ : Φ.rayRef k 2 = some (siteRay (placedSign Θ x₂) x₂ (.var v₂)) := by
      rw [hrs, dite_eq_left hgt, e₂]
    have ne : ∀ {x y : StableSite} {p q : Nat} {v w : Nat}, p ≠ q →
        Φ.rayRef k p = some (siteRay (placedSign Θ x) x (.var v)) →
        Φ.rayRef k q = some (siteRay (placedSign Θ y) y (.var w)) → x ≠ y := fun hpq hx hy e => by
      subst e
      exact hpq (congrArg Prod.snd (hu.eq hx hy))
    exact ⟨x₀, x₁, x₂, ⟨k, ⟨0, _, r₀⟩, ⟨1, _, r₁⟩⟩, ⟨k, ⟨0, _, r₀⟩, ⟨2, _, r₂⟩⟩,
      (ne (by decide) r₀ r₁).symm, (ne (by decide) r₀ r₂).symm, ne (by decide) r₁ r₂⟩
  -- the ray at `0` and its partner make the star
  obtain ⟨b, ℓ, v, e0, p', ℓ', hp'0, hp', -⟩ := hv k 0 (s.2 ⟨0, by omega⟩)
    (by rw [hrs, dite_eq_left (by omega)])
  have hp'lt : p' < s.1 := by
    rw [hrs] at hp'
    by_cases hp : p' < s.1
    · exact hp
    · simp [hp] at hp'
  have h1 : p' = 1 := by omega
  subst h1
  have h2s : s.1 = 2 := by omega
  have e1 : s.2 ⟨1, hp'lt⟩ = siteRay (!b) ℓ' (.var v) := by
    rw [hrs, dite_eq_left hp'lt] at hp'
    exact Option.some.inj hp'
  refine ⟨b, ℓ, ℓ', v, ?_⟩
  obtain ⟨n, f⟩ := s
  simp only at h2s
  subst h2s
  unfold binaryStar
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => exact e0
  | ⟨1, _⟩ => exact e1
  | ⟨_ + 2, hi⟩ => exact absurd hi (by omega)

/-- **A wire-shaped admissible arrow has `2(k⊗ + 1) = n`**: its stars, `k⊗ + 1` of them, hold
two leaves each, and every leaf once. -/
theorem pairing_count_of_wireShaped (hΘ : PlacedApart Θ) (hne : Θ ≠ [])
    (h : IsAdmissibleArrow Θ Φ) (hw : WireShaped Φ) :
    2 * (placedTensors Θ + 1) = placedLeafCount Θ := by
  obtain ⟨M, hM⟩ := h.arrow.mem.1.1.1
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have hmem := h.arrow.mem
  have hu := placed_atMostOneRayPerSite hΘ hmem
  have hP := isPart_starPartition hu
  have hl : Located (placedSites Θ) Φ := hmem.1.2
  have hm := admissible_starCount hΘ hne h hM hN
  have hb := blockCount_starPartition hΘ hne hmem hM hN
  have hd0 := missingCount_eq_zero hΘ h N
  have hheld : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Φ (placedSign Θ) k ℓ := fun ℓ hℓ =>
    Classical.byContradiction fun hn' => by
      have := siteCount_erase (N := N) (A := fun ℓ => placedSites Θ ℓ ∧
        ¬ ∃ k, HoldsSite Φ (placedSign Θ) k ℓ) ⟨hℓ, hn'⟩ (hN ℓ hℓ)
      unfold missingCount at hd0
      omega
  have hdom : siteCount N (fun x => starPartition Φ (placedSign Θ) x x) = placedLeafCount Θ := by
    rw [← siteCount_placedSites Θ hΘ hN]
    exact siteCount_congr fun x _ => ⟨hl.mem_of_starPartition, fun hx => by
      obtain ⟨k, hk⟩ := hheld x hx
      exact starPartition_self hk⟩
  have hv := variablePairing_of_wireShaped hw
  have h2 : ∀ x, starPartition Φ (placedSign Θ) x x →
      ∃ y, starPartition Φ (placedSign Θ) x y ∧ y ≠ x := fun x hx => by
    obtain ⟨k, ⟨p, t, hp⟩, -⟩ := hx
    obtain ⟨b, ℓ, v, e, p', ℓ', -, hp', -⟩ := hv k p _ hp
    obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj e
    obtain ⟨e', -⟩ := sign_of_admissible hΘ h hp'
    refine ⟨ℓ', ⟨k, ⟨p, _, hp⟩, ⟨p', .var v, by rw [← e']; exact hp'⟩⟩, fun e'' => ?_⟩
    subst e''
    exact (Bool.eq_not_self _).mp e'.symm
  -- a wire holds two sites, no more
  have h3 : ∀ x y z, starPartition Φ (placedSign Θ) x y → starPartition Φ (placedSign Θ) x z →
      y ≠ x → z ≠ x → y = z := fun x y z ⟨k, hx, hy⟩ ⟨k', hx', hz⟩ hyx hzx => by
    obtain rfl := hu.star_eq hx hx'
    obtain ⟨s, hs⟩ : ∃ s, Φ k = some s := by
      obtain ⟨p, t, hp⟩ := hx
      unfold RawConstellation.rayRef at hp
      split at hp
      · exact ⟨_, by assumption⟩
      · cases hp
    obtain ⟨b, ℓ, ℓ', v, rfl⟩ := hw k s hs
    have site : ∀ {w}, HoldsSite Φ (placedSign Θ) k w → w = ℓ ∨ w = ℓ' := fun {w} ⟨p, t, hp⟩ => by
      rcases rayRef_binary hs hp with ⟨-, e⟩ | ⟨-, e⟩
      · exact .inl (siteRay_inj e).2.1
      · exact .inr (siteRay_inj e).2.1
    rcases site hx with rfl | rfl <;> rcases site hy with rfl | rfl <;>
      rcases site hz with rfl | rfl <;> first | rfl | exact absurd rfl hyx | exact absurd rfl hzx
  have hcount := (blockCount_two hP (fun x hx => hN x (hl.mem_of_starPartition hx)) h2).2.2 h3
  rw [hb, hdom] at hcount
  omega

/-- **(c): the definable arrows over a nonempty placement**, intrinsically: the members that are
admissible, pair their variables, and have `k⊗ + 1 = n/2`, written `2(k⊗ + 1) = n`. -/
theorem isDefinableArrow_iff_pairing (hΘ : PlacedApart Θ) (hne : Θ ≠ []) :
    IsDefinableArrow Θ Φ ↔ placed Θ Φ ∧ IsAdmissibleArrow Θ Φ ∧ VariablePairing Φ ∧
      2 * (placedTensors Θ + 1) = placedLeafCount Θ := by
  constructor
  · intro h
    exact ⟨h.admissible.arrow.mem, h.admissible, variablePairing_of_wireShaped h.wires,
      pairing_count_of_wireShaped hΘ hne h.admissible h.wires⟩
  · rintro ⟨-, ha, hv, hn⟩
    exact ⟨ha, wireShaped_of_pairing hΘ hne ha hv hn⟩

/-- **(c), the derivations**: through track A's `definable_iff_wireShaped` (derivations with cut),
a constellation is the interpretation of a derivation of a nonempty `⊢ Γ`, up to the sites of plain
rays, exactly when it is a member, admissible at every entry, pairs its variables, and
`2(k⊗ + 1) = n`. -/
theorem interp_iff_pairing
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {Γ : List Formula} (hne : Γ ≠ []) (Φ : RawConstellation signature) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      sequent Γ Φ ∧ (∀ c ∈ rootPlacement Γ 0, AdmissibleAt c.1 c.2 Φ) ∧ VariablePairing Φ ∧
        2 * (placedTensors (rootPlacement Γ 0) + 1) = placedLeafCount (rootPlacement Γ 0) := by
  have hΘ := rootPlacement_apart Γ 0
  have hne' : rootPlacement Γ 0 ≠ [] := rootPlacement_ne_nil hne 0
  rw [definable_iff_wireShaped hMGU]
  constructor
  · rintro ⟨h, ha, hw⟩
    have hA : IsAdmissibleArrow (rootPlacement Γ 0) Φ := ⟨⟨hΘ, h⟩, ha⟩
    exact ⟨h, ha, variablePairing_of_wireShaped hw, pairing_count_of_wireShaped hΘ hne' hA hw⟩
  · rintro ⟨h, ha, hv, hn⟩
    have hA : IsAdmissibleArrow (rootPlacement Γ 0) Φ := ⟨⟨hΘ, h⟩, ha⟩
    exact ⟨h, ha, wireShaped_of_pairing hΘ hne' hA hv hn⟩

end Pairing

/-! ## The corollary: the axioms of a MIX-free derivation -/

section Axioms

variable {Γ : List Formula}

theorem leafRoutes_eq_routes : ∀ C : Formula, C.leafRoutes = ProofLikeStructure.routes C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      simp only [Formula.leafRoutes, ProofLikeStructure.routes, leafRoutes_eq_routes a,
        leafRoutes_eq_routes b]
  | .par a b => by
      simp only [Formula.leafRoutes, ProofLikeStructure.routes, leafRoutes_eq_routes a,
        leafRoutes_eq_routes b]

/-- **The vehicle of a derivation misses no leaf**: its linking pairs all the leaves. -/
theorem oneVehicle_missingCount (d : Derivation Γ) (N : Nat) :
    missingCount N (rootPlacement Γ 0) d.oneVehicle = 0 := by
  refine siteCount_eq_zero fun ℓ _ ⟨⟨c, hc, hℓ⟩, hn⟩ => hn ?_
  obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route c.1 c.2).mp hℓ
  have hx : (c.2.1, c.2.2 ++ π) ∈ ProofLikeStructure.leafVertices Γ 0 := by
    rw [← MLL.placedLeaves_rootPlacement]
    exact MLL.mem_placedLeaves.mpr ⟨c, hc, π, leafRoutes_eq_routes c.1 ▸ hπ, rfl⟩
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp (d.isLinking.mem_iff.mpr hx)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  refine ⟨k, (oneVehicle_holdsSite_iff d).mpr ⟨hk, ?_⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe
  rcases hxe with e' | e'
  · exact .inl (by rw [← e'])
  · exact .inr (by rw [← e'])

/-- **The axioms of a MIX-free derivation of a nonempty sequent are one more than its tensors.**
Its vehicle is a member (`oneVehicle_mem_sequent`), with one star per axiom, that misses no leaf;
the count `m + d = k⊗ + 1` (`member_count`) gives `#axioms = k⊗ + 1`. -/
theorem mixFree_linking_length (d : Derivation Γ) (hm : d.MixFree) (hne : Γ ≠ []) :
    d.linking.length = placedTensors (rootPlacement Γ 0) + 1 := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (rootPlacement Γ 0)
  have hc := member_count (rootPlacement_apart Γ 0) (rootPlacement_ne_nil hne 0)
    (oneVehicle_mem_sequent d hm) (oneLinkingVehicle_supportBelow d.linking) hN
  rw [oneVehicle_missingCount d N] at hc
  have hs : starCount d.linking.length d.oneVehicle = d.linking.length :=
    (keyCount_congr fun k _ => oneLinkingVehicle_isSome_iff d.linking k).trans
      (keyCount_lt (Nat.le_refl _))
  omega

theorem length_flatMap_pair {α : Type} : ∀ L : List (α × α),
    (L.flatMap fun e => [e.1, e.2]).length = 2 * L.length
  | [] => rfl
  | e :: L => by
      rw [List.flatMap_cons, List.length_append, length_flatMap_pair L]
      simp only [List.length_cons, List.length_nil]
      omega

/-- **The corollary: `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥` has no MIX-free derivation.** Such a derivation would
have `k⊗ + 1 = 1` axiom (`mixFree_linking_length`), but its linking pairs the four leaves, with two
axioms. -/
theorem fusedSequent_not_mixFree (i j : Nat) (d : Derivation (fusedSequent i j)) :
    ¬ d.MixFree := fun hm => by
  have h₁ := mixFree_linking_length d hm (List.cons_ne_nil _ _)
  have h₂ := d.isLinking.length_eq
  rw [length_flatMap_pair] at h₂
  have h₃ : (ProofLikeStructure.leafVertices (fusedSequent i j) 0).length = 4 := rfl
  have h₄ : placedTensors (rootPlacement (fusedSequent i j) 0) = 0 := rfl
  omega

end Axioms

end TranscendentalSyntax.MLL.LocalisedStellar
