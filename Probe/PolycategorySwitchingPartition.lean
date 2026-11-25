import Probe.PolycategorySwitching
import Probe.PolycategoryCellNet

/-!
# Probe (research only, #58 C3): the library's switching partitions are `SwitchPart`s (track D)

Track D, WP3 of the Lean design for the generalised sequentialisation (`lit/seq-design.md` §4.4,
open item 1). Every result is [Lean].

**The identification.** The library's switching partition `switchingPartition ϕ C w`
(`Experiments/LocalisedStellar/Completeness.lean`), built from a global switching `ϕ` by
`rootSites` and `restPartition`, one block per component of the switched syntax tree, is a
switching partition in the sense of `SwitchPart` (`Probe/PolycategorySwitching.lean`), with a root
site in its root block (`switchPart_switchingPartition`). By induction on `C`, with extensional
equality of partitions (`funext`, `propext`):
- at a literal, the root block alone is `single`;
- at a tensor, `fuse` of the premises' partitions at their root sites has the blocks of the
  tensor's: a site is in a premise's block of its root site exactly when it is a root site there,
  as the other blocks avoid the root sites (`restPartition_facts`);
- at a par, the union of the premises' partitions is the par's, with the kept premise's root
  (`parLeft` when `ϕ w` is false, `parRight` when it is true).
For a sequent at its roots, the library's `sequentSwitchingPartition ϕ Γ m` is a switching of the
placement (`placedSwitchPart_sequentSwitchingPartition`).

**Layer 2's components** (§4.4, WP3). A layer-2 switching `σ` is read as the library's by keeping
the right premise where `σ` says `r` (`CellNets.Switching.toLibrary`). Then the library's
switching partition is the kernel of layer 2's component map:
- for a formula, the root block is layer 2's component `top` (`rootSites_iff_comps`) and the
  other blocks are its other components (`restPartition_iff_comps`), by induction on the formula,
  for every `top` at or below the address. The names of `comps` are `top` or at or above the
  address (`comps_name`), so the components of the two premises share at most `top`;
- for a sequent at its roots, `sequentSwitchingPartition σ.toLibrary Γ 0 x y` holds exactly when
  `x` and `y` are leaf sites (`leafSites`) with one component (`compOfSite`, layer 2's `compOf`)
  (`sequentSwitchingPartition_iff`). Distinct roots have distinct components, named by addresses
  of distinct root indices.

**Not here.** The converse, that every `SwitchPart` is some library partition, is not needed.

Scope: partitions of `StableSite`; no model, no `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open SitePartition (Part single union fuse)

/-- **The tensor's blocks, as propositions**: the fusion at the root sites lists the same pairs. -/
theorem or_tensor_iff (ax ay bx by' ra rb : Prop) :
    ((ax ∧ ay) ∨ ra) ∨ ((bx ∧ by') ∨ rb) ∨ (ax ∧ by') ∨ (bx ∧ ay) ↔
      ((ax ∨ bx) ∧ (ay ∨ by')) ∨ (ra ∨ rb) := by
  constructor
  · rintro (((⟨h₁, h₂⟩ | h)) | ((⟨h₁, h₂⟩ | h) | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩))
    · exact .inl ⟨.inl h₁, .inl h₂⟩
    · exact .inr (.inl h)
    · exact .inl ⟨.inr h₁, .inr h₂⟩
    · exact .inr (.inr h)
    · exact .inl ⟨.inl h₁, .inr h₂⟩
    · exact .inl ⟨.inr h₁, .inl h₂⟩
  · rintro (⟨h₁ | h₁, h₂ | h₂⟩ | h | h)
    · exact .inl (.inl ⟨h₁, h₂⟩)
    · exact .inr (.inr (.inl ⟨h₁, h₂⟩))
    · exact .inr (.inr (.inr ⟨h₁, h₂⟩))
    · exact .inr (.inl (.inl ⟨h₁, h₂⟩))
    · exact .inl (.inr h)
    · exact .inr (.inl (.inr h))

/-- **A site is in a premise's block of its root site exactly when it is a root site there.** -/
theorem switchingPartition_root_iff (ϕ : Switching) (C : Formula) (v : SequentVertex)
    {r x : StableSite} (hr : rootSites ϕ C v r) :
    switchingPartition ϕ C v x r ↔ rootSites ϕ C v x :=
  ⟨fun h => h.elim (fun h => h.1) (fun h => absurd hr (restPartition_facts ϕ C v h).2.2.2),
    fun h => .inl ⟨h, hr⟩⟩

/-- **The library's switching partition is a switching partition**, with a root site in its root
block. -/
theorem switchPart_switchingPartition (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex),
      ∃ r, rootSites ϕ C w r ∧ SwitchPart C w (switchingPartition ϕ C w) r
  | .atom i, w => by
      have e : switchingPartition ϕ (.atom i) w = single (.address w) :=
        funext fun x => funext fun y => propext
          ⟨fun h => h.elim id False.elim, fun h => .inl h⟩
      rw [e]
      exact ⟨.address w, rfl, .atom i w⟩
  | .negAtom i, w => by
      have e : switchingPartition ϕ (.negAtom i) w = single (.address w) :=
        funext fun x => funext fun y => propext
          ⟨fun h => h.elim id False.elim, fun h => .inl h⟩
      rw [e]
      exact ⟨.address w, rfl, .negAtom i w⟩
  | .tensor a b, w => by
      obtain ⟨r₁, h₁, s₁⟩ := switchPart_switchingPartition ϕ a (child w .left)
      obtain ⟨r₂, h₂, s₂⟩ := switchPart_switchingPartition ϕ b (child w .right)
      have e : fuse (switchingPartition ϕ a (child w .left))
          (switchingPartition ϕ b (child w .right)) r₁ r₂ = switchingPartition ϕ (.tensor a b) w :=
        funext fun x => funext fun y => propext (by
          show switchingPartition ϕ a _ x y ∨ switchingPartition ϕ b _ x y ∨
              (switchingPartition ϕ a _ x r₁ ∧ switchingPartition ϕ b _ y r₂) ∨
              (switchingPartition ϕ b _ x r₂ ∧ switchingPartition ϕ a _ y r₁) ↔ _
          rw [switchingPartition_root_iff ϕ a _ h₁, switchingPartition_root_iff ϕ b _ h₂,
            switchingPartition_root_iff ϕ b _ h₂, switchingPartition_root_iff ϕ a _ h₁]
          exact or_tensor_iff _ _ _ _ _ _)
      rw [← e]
      exact ⟨r₁, .inl h₁, .tensor s₁ s₂⟩
  | .par a b, w => by
      obtain ⟨r₁, h₁, s₁⟩ := switchPart_switchingPartition ϕ a (child w .left)
      obtain ⟨r₂, h₂, s₂⟩ := switchPart_switchingPartition ϕ b (child w .right)
      cases hϕ : ϕ w
      · have e : union (switchingPartition ϕ a (child w .left))
            (switchingPartition ϕ b (child w .right)) = switchingPartition ϕ (.par a b) w := by
          funext x y
          unfold switchingPartition
          rw [rootSites_par, restPartition_par, hϕ]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact propext ⟨fun h => h.elim (fun h => h.elim .inl fun h => .inr (.inl h))
            (fun h => .inr (.inr h)), fun h => h.elim (fun h => .inl (.inl h))
              (fun h => h.elim (fun h => .inl (.inr h)) .inr)⟩
        refine ⟨r₁, ?_, ?_⟩
        · rw [rootSites_par, hϕ]
          exact h₁
        · rw [← e]
          exact .parLeft s₁ s₂
      · have e : union (switchingPartition ϕ a (child w .left))
            (switchingPartition ϕ b (child w .right)) = switchingPartition ϕ (.par a b) w := by
          funext x y
          unfold switchingPartition
          rw [rootSites_par, restPartition_par, hϕ]
          simp only [↓reduceIte]
          exact propext ⟨fun h => h.elim (fun h => .inr (.inl h))
            (fun h => h.elim .inl fun h => .inr (.inr h)), fun h => h.elim (fun h => .inr (.inl h))
              (fun h => h.elim .inl fun h => .inr (.inr h))⟩
        refine ⟨r₂, ?_, ?_⟩
        · rw [rootSites_par, hϕ]
          exact h₂
        · rw [← e]
          exact .parRight s₁ s₂

/-- **The library's switching partition of a sequent is a switching of its root placement.** -/
theorem placedSwitchPart_sequentSwitchingPartition (ϕ : Switching) :
    ∀ (Γ : List Formula) (m : Nat),
      PlacedSwitchPart (rootPlacement Γ m) (sequentSwitchingPartition ϕ Γ m)
  | [], _ => .nil
  | C :: Γ, m =>
      let ⟨_, _, h⟩ := switchPart_switchingPartition ϕ C (m, [])
      .cons h (placedSwitchPart_sequentSwitchingPartition ϕ Γ (m + 1))

/-! ## Layer 2's switched components (§4.4) -/

section Components

open CellNets (comps)

/-- **A layer-2 switching, read as the library's**: keep the right premise where `σ` says `r`. -/
def _root_.TranscendentalSyntax.MLL.CellNets.Switching.toLibrary (σ : CellNets.Switching) :
    Switching :=
  fun v => σ (vertexToAddr v) == .r

theorem toLibrary_toVertex (σ : CellNets.Switching) (w : CellNets.Addr) :
    σ.toLibrary w.toVertex = (σ w == .r) := by
  simp only [CellNets.Switching.toLibrary, vertexToAddr_toVertex]

theorem toLibrary_of_l {σ : CellNets.Switching} {w : CellNets.Addr} (h : σ w = .l) :
    σ.toLibrary w.toVertex = false := by
  rw [toLibrary_toVertex, h]
  rfl

theorem toLibrary_of_r {σ : CellNets.Switching} {w : CellNets.Addr} (h : σ w = .r) :
    σ.toLibrary w.toVertex = true := by
  rw [toLibrary_toVertex, h]
  rfl

theorem child_toVertex_left (w : CellNets.Addr) : child w.toVertex .left = (w.child .l).toVertex :=
  (toVertex_child w .l).symm

theorem child_toVertex_right (w : CellNets.Addr) :
    child w.toVertex .right = (w.child .r).toVertex :=
  (toVertex_child w .r).symm

/-- **The leaves of `comps` are the leaves**, in order. -/
theorem comps_fst (σ : CellNets.Switching) : ∀ (C : Formula) (w top : CellNets.Addr),
    (comps σ C w top).map Prod.fst = (CellNets.litLeaves C w).map Prod.snd
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor A B, w, top => by
      simp only [comps, CellNets.litLeaves, List.map_append, comps_fst σ A, comps_fst σ B]
  | .par A B, w, top => by
      simp only [comps, CellNets.litLeaves]
      cases σ w <;> simp only [List.map_append, comps_fst σ A, comps_fst σ B]

/-- **The names of the components**: `top`, or an address at or above `w`. -/
theorem comps_name (σ : CellNets.Switching) : ∀ (C : Formula) (w top : CellNets.Addr)
    {a n : CellNets.Addr}, (a, n) ∈ comps σ C w top → n = top ∨ (n.1 = w.1 ∧ w.2 <+: n.2)
  | .atom _, _, _, _, _, h | .negAtom _, _, _, _, _, h => by
      simp only [comps, List.mem_singleton, Prod.mk.injEq] at h
      exact .inl h.2
  | .tensor A B, w, top, a, n, h => by
      simp only [comps, List.mem_append] at h
      rcases h with h | h
      · rcases comps_name σ A _ top h with h | ⟨h₁, h₂⟩
        · exact .inl h
        · exact .inr ⟨h₁, (List.prefix_append _ _).trans h₂⟩
      · rcases comps_name σ B _ top h with h | ⟨h₁, h₂⟩
        · exact .inl h
        · exact .inr ⟨h₁, (List.prefix_append _ _).trans h₂⟩
  | .par A B, w, top, a, n, h => by
      simp only [comps] at h
      cases hσ : σ w <;> rw [hσ] at h <;> simp only [List.mem_append] at h
      · rcases h with h | h
        · rcases comps_name σ A _ top h with h | ⟨h₁, h₂⟩
          · exact .inl h
          · exact .inr ⟨h₁, (List.prefix_append _ _).trans h₂⟩
        · rcases comps_name σ B _ _ h with rfl | ⟨h₁, h₂⟩
          · exact .inr ⟨rfl, List.prefix_append _ _⟩
          · exact .inr ⟨h₁, (List.prefix_append _ _).trans h₂⟩
      · rcases h with h | h
        · rcases comps_name σ A _ _ h with rfl | ⟨h₁, h₂⟩
          · exact .inr ⟨rfl, List.prefix_append _ _⟩
          · exact .inr ⟨h₁, (List.prefix_append _ _).trans h₂⟩
        · rcases comps_name σ B _ top h with h | ⟨h₁, h₂⟩
          · exact .inl h
          · exact .inr ⟨h₁, (List.prefix_append _ _).trans h₂⟩

/-- **A name above a child is not at or below the parent.** -/
theorem ne_of_child_prefix {w top n : CellNets.Addr} {s : CellNets.Side} (htop : top.2 <+: w.2)
    (h : (w.child s).2 <+: n.2) : n ≠ top := by
  rintro rfl
  have h₁ := h.length_le
  have h₂ := htop.length_le
  simp [CellNets.Addr.child] at h₁
  omega

/-- **Names above both children are impossible.** -/
theorem not_both_children {w n : CellNets.Addr} (hl : (w.child .l).2 <+: n.2)
    (hr : (w.child .r).2 <+: n.2) : False := by
  have := List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le hl hr (by
    simp [CellNets.Addr.child])) (by simp [CellNets.Addr.child])
  simp [CellNets.Addr.child] at this

/-- **The root block of the library's switching partition is layer 2's component `top`.** -/
theorem rootSites_iff_comps (σ : CellNets.Switching) : ∀ (C : Formula) (w top : CellNets.Addr),
    top.2 <+: w.2 → ∀ ℓ : StableSite, rootSites σ.toLibrary C w.toVertex ℓ ↔
      ∃ a, ℓ = .address a.toVertex ∧ (a, top) ∈ comps σ C w top
  | .atom _, w, top, _, ℓ | .negAtom _, w, top, _, ℓ => by
      simp only [rootSites, comps, List.mem_singleton, Prod.mk.injEq, and_true]
      constructor
      · rintro rfl
        exact ⟨w, rfl, rfl⟩
      · rintro ⟨a, rfl, rfl⟩
        rfl
  | .tensor A B, w, top, htop, ℓ => by
      simp only [rootSites, comps, List.mem_append, child_toVertex_left, child_toVertex_right]
      rw [rootSites_iff_comps σ A _ top (htop.trans (List.prefix_append _ _)),
        rootSites_iff_comps σ B _ top (htop.trans (List.prefix_append _ _))]
      constructor
      · rintro (⟨a, h, h'⟩ | ⟨a, h, h'⟩)
        · exact ⟨a, h, .inl h'⟩
        · exact ⟨a, h, .inr h'⟩
      · rintro ⟨a, h, h' | h'⟩
        · exact .inl ⟨a, h, h'⟩
        · exact .inr ⟨a, h, h'⟩
  | .par A B, w, top, htop, ℓ => by
      rw [rootSites_par]
      cases hσ : σ w
      · simp only [toLibrary_of_l hσ, comps, hσ, Bool.false_eq_true, ↓reduceIte,
          List.mem_append, child_toVertex_left]
        rw [rootSites_iff_comps σ A _ top (htop.trans (List.prefix_append _ _))]
        constructor
        · rintro ⟨a, h, h'⟩
          exact ⟨a, h, .inl h'⟩
        · rintro ⟨a, h, h' | h'⟩
          · exact ⟨a, h, h'⟩
          · exfalso
            rcases comps_name σ B _ _ h' with h'' | ⟨-, h''⟩
            · exact ne_of_child_prefix (s := .r) htop (List.prefix_refl _) h''.symm
            · exact ne_of_child_prefix htop h'' rfl
      · simp only [toLibrary_of_r hσ, comps, hσ, ↓reduceIte, List.mem_append,
          child_toVertex_right]
        rw [rootSites_iff_comps σ B _ top (htop.trans (List.prefix_append _ _))]
        constructor
        · rintro ⟨a, h, h'⟩
          exact ⟨a, h, .inr h'⟩
        · rintro ⟨a, h, h' | h'⟩
          · exfalso
            rcases comps_name σ A _ _ h' with h'' | ⟨-, h''⟩
            · exact ne_of_child_prefix (s := .l) htop (List.prefix_refl _) h''.symm
            · exact ne_of_child_prefix htop h'' rfl
          · exact ⟨a, h, h'⟩

theorem comps_name_self (σ : CellNets.Switching) (C : Formula) (v : CellNets.Addr)
    {a n : CellNets.Addr} (h : (a, n) ∈ comps σ C v v) : v.2 <+: n.2 := by
  rcases comps_name σ C v v h with rfl | ⟨-, h⟩
  · exact List.prefix_refl _
  · exact h

theorem comps_name_ne (σ : CellNets.Switching) (C : Formula) (v top : CellNets.Addr)
    {a n : CellNets.Addr} (h : (a, n) ∈ comps σ C v top) (hn : n ≠ top) : v.2 <+: n.2 := by
  rcases comps_name σ C v top h with h | ⟨-, h⟩
  · exact absurd h hn
  · exact h

/-- **The other blocks of the library's switching partition are layer 2's other components.** -/
theorem restPartition_iff_comps (σ : CellNets.Switching) : ∀ (C : Formula) (w top : CellNets.Addr),
    top.2 <+: w.2 → ∀ x y : StableSite, restPartition σ.toLibrary C w.toVertex x y ↔
      ∃ a b n, x = .address a.toVertex ∧ y = .address b.toVertex ∧
        (a, n) ∈ comps σ C w top ∧ (b, n) ∈ comps σ C w top ∧ n ≠ top
  | .atom _, w, top, _, x, y | .negAtom _, w, top, _, x, y => by
      simp only [restPartition, SitePartition.empty, comps, List.mem_singleton, Prod.mk.injEq,
        false_iff]
      rintro ⟨a, b, n, -, -, ⟨-, rfl⟩, -, hn⟩
      exact hn rfl
  | .tensor A B, w, top, htop, x, y => by
      have hA := restPartition_iff_comps σ A (w.child .l) top (htop.trans (List.prefix_append _ _)) x y
      have hB := restPartition_iff_comps σ B (w.child .r) top (htop.trans (List.prefix_append _ _)) x y
      simp only [restPartition, SitePartition.union, comps, List.mem_append,
        child_toVertex_left, child_toVertex_right, hA, hB]
      constructor
      · rintro (⟨a, b, n, hx, hy, ha, hb, hn⟩ | ⟨a, b, n, hx, hy, ha, hb, hn⟩)
        · exact ⟨a, b, n, hx, hy, .inl ha, .inl hb, hn⟩
        · exact ⟨a, b, n, hx, hy, .inr ha, .inr hb, hn⟩
      · rintro ⟨a, b, n, hx, hy, ha | ha, hb | hb, hn⟩
        · exact .inl ⟨a, b, n, hx, hy, ha, hb, hn⟩
        · exact (not_both_children (comps_name_ne σ A _ top ha hn)
            (comps_name_ne σ B _ top hb hn)).elim
        · exact (not_both_children (comps_name_ne σ A _ top hb hn)
            (comps_name_ne σ B _ top ha hn)).elim
        · exact .inr ⟨a, b, n, hx, hy, ha, hb, hn⟩
  | .par A B, w, top, htop, x, y => by
      rw [restPartition_par]
      cases hσ : σ w
      · have hA := restPartition_iff_comps σ A (w.child .l) top (htop.trans (List.prefix_append _ _)) x y
        have hB := restPartition_iff_comps σ B (w.child .r) _ (List.prefix_refl _) x y
        have hRx := rootSites_iff_comps σ B (w.child .r) _ (List.prefix_refl _) x
        have hRy := rootSites_iff_comps σ B (w.child .r) _ (List.prefix_refl _) y
        have hne : w.child .r ≠ top := ne_of_child_prefix htop (List.prefix_refl _)
        simp only [toLibrary_of_l hσ, Bool.false_eq_true, ↓reduceIte, SitePartition.union,
          block, comps, hσ, List.mem_append, child_toVertex_left, child_toVertex_right, hA, hB,
          hRx, hRy]
        constructor
        · rintro (⟨a, b, n, hx, hy, ha, hb, hn⟩ | ⟨⟨a, hx, ha⟩, ⟨b, hy, hb⟩⟩ |
            ⟨a, b, n, hx, hy, ha, hb, hn⟩)
          · exact ⟨a, b, n, hx, hy, .inl ha, .inl hb, hn⟩
          · exact ⟨a, b, _, hx, hy, .inr ha, .inr hb, hne⟩
          · exact ⟨a, b, n, hx, hy, .inr ha, .inr hb,
              ne_of_child_prefix htop (comps_name_self σ B _ ha)⟩
        · rintro ⟨a, b, n, hx, hy, ha | ha, hb | hb, hn⟩
          · exact .inl ⟨a, b, n, hx, hy, ha, hb, hn⟩
          · exact (not_both_children (comps_name_ne σ A _ top ha hn)
              (comps_name_self σ B _ hb)).elim
          · exact (not_both_children (comps_name_ne σ A _ top hb hn)
              (comps_name_self σ B _ ha)).elim
          · by_cases hn' : n = w.child .r
            · subst hn'
              exact .inr (.inl ⟨⟨a, hx, ha⟩, ⟨b, hy, hb⟩⟩)
            · exact .inr (.inr ⟨a, b, n, hx, hy, ha, hb, hn'⟩)
      · have hA := restPartition_iff_comps σ A (w.child .l) _ (List.prefix_refl _) x y
        have hB := restPartition_iff_comps σ B (w.child .r) top (htop.trans (List.prefix_append _ _)) x y
        have hRx := rootSites_iff_comps σ A (w.child .l) _ (List.prefix_refl _) x
        have hRy := rootSites_iff_comps σ A (w.child .l) _ (List.prefix_refl _) y
        have hne : w.child .l ≠ top := ne_of_child_prefix htop (List.prefix_refl _)
        simp only [toLibrary_of_r hσ, ↓reduceIte, SitePartition.union, block, comps, hσ,
          List.mem_append, child_toVertex_left, child_toVertex_right, hA, hB, hRx, hRy]
        constructor
        · rintro ((⟨⟨a, hx, ha⟩, ⟨b, hy, hb⟩⟩ | ⟨a, b, n, hx, hy, ha, hb, hn⟩) |
            ⟨a, b, n, hx, hy, ha, hb, hn⟩)
          · exact ⟨a, b, _, hx, hy, .inl ha, .inl hb, hne⟩
          · exact ⟨a, b, n, hx, hy, .inl ha, .inl hb,
              ne_of_child_prefix htop (comps_name_self σ A _ ha)⟩
          · exact ⟨a, b, n, hx, hy, .inr ha, .inr hb, hn⟩
        · rintro ⟨a, b, n, hx, hy, ha | ha, hb | hb, hn⟩
          · by_cases hn' : n = w.child .l
            · subst hn'
              exact .inl (.inl ⟨⟨a, hx, ha⟩, ⟨b, hy, hb⟩⟩)
            · exact .inl (.inr ⟨a, b, n, hx, hy, ha, hb, hn'⟩)
          · exact (not_both_children (comps_name_self σ A _ ha)
              (comps_name_ne σ B _ top hb hn)).elim
          · exact (not_both_children (comps_name_self σ A _ hb)
              (comps_name_ne σ B _ top ha hn)).elim
          · exact .inr ⟨a, b, n, hx, hy, ha, hb, hn⟩

/-- **The library's switching partition of a formula is layer 2's components**: two sites are in
one block exactly when they are leaves in one component. -/
theorem switchingPartition_iff_comps (σ : CellNets.Switching) (C : Formula) (w : CellNets.Addr)
    (x y : StableSite) : switchingPartition σ.toLibrary C w.toVertex x y ↔
      ∃ a b n, x = .address a.toVertex ∧ y = .address b.toVertex ∧
        (a, n) ∈ comps σ C w w ∧ (b, n) ∈ comps σ C w w := by
  simp only [switchingPartition, SitePartition.union, block,
    rootSites_iff_comps σ C w w (List.prefix_refl _),
    restPartition_iff_comps σ C w w (List.prefix_refl _) x y]
  constructor
  · rintro (⟨⟨a, hx, ha⟩, ⟨b, hy, hb⟩⟩ | ⟨a, b, n, hx, hy, ha, hb, -⟩)
    · exact ⟨a, b, w, hx, hy, ha, hb⟩
    · exact ⟨a, b, n, hx, hy, ha, hb⟩
  · rintro ⟨a, b, n, hx, hy, ha, hb⟩
    by_cases hn : n = w
    · subst hn
      exact .inl ⟨⟨a, hx, ha⟩, ⟨b, hy, hb⟩⟩
    · exact .inr ⟨a, b, n, hx, hy, ha, hb, hn⟩

/-- **The library's switching partition of a sequent is layer 2's components, root by root.** -/
theorem sequentSwitchingPartition_iff_comps (σ : CellNets.Switching) :
    ∀ (Γ : List Formula) (m : Nat) (x y : StableSite),
      sequentSwitchingPartition σ.toLibrary Γ m x y ↔
        ∃ c ∈ Γ.zip (CellNets.rootAddrs m Γ.length), ∃ a b n, x = .address a.toVertex ∧
          y = .address b.toVertex ∧ (a, n) ∈ comps σ c.1 c.2 c.2 ∧ (b, n) ∈ comps σ c.1 c.2 c.2
  | [], m, x, y => by
      simp [sequentSwitchingPartition, SitePartition.empty]
  | C :: Γ, m, x, y => by
      have h₁ : switchingPartition σ.toLibrary C (m, []) x y ↔ _ :=
        switchingPartition_iff_comps σ C (m, []) x y
      have h₂ := sequentSwitchingPartition_iff_comps σ Γ (m + 1) x y
      show switchingPartition σ.toLibrary C (m, []) x y ∨
        sequentSwitchingPartition σ.toLibrary Γ (m + 1) x y ↔ _
      rw [h₁, h₂, List.length_cons, rootAddrs_succ, List.zip_cons_cons]
      simp only [List.mem_cons, exists_eq_or_imp]

/-- **The leaf sites of the roots**, leaf by leaf. -/
def leafSites (Γ : List Formula) : List StableSite :=
  (CellNets.Plc.leaves (Γ.zip (CellNets.rootAddrs 0 Γ.length))).map fun c => .address c.2.toVertex

/-- **The component of a site**: layer 2's `compOf` at the site's address. -/
def compOfSite (σ : CellNets.Switching) (Γ : List Formula) : StableSite → CellNets.Addr
  | .address v => CellNets.Plc.compOf (Γ.zip (CellNets.rootAddrs 0 Γ.length)) σ (vertexToAddr v)
  | .position _ => (0, [])

theorem comps_flatMap_fst (σ : CellNets.Switching) (Θc : CellNets.Plc) :
    (Θc.flatMap fun c => comps σ c.1 c.2 c.2).map Prod.fst = Θc.leaves.map Prod.snd := by
  simp only [CellNets.Plc.leaves, List.map_flatMap, comps_fst]

theorem lookup_of_mem {β : Type} : ∀ {l : List (CellNets.Addr × β)} {a : CellNets.Addr} {b : β},
    (l.map Prod.fst).Nodup → (a, b) ∈ l → l.lookup a = some b
  | [], _, _, _, h => by cases h
  | (k, c) :: l, a, b, hnd, h => by
      rw [List.lookup_cons]
      rcases List.mem_cons.mp h with e | h
      · cases e
        simp
      · have hne : a ≠ k := fun e =>
          (List.nodup_cons.mp hnd).1 (e ▸ List.mem_map.mpr ⟨(a, b), h, rfl⟩)
        have hb : (a == k) = false := beq_eq_false_iff_ne.mpr hne
        rw [hb]
        exact lookup_of_mem (List.nodup_cons.mp hnd).2 h

theorem mem_zip_rootAddrs {Γ : List Formula} {m : Nat} {c : Formula × CellNets.Addr}
    (hc : c ∈ Γ.zip (CellNets.rootAddrs m Γ.length)) :
    ∃ j, c.2 = (m + j, []) ∧ Γ[j]? = some c.1 := by
  have hm : (c.1, c.2.toVertex) ∈ rootPlacement Γ m := by
    rw [← map_zip_rootAddrs Γ m]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  obtain ⟨j, hj, hj'⟩ := mem_rootPlacement Γ m hm
  exact ⟨j, toVertex_injective hj, hj'⟩

/-- **The switching partition of a sequent at its roots is the kernel of layer 2's component**,
on the leaf sites (§4.4). -/
theorem sequentSwitchingPartition_iff (σ : CellNets.Switching) (Γ : List Formula)
    (x y : StableSite) : sequentSwitchingPartition σ.toLibrary Γ 0 x y ↔
      x ∈ leafSites Γ ∧ y ∈ leafSites Γ ∧ compOfSite σ Γ x = compOfSite σ Γ y := by
  have hnd : ((Γ.zip (CellNets.rootAddrs 0 Γ.length)).flatMap fun c =>
      comps σ c.1 c.2 c.2).map Prod.fst |>.Nodup := by
    rw [comps_flatMap_fst]
    exact leaves_nodup Γ 0
  have hcomp : ∀ {a n : CellNets.Addr}, (a, n) ∈ (Γ.zip (CellNets.rootAddrs 0 Γ.length)).flatMap
      (fun c => comps σ c.1 c.2 c.2) → compOfSite σ Γ (.address a.toVertex) = n := by
    intro a n h
    show ((_ : List (CellNets.Addr × CellNets.Addr)).lookup (vertexToAddr a.toVertex)).getD _ = n
    rw [vertexToAddr_toVertex, lookup_of_mem hnd h]
    rfl
  have hleaf : ∀ {a n : CellNets.Addr}, (a, n) ∈ (Γ.zip (CellNets.rootAddrs 0 Γ.length)).flatMap
      (fun c => comps σ c.1 c.2 c.2) → StableSite.address a.toVertex ∈ leafSites Γ := by
    intro a n h
    have : a ∈ (CellNets.Plc.leaves (Γ.zip (CellNets.rootAddrs 0 Γ.length))).map Prod.snd := by
      rw [← comps_flatMap_fst σ]
      exact List.mem_map.mpr ⟨(a, n), h, rfl⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp this
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  rw [sequentSwitchingPartition_iff_comps]
  constructor
  · rintro ⟨c, hc, a, b, n, rfl, rfl, ha, hb⟩
    have ha' : (a, n) ∈ (Γ.zip (CellNets.rootAddrs 0 Γ.length)).flatMap
        (fun c => comps σ c.1 c.2 c.2) := List.mem_flatMap.mpr ⟨c, hc, ha⟩
    have hb' : (b, n) ∈ (Γ.zip (CellNets.rootAddrs 0 Γ.length)).flatMap
        (fun c => comps σ c.1 c.2 c.2) := List.mem_flatMap.mpr ⟨c, hc, hb⟩
    exact ⟨hleaf ha', hleaf hb', by rw [hcomp ha', hcomp hb']⟩
  · rintro ⟨hx, hy, he⟩
    obtain ⟨⟨L, a⟩, hla, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨L', b⟩, hlb, rfl⟩ := List.mem_map.mp hy
    have hma : a ∈ ((Γ.zip (CellNets.rootAddrs 0 Γ.length)).flatMap
        fun c => comps σ c.1 c.2 c.2).map Prod.fst := by
      rw [comps_flatMap_fst]
      exact List.mem_map.mpr ⟨_, hla, rfl⟩
    have hmb : b ∈ ((Γ.zip (CellNets.rootAddrs 0 Γ.length)).flatMap
        fun c => comps σ c.1 c.2 c.2).map Prod.fst := by
      rw [comps_flatMap_fst]
      exact List.mem_map.mpr ⟨_, hlb, rfl⟩
    obtain ⟨⟨a', n⟩, ha₁, rfl⟩ := List.mem_map.mp hma
    obtain ⟨⟨b', n'⟩, hb₁, rfl⟩ := List.mem_map.mp hmb
    simp only at he ⊢
    rw [hcomp ha₁, hcomp hb₁] at he
    subst he
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp ha₁
    obtain ⟨c', hc', hb⟩ := List.mem_flatMap.mp hb₁
    obtain ⟨j, hj, hj'⟩ := mem_zip_rootAddrs hc
    obtain ⟨j', hj₂, hj₂'⟩ := mem_zip_rootAddrs hc'
    have e₁ : n.1 = c.2.1 := (comps_name σ _ _ _ ha).elim (fun h => by rw [h]) (fun h => h.1)
    have e₂ : n.1 = c'.2.1 := (comps_name σ _ _ _ hb).elim (fun h => by rw [h]) (fun h => h.1)
    rw [hj] at e₁
    rw [hj₂] at e₂
    simp only at e₁ e₂
    obtain rfl : j = j' := by omega
    have hcc : c = c' := by
      rw [hj'] at hj₂'
      obtain ⟨c₁, c₂⟩ := c
      obtain ⟨c₁', c₂'⟩ := c'
      simp only at hj hj₂ hj₂'
      rw [hj, hj₂, Option.some.inj hj₂']
    subst hcc
    exact ⟨c, hc, a', b', n, rfl, rfl, ha, hb⟩

end Components

end TranscendentalSyntax.MLL.ProbeMultiplicative
