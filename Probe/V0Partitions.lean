import Probe.V0Contraction
import Probe.MLLPartitions

/-!
# Probe (experiment only, #58 C3): test–member unions are spanning trees, in `𝒰ᵒ`

For every MLL formula `C`, address `w`, test `T ∈ oitests C w` and member `M ∈ ointerp C w`, the
link graph of `M ⊎ T` is a tree containing every star (`tree_glue`): it is `DependencyAcyclic`, and
every star reaches every star. So every test–member pair is jointly solved (`jointlySolved_all`),
and the identity vehicle is in `⟦⊢ C, C^⊥⟧ᵒ` for every `C` (`identity_osequent_all`), which
re-derives `nested_osequent` (`nested_osequent_of_trees`).

The proof is the one of `c3-v0-components.md`, with the partition theorem of `MLLPartitions`:
- **Star partitions** (`blocks`): two sites in one block when one star holds the rays of a given
  sign at both.
- **Two-sided constellations** (`TwoSided`): `A ⊎ B`, with at most one ray of the given sign per
  site on each side, and links exactly the pairs of such rays at one site. Its dependency graph is
  the bipartite multigraph of the two star partitions: acyclicity and connectivity go both ways
  (`TwoSided.acyclic`, `TwoSided.forest`, `TwoSided.reach`, `TwoSided.conn`).
- **Step 1** (`mt_links`, `twoSided_mt`): `M ⊎ T` is two-sided, `M` with the member signs and `T`
  with the test signs (`PreTest.free`, `no_new_links`, `right_links`).
- **Step 2** (`test_orth`, `member_facts`): `T`'s star partition is in `W(C)^⊥` and `M`'s in
  `W(C^⊥)^⊥`. Each witness partition is the star partition of a generic twin (`realise`,
  `blocks_fuse`), with which the test is a tree (`gen_tree`, in `Iface.tests`). Every star of a test
  holds a ray of the test sign (`test_holds`).
- **Step 3** is `partition_tree`.

Scope: the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`), with a site-only
selection, narrower than ES2022's objective fragment after Def 2.2; counting classes, the library's
ray-injective execution, #292's linear base, stable sites. A reconstruction, not ES2022 Def 6.1,
Def 6.13 or Thm 6.14 as printed. (V0) is experimental; (c) stays the established reconstruction.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Partitions

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic ProbeV0Transport ProbeV0Ident ProbeV0Contraction
  LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples
open ProbeMLLPartitions (Part IsPart Tree Forest Connected BlockPath Dom Orth Wit pc bix canon canon_spec
  siteOf siteOf_key pc_left pc_right pc_sel pc_dual_lt dual_site' acyclic_map bix_eq
  partition_tree)

/-! ## A. The star partition of a constellation -/

section Blocks

/-- **The star `k` of `Φ` holds the ray of sign `s ℓ` at `ℓ`.** -/
def Holds (Φ : RawConstellation signature) (s : StableSite → Bool) (k : Nat) (ℓ : StableSite) :
    Prop :=
  ∃ p t, Φ.rayRef k p = some (ray (s ℓ) ℓ t)

/-- **The star partition of `Φ` for the signs `s`**: two sites in one block when one star holds
the rays of sign `s` at both. -/
def blocks (Φ : RawConstellation signature) (s : StableSite → Bool) : Part :=
  fun x y => ∃ k, Holds Φ s k x ∧ Holds Φ s k y

/-- **At most one ray of sign `s ℓ` at each site `ℓ`.** -/
structure Unique (Φ : RawConstellation signature) (s : StableSite → Bool) : Prop where
  eq : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t t' : Term signature},
    Φ.rayRef k p = some (ray (s ℓ) ℓ t) → Φ.rayRef k' p' = some (ray (s ℓ) ℓ t') → (k, p) = (k', p')

variable {Φ : RawConstellation signature} {s s' : StableSite → Bool}

theorem Unique.star (hu : Unique Φ s) {k k' : Nat} {ℓ : StableSite} (h : Holds Φ s k ℓ)
    (h' : Holds Φ s k' ℓ) : k = k' := by
  obtain ⟨p, t, h⟩ := h
  obtain ⟨p', t', h'⟩ := h'
  exact congrArg Prod.fst (hu.eq h h')

theorem isPart_blocks (hu : Unique Φ s) : IsPart (blocks Φ s) :=
  ⟨fun ⟨k, h, h'⟩ => ⟨k, h', h⟩, fun ⟨k, h₁, h₂⟩ ⟨_, h₂', h₃⟩ =>
    ⟨k, h₁, by rw [hu.star h₂ h₂']; exact h₃⟩⟩

theorem blocks_self {k : Nat} {ℓ : StableSite} (h : Holds Φ s k ℓ) : blocks Φ s ℓ ℓ := ⟨k, h, h⟩

theorem blocks_loc {S : StableSite → Prop} (hl : OLocated S Φ) {ℓ : StableSite}
    (h : blocks Φ s ℓ ℓ) : S ℓ := by
  obtain ⟨_, ⟨_, _, h⟩, -⟩ := h
  exact (loc_ray hl h).2

/-- **Signs that agree at the sites of `Φ` give the same partition.** -/
theorem blocks_congr {S : StableSite → Prop} (hl : OLocated S Φ) (h : ∀ ℓ, S ℓ → s ℓ = s' ℓ) :
    blocks Φ s = blocks Φ s' := by
  have hh : ∀ k ℓ, Holds Φ s k ℓ ↔ Holds Φ s' k ℓ := fun k ℓ => by
    constructor
    · rintro ⟨p, t, e⟩
      have := h ℓ (loc_ray hl e).2
      exact ⟨p, t, by rw [← this]; exact e⟩
    · rintro ⟨p, t, e⟩
      have := h ℓ (loc_ray hl e).2
      exact ⟨p, t, by rw [this]; exact e⟩
  funext x y
  exact propext ⟨fun ⟨k, a, b⟩ => ⟨k, (hh k x).mp a, (hh k y).mp b⟩,
    fun ⟨k, a, b⟩ => ⟨k, (hh k x).mpr a, (hh k y).mpr b⟩⟩

/-- **A site held by the star `k`**, if there is one. -/
noncomputable def repOf (Φ : RawConstellation signature) (s : StableSite → Bool) (k : Nat) :
    StableSite :=
  Classical.epsilon (Holds Φ s k)

theorem repOf_spec {k : Nat} {ℓ : StableSite} (h : Holds Φ s k ℓ) : Holds Φ s k (repOf Φ s k) :=
  Classical.epsilon_spec ⟨ℓ, h⟩

theorem bix_repOf (hu : Unique Φ s) {k : Nat} {ℓ : StableSite} (h : Holds Φ s k ℓ) :
    bix (blocks Φ s) (repOf Φ s k) = bix (blocks Φ s) ℓ :=
  bix_eq (isPart_blocks hu) ⟨k, repOf_spec h, h⟩

/-- **The site of the ray at `(n, p)`.** -/
noncomputable def siteAt (Φ : RawConstellation signature) (n p : Nat) : StableSite :=
  Classical.epsilon fun ℓ => ∃ b t, Φ.rayRef n p = some (ray b ℓ t)

theorem siteAt_eq {n p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : Φ.rayRef n p = some (ray b ℓ t)) : siteAt Φ n p = ℓ := by
  obtain ⟨b', t', h'⟩ := Classical.epsilon_spec
    (p := fun ℓ => ∃ b t, Φ.rayRef n p = some (ray b ℓ t)) ⟨ℓ, b, t, h⟩
  exact (ray_inj (Option.some.inj (h'.symm.trans h))).2.1

/-- **The reference of the ray of sign `s ℓ` at `ℓ`.** -/
noncomputable def refOf (Φ : RawConstellation signature) (s : StableSite → Bool)
    (ℓ : StableSite) : Nat × Nat :=
  Classical.epsilon fun a => ∃ t, Φ.rayRef a.1 a.2 = some (ray (s ℓ) ℓ t)

theorem refOf_eq (hu : Unique Φ s) {k p : Nat} {ℓ : StableSite} {t : Term signature}
    (h : Φ.rayRef k p = some (ray (s ℓ) ℓ t)) : refOf Φ s ℓ = (k, p) := by
  obtain ⟨t', h'⟩ := Classical.epsilon_spec
    (p := fun a : Nat × Nat => ∃ t, Φ.rayRef a.1 a.2 = some (ray (s ℓ) ℓ t)) ⟨(k, p), t, h⟩
  exact hu.eq h' h

end Blocks

/-! ## B. Two-sided constellations: their graph is the bipartite multigraph of their partitions -/

section TwoSided

/-- **A two-sided constellation `A ⊎ B`**: `A` has at most one ray of sign `sA ℓ` at each site,
`B` one of sign `sB ℓ`; the links are exactly such pairs at one site, and their keys are below
`N`. -/
structure TwoSided (A B : RawConstellation signature) (sA sB : StableSite → Bool) (N : Nat) :
    Prop where
  uA : Unique A sA
  uB : Unique B sB
  links : ∀ {a b : Nat × Nat}, (A.disjointUnion B).LinkedRefs selectStable a b →
    ∃ ℓ k p k' p' t t', A.rayRef k p = some (ray (sA ℓ) ℓ t) ∧
      B.rayRef k' p' = some (ray (sB ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p)))
  dual : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t t' : Term signature},
    A.rayRef k p = some (ray (sA ℓ) ℓ t) → B.rayRef k' p' = some (ray (sB ℓ) ℓ t') →
      Dual selectStable (ray (sA ℓ) ℓ t) (ray (sB ℓ) ℓ t')
  keyA : ∀ {k : Nat} {ℓ : StableSite}, Holds A sA k ℓ → ℓ.key < N
  keyB : ∀ {k : Nat} {ℓ : StableSite}, Holds B sB k ℓ → ℓ.key < N

variable {A B : RawConstellation signature} {sA sB : StableSite → Bool} {N : Nat}

/-- **A ray of `A ⊎ B` with a partner** is a ray of `A` of sign `sA ℓ`, or of `B` of sign `sB ℓ`. -/
theorem TwoSided.ref (H : TwoSided A B sA sB N) {a a₀ : Nat × Nat} {v v₀ : Term signature}
    (ha : (A.disjointUnion B).rayRef a.1 a.2 = some v)
    (ha₀ : (A.disjointUnion B).rayRef a₀.1 a₀.2 = some v₀) (hd : Dual selectStable v v₀) :
    ∃ ℓ, (∃ k p t, A.rayRef k p = some (ray (sA ℓ) ℓ t) ∧ a = (2 * k, p)) ∨
      (∃ k p t, B.rayRef k p = some (ray (sB ℓ) ℓ t) ∧ a = (2 * k + 1, p)) := by
  obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, H'⟩ := H.links ⟨v, v₀, ha, ha₀, hd⟩
  rcases H' with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨ℓ, .inl ⟨k, p, t, hA, rfl⟩⟩
  · exact ⟨ℓ, .inr ⟨k', p', t', hB, rfl⟩⟩

/-- **Acyclicity comes down from the partitions**: if `G(P_A, P_B)` is a forest, so is `A ⊎ B`. -/
theorem TwoSided.acyclic (H : TwoSided A B sA sB N) (hf : Forest N (blocks A sA) (blocks B sB)) :
    DependencyAcyclic (A.disjointUnion B) selectStable := by
  let f : Nat × Nat → Nat × Nat := fun a =>
    (if a.1 % 2 = 0 then 2 * bix (blocks A sA) (repOf A sA (a.1 / 2))
      else 2 * bix (blocks B sB) (repOf B sB (a.1 / 2)) + 1,
      (siteAt (A.disjointUnion B) a.1 a.2).key)
  have fA : ∀ {ℓ k p t}, A.rayRef k p = some (ray (sA ℓ) ℓ t) →
      f (2 * k, p) = (2 * bix (blocks A sA) ℓ, ℓ.key) := fun {ℓ k p t} h => by
    have hΦ : (A.disjointUnion B).rayRef (2 * k) p = some (ray (sA ℓ) ℓ t) := (gl_refV k p).trans h
    simp only [f, show 2 * k % 2 = 0 by omega, ↓reduceIte, show 2 * k / 2 = k by omega,
      siteAt_eq hΦ, bix_repOf H.uA ⟨p, t, h⟩]
  have fB : ∀ {ℓ k p t}, B.rayRef k p = some (ray (sB ℓ) ℓ t) →
      f (2 * k + 1, p) = (2 * bix (blocks B sB) ℓ + 1, ℓ.key) := fun {ℓ k p t} h => by
    have hΦ : (A.disjointUnion B).rayRef (2 * k + 1) p = some (ray (sB ℓ) ℓ t) :=
      (gl_refT k p).trans h
    simp only [f, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte,
      show (2 * k + 1) / 2 = k by omega, siteAt_eq hΦ, bix_repOf H.uB ⟨p, t, h⟩]
  refine acyclic_map (R' := pc N (blocks A sA) (blocks B sB)) f ?_ ?_ ?_ hf
  · intro a b v w ha hb hd
    obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, H'⟩ := H.links ⟨v, w, ha, hb, hd⟩
    have hlA : blocks A sA ℓ ℓ := blocks_self ⟨p, t, hA⟩
    have hlB : blocks B sB ℓ ℓ := blocks_self ⟨p', t', hB⟩
    have hN := H.keyA ⟨p, t, hA⟩
    rcases H' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [fA hA, fB hB]
      exact ⟨_, _, pc_left hlA hN, pc_right hlB hN, dual_site' ℓ⟩
    · rw [fB hB, fA hA]
      exact ⟨_, _, pc_right hlB hN, pc_left hlA hN, (dual_site' ℓ).symm⟩
  · intro a b h
    simp only [f, h]
  · intro a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' e
    obtain ⟨ℓ, ⟨k, p, t, hA, rfl⟩ | ⟨k, p, t, hB, rfl⟩⟩ := H.ref ha ha₀ hd <;>
      obtain ⟨ℓ', ⟨k', p', t', hA', rfl⟩ | ⟨k', p', t', hB', rfl⟩⟩ := H.ref hb hb₀ hd'
    · rw [fA hA, fA hA'] at e
      obtain rfl : ℓ = ℓ' := StableSite.key_injective (congrArg Prod.snd e)
      have := H.uA.eq hA hA'
      simp only [Prod.mk.injEq] at this ⊢
      omega
    · rw [fA hA, fB hB'] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [fB hB, fA hA'] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [fB hB, fB hB'] at e
      obtain rfl : ℓ = ℓ' := StableSite.key_injective (congrArg Prod.snd e)
      have := H.uB.eq hB hB'
      simp only [Prod.mk.injEq] at this ⊢
      omega

/-- **Acyclicity goes up to the partitions**: if `A ⊎ B` is acyclic, `G(P_A, P_B)` is a forest. -/
theorem TwoSided.forest (H : TwoSided A B sA sB N)
    (hac : DependencyAcyclic (A.disjointUnion B) selectStable) :
    Forest N (blocks A sA) (blocks B sB) := by
  let g : Nat × Nat → Nat × Nat := fun a =>
    if a.1 % 2 = 0 then (2 * (refOf A sA (siteOf (a.1 / 2))).1, (refOf A sA (siteOf a.2)).2)
    else (2 * (refOf B sB (siteOf (a.1 / 2))).1 + 1, (refOf B sB (siteOf a.2)).2)
  -- the canonical member of a block is held by the same star
  have canA : ∀ {ℓ k p t}, A.rayRef k p = some (ray (sA ℓ) ℓ t) →
      (refOf A sA (canon (blocks A sA) ℓ)).1 = k := fun {ℓ k p t} h => by
    obtain ⟨k₀, ⟨p₀, t₀, h₀⟩, h₁⟩ := canon_spec (blocks_self (s := sA) ⟨p, t, h⟩)
    rw [refOf_eq H.uA h₀]
    exact H.uA.star h₁ ⟨p, t, h⟩
  have canB : ∀ {ℓ k p t}, B.rayRef k p = some (ray (sB ℓ) ℓ t) →
      (refOf B sB (canon (blocks B sB) ℓ)).1 = k := fun {ℓ k p t} h => by
    obtain ⟨k₀, ⟨p₀, t₀, h₀⟩, h₁⟩ := canon_spec (blocks_self (s := sB) ⟨p, t, h⟩)
    rw [refOf_eq H.uB h₀]
    exact H.uB.star h₁ ⟨p, t, h⟩
  have gA : ∀ {ℓ k p t}, A.rayRef k p = some (ray (sA ℓ) ℓ t) →
      g (2 * bix (blocks A sA) ℓ, ℓ.key) = (2 * k, p) := fun {ℓ k p t} h => by
    have e₁ : 2 * bix (blocks A sA) ℓ % 2 = 0 := by omega
    have e₂ : 2 * bix (blocks A sA) ℓ / 2 = bix (blocks A sA) ℓ := by omega
    simp only [g, e₁, ↓reduceIte, e₂]
    rw [show siteOf (bix (blocks A sA) ℓ) = canon (blocks A sA) ℓ from siteOf_key _, canA h,
      siteOf_key, refOf_eq H.uA h]
  have gB : ∀ {ℓ k p t}, B.rayRef k p = some (ray (sB ℓ) ℓ t) →
      g (2 * bix (blocks B sB) ℓ + 1, ℓ.key) = (2 * k + 1, p) := fun {ℓ k p t} h => by
    have e₁ : (2 * bix (blocks B sB) ℓ + 1) % 2 ≠ 0 := by omega
    have e₂ : (2 * bix (blocks B sB) ℓ + 1) / 2 = bix (blocks B sB) ℓ := by omega
    simp only [g, e₁, ↓reduceIte, e₂]
    rw [show siteOf (bix (blocks B sB) ℓ) = canon (blocks B sB) ℓ from siteOf_key _, canB h,
      siteOf_key, refOf_eq H.uB h]
  refine acyclic_map (R' := A.disjointUnion B) g ?_ ?_ ?_ hac
  · intro a b v w ha hb hd
    obtain ⟨ℓ, ⟨k₁, ⟨p₁, t₁, hA⟩, -⟩, ⟨k₂, ⟨p₂, t₂, hB⟩, -⟩, -, H'⟩ := pc_dual_lt ha hb hd
    have hd' := H.dual hA hB
    rcases H' with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · rw [gA hA, gB hB]
      exact ⟨_, _, (gl_refV k₁ p₁).trans hA, (gl_refT k₂ p₂).trans hB, hd'⟩
    · rw [gB hB, gA hA]
      exact ⟨_, _, (gl_refT k₂ p₂).trans hB, (gl_refV k₁ p₁).trans hA, hd'.symm⟩
  · intro a b h
    simp only [g, h]
    split <;> rfl
  · intro a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' e
    obtain ⟨ℓ, ⟨k₁, ⟨p₁, t₁, hA₁⟩, -⟩, ⟨k₂, ⟨p₂, t₂, hB₁⟩, -⟩, -, H₁⟩ := pc_dual_lt ha ha₀ hd
    obtain ⟨ℓ', ⟨k₃, ⟨p₃, t₃, hA₂⟩, -⟩, ⟨k₄, ⟨p₄, t₄, hB₂⟩, -⟩, -, H₂⟩ := pc_dual_lt hb hb₀ hd'
    rcases H₁ with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ <;> rcases H₂ with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩
    · rw [gA hA₁, gA hA₂] at e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e₁, rfl⟩ := e
      obtain rfl : k₁ = k₃ := by omega
      rw [hA₁] at hA₂
      obtain ⟨-, rfl, -⟩ := ray_inj (Option.some.inj hA₂)
      rfl
    · rw [gA hA₁, gB hB₂] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [gB hB₁, gA hA₂] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [gB hB₁, gB hB₂] at e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e₁, rfl⟩ := e
      obtain rfl : k₂ = k₄ := by omega
      rw [hB₁] at hB₂
      obtain ⟨-, rfl, -⟩ := ray_inj (Option.some.inj hB₂)
      rfl

/-- **The star `o` of `A ⊎ B` holds `ℓ`**, on its side. -/
def HoldsU (A B : RawConstellation signature) (sA sB : StableSite → Bool) (o : Nat)
    (ℓ : StableSite) : Prop :=
  (o % 2 = 0 ∧ Holds A sA (o / 2) ℓ) ∨ (o % 2 = 1 ∧ Holds B sB (o / 2) ℓ)

theorem TwoSided.linked (H : TwoSided A B sA sB N) {ℓ : StableSite} {k k' : Nat}
    (hA : Holds A sA k ℓ) (hB : Holds B sB k' ℓ) :
    (A.disjointUnion B).Linked selectStable (2 * k) (2 * k' + 1) := by
  obtain ⟨p, t, hA⟩ := hA
  obtain ⟨p', t', hB⟩ := hB
  exact RawConstellation.linked_of_rayRef (a := (2 * k, p)) (b := (2 * k' + 1, p'))
    ((gl_refV k p).trans hA) ((gl_refT k' p').trans hB) (H.dual hA hB)

theorem TwoSided.reachA (H : TwoSided A B sA sB N) {ℓ : StableSite} {k o : Nat}
    (h : Holds A sA k ℓ) (ho : HoldsU A B sA sB o ℓ) :
    (A.disjointUnion B).LinkReach selectStable o (2 * k) := by
  rcases ho with ⟨e, ho⟩ | ⟨e, ho⟩
  · rw [H.uA.star h ho, show 2 * (o / 2) = o by omega]
    exact .refl
  · rw [show o = 2 * (o / 2) + 1 by omega]
    exact .single (H.linked h ho).symm

theorem TwoSided.reachB (H : TwoSided A B sA sB N) {ℓ : StableSite} {k o : Nat}
    (h : Holds B sB k ℓ) (ho : HoldsU A B sA sB o ℓ) :
    (A.disjointUnion B).LinkReach selectStable o (2 * k + 1) := by
  rcases ho with ⟨e, ho⟩ | ⟨e, ho⟩
  · rw [show o = 2 * (o / 2) by omega]
    exact .single (H.linked ho h)
  · rw [H.uB.star h ho, show 2 * (o / 2) + 1 = o by omega]
    exact .refl

theorem holdsU_of_dom {ℓ : StableSite} (h : Dom (blocks A sA) (blocks B sB) ℓ) :
    ∃ o, HoldsU A B sA sB o ℓ ∧ ((A.disjointUnion B) o).isSome := by
  rcases h with ⟨k, ⟨p, t, h⟩, -⟩ | ⟨k, ⟨p, t, h⟩, -⟩
  · exact ⟨2 * k, .inl ⟨by omega, by rw [show 2 * k / 2 = k by omega]; exact ⟨p, t, h⟩⟩,
      gl_occV (occ_of_rayRef h)⟩
  · exact ⟨2 * k + 1, .inr ⟨by omega, by rw [show (2 * k + 1) / 2 = k by omega]; exact ⟨p, t, h⟩⟩,
      gl_occT (occ_of_rayRef h)⟩

theorem HoldsU.dom {ℓ : StableSite} {o : Nat} (h : HoldsU A B sA sB o ℓ) :
    Dom (blocks A sA) (blocks B sB) ℓ :=
  h.elim (fun ⟨_, h⟩ => .inl (blocks_self h)) (fun ⟨_, h⟩ => .inr (blocks_self h))

/-- **Connectivity comes down**: if `G(P_A, P_B)` is connected and every star holds a site, every
star of `A ⊎ B` reaches every star. -/
theorem TwoSided.reach (H : TwoSided A B sA sB N) (hc : Connected (blocks A sA) (blocks B sB))
    (hA : ∀ k, (A k).isSome → ∃ ℓ, Holds A sA k ℓ) (hB : ∀ k, (B k).isSome → ∃ ℓ, Holds B sB k ℓ) :
    ∀ o o' : (A.disjointUnion B).Occurrence,
      (A.disjointUnion B).LinkReach selectStable o.val o'.val := by
  have main : ∀ {z z' : StableSite}, BlockPath (blocks A sA) (blocks B sB) z z' →
      ∀ o o', HoldsU A B sA sB o z → HoldsU A B sA sB o' z' →
        (A.disjointUnion B).LinkReach selectStable o o' := by
    intro z z' h
    induction h with
    | left h =>
        intro o o' ho ho'
        obtain ⟨k, h, h'⟩ := h
        exact (H.reachA h ho).trans (H.reachA h' ho').symm
    | right h =>
        intro o o' ho ho'
        obtain ⟨k, h, h'⟩ := h
        exact (H.reachB h ho).trans (H.reachB h' ho').symm
    | trans h₁ _ ih₁ ih₂ =>
        intro o o' ho ho'
        obtain ⟨o'', ho'', -⟩ := holdsU_of_dom (h₁.dom (isPart_blocks H.uA) (isPart_blocks H.uB)).2
        exact (ih₁ o o'' ho ho'').trans (ih₂ o'' o' ho'' ho')
  have site : ∀ o : (A.disjointUnion B).Occurrence, ∃ ℓ, HoldsU A B sA sB o.val ℓ := by
    rintro ⟨o, ho⟩
    rcases gl_occ ho with ⟨e, h⟩ | ⟨e, h⟩
    · obtain ⟨ℓ, hℓ⟩ := hA _ h
      exact ⟨ℓ, .inl ⟨e, hℓ⟩⟩
    · obtain ⟨ℓ, hℓ⟩ := hB _ h
      exact ⟨ℓ, .inr ⟨e, hℓ⟩⟩
  intro o o'
  obtain ⟨ℓ, hℓ⟩ := site o
  obtain ⟨ℓ', hℓ'⟩ := site o'
  exact main (hc ℓ ℓ' hℓ.dom hℓ'.dom) _ _ hℓ hℓ'

/-- **Connectivity goes up**: if every star of `A ⊎ B` reaches every star, `G(P_A, P_B)` is
connected. -/
theorem TwoSided.conn (H : TwoSided A B sA sB N)
    (hr : ∀ o o' : (A.disjointUnion B).Occurrence,
      (A.disjointUnion B).LinkReach selectStable o.val o'.val) :
    Connected (blocks A sA) (blocks B sB) := by
  have same : ∀ {o : Nat} {z z' : StableSite}, HoldsU A B sA sB o z → HoldsU A B sA sB o z' →
      BlockPath (blocks A sA) (blocks B sB) z z' := by
    intro o z z' h h'
    rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases h' with ⟨e', h'⟩ | ⟨e', h'⟩
    · exact .left ⟨_, h, h'⟩
    · omega
    · omega
    · exact .right ⟨_, h, h'⟩
  have main : ∀ {o o' : Nat}, (A.disjointUnion B).LinkReach selectStable o o' →
      ∀ z z', HoldsU A B sA sB o z → HoldsU A B sA sB o' z' →
        BlockPath (blocks A sA) (blocks B sB) z z' := by
    intro o o' h
    induction h with
    | refl => exact fun z z' h h' => same h h'
    | @tail j o' _ hl ih =>
        intro z z' hz hz'
        obtain ⟨r, s, hd⟩ := hl
        obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, H'⟩ :=
          H.links (a := (j, r.index.val)) (b := (o', s.index.val)) ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩
        have hjA : ∀ {k}, Holds A sA k ℓ → j = 2 * k → HoldsU A B sA sB j ℓ := fun {k} h e =>
          .inl ⟨by omega, by rw [e, show 2 * k / 2 = k by omega]; exact h⟩
        have hjB : ∀ {k}, Holds B sB k ℓ → j = 2 * k + 1 → HoldsU A B sA sB j ℓ := fun {k} h e =>
          .inr ⟨by omega, by rw [e, show (2 * k + 1) / 2 = k by omega]; exact h⟩
        have hoA : ∀ {k}, Holds A sA k ℓ → o' = 2 * k → HoldsU A B sA sB o' ℓ := fun {k} h e =>
          .inl ⟨by omega, by rw [e, show 2 * k / 2 = k by omega]; exact h⟩
        have hoB : ∀ {k}, Holds B sB k ℓ → o' = 2 * k + 1 → HoldsU A B sA sB o' ℓ := fun {k} h e =>
          .inr ⟨by omega, by rw [e, show (2 * k + 1) / 2 = k by omega]; exact h⟩
        rcases H' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · have e₁' : j = 2 * k := congrArg Prod.fst e₁
          have e₂' : o' = 2 * k' + 1 := congrArg Prod.fst e₂
          exact (ih z ℓ hz (hjA ⟨p, t, hA⟩ e₁')).trans (same (hoB ⟨p', t', hB⟩ e₂') hz')
        · have e₁' : j = 2 * k' + 1 := congrArg Prod.fst e₁
          have e₂' : o' = 2 * k := congrArg Prod.fst e₂
          exact (ih z ℓ hz (hjB ⟨p', t', hB⟩ e₁')).trans (same (hoA ⟨p, t, hA⟩ e₂') hz')
  intro z z' hz hz'
  obtain ⟨o, ho, ho'⟩ := holdsU_of_dom hz
  obtain ⟨o', hp, hp'⟩ := holdsU_of_dom hz'
  exact main (hr ⟨o, ho'⟩ ⟨o', hp'⟩) z z' ho hp

end TwoSided

/-! ## C. Every witness partition is the star partition of a generic twin -/

section Realise

variable {σ : StableSite → Bool}

theorem holds_even {A B : RawConstellation signature} {s : StableSite → Bool} {k : Nat}
    {ℓ : StableSite} : Holds (A.disjointUnion B) s (2 * k) ℓ ↔ Holds A s k ℓ := by
  unfold Holds
  simp only [gl_refV]

theorem holds_odd {A B : RawConstellation signature} {s : StableSite → Bool} {k : Nat}
    {ℓ : StableSite} : Holds (A.disjointUnion B) s (2 * k + 1) ℓ ↔ Holds B s k ℓ := by
  unfold Holds
  simp only [gl_refT]

/-- **The star partition of a union** is the union of the star partitions. -/
theorem blocks_union (A B : RawConstellation signature) (s : StableSite → Bool) :
    blocks (A.disjointUnion B) s = ProbeMLLPartitions.union (blocks A s) (blocks B s) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨n, hx, hy⟩
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [show n = 2 * (n / 2) by omega] at hx hy
      exact .inl ⟨n / 2, holds_even.mp hx, holds_even.mp hy⟩
    · rw [show n = 2 * (n / 2) + 1 by omega] at hx hy
      exact .inr ⟨n / 2, holds_odd.mp hx, holds_odd.mp hy⟩
  · rintro (⟨k, hx, hy⟩ | ⟨k, hx, hy⟩)
    · exact ⟨2 * k, holds_even.mpr hx, holds_even.mpr hy⟩
    · exact ⟨2 * k + 1, holds_odd.mpr hx, holds_odd.mpr hy⟩

/-- **The star partition of `[cℓ(X)]`** is the one block `{ℓ}`. -/
theorem blocks_one {c : Bool} {ℓ : StableSite} (h : σ ℓ = c) :
    blocks (one c ℓ X) σ = ProbeMLLPartitions.single ℓ := by
  have hh : ∀ k ℓ', Holds (one c ℓ X) σ k ℓ' ↔ k = 0 ∧ ℓ' = ℓ := fun k ℓ' => by
    constructor
    · rintro ⟨p, t, e⟩
      obtain ⟨rfl, -, e⟩ := unary_rayRef e
      exact ⟨rfl, (ray_inj e).2.1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, X, by rw [h]; rfl⟩
  funext x y
  exact propext ⟨fun ⟨k, hx, hy⟩ => ⟨((hh k x).mp hx).2, ((hh k y).mp hy).2⟩,
    fun ⟨hx, hy⟩ => ⟨0, (hh 0 x).mpr ⟨rfl, hx⟩, (hh 0 y).mpr ⟨rfl, hy⟩⟩⟩

/-- **The stars of a fusion that hold a site**: the fused star holds the sites of both fused
stars; the others keep theirs. -/
theorem holds_fuse {G₁ G₂ : RawConstellation signature} {S₁ S₂ : StableSite → Prop}
    (v₁ : VSide G₁ S₁ σ) (v₂ : VSide G₂ S₂ σ) {a b n : Nat} {ℓ : StableSite}
    (h : Holds (fuse G₁ a G₂ b) σ n ℓ) :
    (n = 2 * a ∧ (Holds G₁ σ a ℓ ∨ Holds G₂ σ b ℓ)) ∨
      (n % 2 = 0 ∧ n ≠ 2 * a ∧ Holds G₁ σ (n / 2) ℓ) ∨
        (n % 2 = 1 ∧ n ≠ 2 * b + 1 ∧ Holds G₂ σ (n / 2) ℓ) := by
  obtain ⟨p, t, h⟩ := h
  rcases fuse_ref_cases h with ⟨k, x₀, hx, rfl, e⟩ | ⟨k, q, y₀, hy, H⟩
  · obtain ⟨ℓ₀, w₀, -, -, rfl⟩ := v₁.isRay hx
    by_cases hk : k = a
    · subst hk
      simp only [↓reduceIte, ren_ray] at e
      obtain ⟨-, rfl, -⟩ := ray_inj e
      exact .inl ⟨rfl, .inl ⟨p, w₀, hx⟩⟩
    · simp only [hk, ↓reduceIte] at e
      obtain ⟨-, rfl, -⟩ := ray_inj e
      exact .inr (.inl ⟨by omega, by omega, by rw [show 2 * k / 2 = k by omega]; exact ⟨p, w₀, hx⟩⟩)
  · obtain ⟨ℓ₀, w₀, -, -, rfl⟩ := v₂.isRay hy
    rcases H with ⟨rfl, rfl, -, e⟩ | ⟨hk, rfl, rfl, e⟩
    · rw [ren_ray] at e
      obtain ⟨-, rfl, -⟩ := ray_inj e
      exact .inl ⟨rfl, .inr ⟨q, w₀, hy⟩⟩
    · obtain ⟨-, rfl, -⟩ := ray_inj e
      exact .inr (.inr ⟨by omega, by omega,
        by rw [show (2 * k + 1) / 2 = k by omega]; exact ⟨p, w₀, hy⟩⟩)

/-- **The star partition of a fusion of two stars** is the fusion of their blocks. -/
theorem blocks_fuse {G₁ G₂ : RawConstellation signature} {S₁ S₂ : StableSite → Prop}
    (v₁ : VSide G₁ S₁ σ) (v₂ : VSide G₂ S₂ σ) {a b : Nat} {x y : StableSite}
    (ha : Holds G₁ σ a x) (hb : Holds G₂ σ b y) :
    blocks (fuse G₁ a G₂ b) σ = ProbeMLLPartitions.fuse (blocks G₁ σ) (blocks G₂ σ) x y := by
  have u₁ : Unique G₁ σ := ⟨v₁.uniq⟩
  have u₂ : Unique G₂ σ := ⟨v₂.uniq⟩
  have oa : (G₁ a).isSome := by obtain ⟨p, t, h⟩ := ha; exact occ_of_rayRef h
  have ob : (G₂ b).isSome := by obtain ⟨p, t, h⟩ := hb; exact occ_of_rayRef h
  have upA : ∀ {ℓ}, Holds G₁ σ a ℓ → Holds (fuse G₁ a G₂ b) σ (2 * a) ℓ := fun {ℓ} h => by
    obtain ⟨p, t, h⟩ := h
    exact ⟨p, ren evn t, by rw [fuse_refXa ob h, ren_ray]⟩
  have upB : ∀ {ℓ}, Holds G₂ σ b ℓ → Holds (fuse G₁ a G₂ b) σ (2 * a) ℓ := fun {ℓ} h => by
    obtain ⟨q, t, h⟩ := h
    exact ⟨sz G₁ a + q, ren odd t, by rw [fuse_refYb oa h, ren_ray]⟩
  have up₁ : ∀ {k ℓ}, k ≠ a → Holds G₁ σ k ℓ → Holds (fuse G₁ a G₂ b) σ (2 * k) ℓ :=
    fun {k ℓ} hk h => by
      obtain ⟨p, t, h⟩ := h
      exact ⟨p, t, by rw [fuse_refX hk]; exact h⟩
  have up₂ : ∀ {k ℓ}, k ≠ b → Holds G₂ σ k ℓ → Holds (fuse G₁ a G₂ b) σ (2 * k + 1) ℓ :=
    fun {k ℓ} hk h => by
      obtain ⟨p, t, h⟩ := h
      exact ⟨p, t, by rw [fuse_refY hk]; exact h⟩
  funext u v
  apply propext
  constructor
  · rintro ⟨n, hu₀, hv₀⟩
    rcases holds_fuse v₁ v₂ hu₀ with ⟨rfl, hu⟩ | ⟨e, ne, hu⟩ | ⟨e, ne, hu⟩ <;>
      rcases holds_fuse v₁ v₂ hv₀ with ⟨e', hv⟩ | ⟨e', ne', hv⟩ | ⟨e', ne', hv⟩
    · rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact .inl ⟨a, hu, hv⟩
      · exact .inr (.inr (.inl ⟨⟨a, hu, ha⟩, ⟨b, hv, hb⟩⟩))
      · exact .inr (.inr (.inr ⟨⟨b, hu, hb⟩, ⟨a, hv, ha⟩⟩))
      · exact .inr (.inl ⟨b, hu, hv⟩)
    · omega
    · omega
    · omega
    · exact .inl ⟨n / 2, hu, hv⟩
    · omega
    · omega
    · omega
    · exact .inr (.inl ⟨n / 2, hu, hv⟩)
  · rintro (⟨k, hu, hv⟩ | ⟨k, hu, hv⟩ | ⟨⟨k, hu, hx⟩, ⟨k', hv, hy⟩⟩ | ⟨⟨k, hu, hy⟩, ⟨k', hv, hx⟩⟩)
    · by_cases hk : k = a
      · subst hk; exact ⟨2 * k, upA hu, upA hv⟩
      · exact ⟨2 * k, up₁ hk hu, up₁ hk hv⟩
    · by_cases hk : k = b
      · subst hk; exact ⟨2 * a, upB hu, upB hv⟩
      · exact ⟨2 * k + 1, up₂ hk hu, up₂ hk hv⟩
    · obtain rfl := u₁.star hx ha
      obtain rfl := u₂.star hy hb
      exact ⟨2 * k, upA hu, upB hv⟩
    · obtain rfl := u₂.star hy hb
      obtain rfl := u₁.star hx ha
      exact ⟨2 * k', upB hu, upA hv⟩

/-- **Every witness partition of `C` is the star partition of a generic twin** that is itself a
witness of `C`'s interface (`WitF`): one-ray members at the literals, unions at `⊗`, fusions of the
stars holding the two chosen sites at `⅋`. -/
theorem realise : ∀ (C : Formula) (w : SequentVertex), PolOK σ C w → ∀ {W : Part}, Wit C w W →
    ∃ G, WitF C w G G ∧ blocks G σ = W
  | .atom i, w, h, _, rfl => by
      obtain ⟨G, hG⟩ := (iface_allF (.atom i) w h).base
      refine ⟨G, hG, ?_⟩
      rw [hG.1]
      exact blocks_one h
  | .negAtom i, w, h, _, rfl => by
      obtain ⟨G, hG⟩ := (iface_allF (.negAtom i) w h).base
      refine ⟨G, hG, ?_⟩
      rw [hG.1]
      exact blocks_one h
  | .tensor a b, w, ⟨ha, hb⟩, _, ⟨_, _, h₁, h₂, rfl⟩ => by
      obtain ⟨G₁, g₁, e₁⟩ := realise a _ ha h₁
      obtain ⟨G₂, g₂, e₂⟩ := realise b _ hb h₂
      exact ⟨G₁.disjointUnion G₂, ⟨G₁, G₁, G₂, G₂, g₁, g₂, rfl, rfl⟩, by
        rw [blocks_union, e₁, e₂]⟩
  | .par a b, w, ⟨ha, hb⟩, _, ⟨W₁, W₂, x, y, h₁, h₂, hx, hy, rfl⟩ => by
      obtain ⟨G₁, g₁, e₁⟩ := realise a _ ha h₁
      obtain ⟨G₂, g₂, e₂⟩ := realise b _ hb h₂
      have hx' : blocks G₁ σ x x := by rw [e₁]; exact hx
      have hy' : blocks G₂ σ y y := by rw [e₂]; exact hy
      obtain ⟨k₁, hk₁, -⟩ := hx'
      obtain ⟨k₂, hk₂, -⟩ := hy'
      have v₁ := ((iface_allF a _ ha).gen g₁).2.vside
      have v₂ := ((iface_allF b _ hb).gen g₂).2.vside
      have o₁ : (G₁ k₁).isSome := by obtain ⟨p, t, h⟩ := hk₁; exact occ_of_rayRef h
      have o₂ : (G₂ k₂).isSome := by obtain ⟨p, t, h⟩ := hk₂; exact occ_of_rayRef h
      refine ⟨fuse G₁ k₁ G₂ k₂, ⟨G₁, G₁, G₂, G₂, k₁, k₂, g₁, g₂, o₁, o₂, rfl, rfl⟩, ?_⟩
      rw [blocks_fuse v₁ v₂ hk₁ hk₂, e₁, e₂]

end Realise

/-! ## D. Step 2: the star partition of a test is orthogonal to every witness partition -/

section Tests

variable {σ : StableSite → Bool}

/-- **A generic side and a test side make a two-sided constellation** (`gl_links`; a variable
payload unifies with every payload). -/
theorem twoSided_gen {S : StableSite → Prop} {G T : RawConstellation signature}
    (gG : GenSide G S σ) (hT : PreTest T S σ) {N : Nat} (hN : ∀ ℓ, S ℓ → ℓ.key < N) :
    TwoSided G T σ (fun ℓ => !σ ℓ) N where
  uA := ⟨gG.vside.uniq⟩
  uB := ⟨hT.uniq⟩
  links := fun h => by
    rcases gl_links gG.vside hT h with ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩ |
      ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inr ⟨rfl, rfl⟩⟩
  dual := fun hv ht => vt_dual gG.vside hT hv ht (gG.typed hv ht)
  keyA := fun ⟨_, _, h⟩ => hN _ (vray_plain gG.vside h).2.1
  keyB := fun ⟨_, _, h⟩ => hN _ (loc_ray hT.loc h).2

/-- **The last link of a reach between two different stars.** -/
theorem last_link {Ψ : RawConstellation signature} {o j : Nat}
    (h : Ψ.LinkReach selectStable o j) (hne : o ≠ j) : ∃ i, Ψ.Linked selectStable i j := by
  cases h with
  | refl => exact absurd rfl hne
  | tail _ hl => exact ⟨_, hl⟩

/-- **Every star of a test of `C` holds a ray of the test sign**: it reaches a star of a generic
member (`gen_tree`), so it has a link, and a test's links are at its test-sign rays. -/
theorem test_holds {C : Formula} {w : SequentVertex} (hσ : PolOK σ C w)
    {T : RawConstellation signature} (hT : oneg (formulaSites C w) (ointerp C w) T) {k : Nat}
    (hk : (T k).isSome) : ∃ ℓ, Holds T (fun ℓ => !σ ℓ) k ℓ := by
  have I := iface_allF C w hσ
  obtain ⟨hpre, htree, -⟩ := I.tests hT
  obtain ⟨G, hG⟩ := I.base
  obtain ⟨-, gG⟩ := I.gen hG
  obtain ⟨ℓ₀, hℓ₀⟩ := sites_nonempty C w
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  obtain ⟨-, hreach⟩ := htree hG
  obtain ⟨i, r, s', hd⟩ := last_link (hreach ⟨2 * g, gl_occV (occ_of_rayRef hgq)⟩
    ⟨2 * k + 1, gl_occT hk⟩) (by simp only; omega)
  rcases gl_links gG.vside hpre (a := (i, r.index.val)) (b := (2 * k + 1, s'.index.val))
      ⟨_, _, r.rayRef_eq, s'.rayRef_eq, hd⟩ with
    ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, h2, -, -, e⟩ | ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, -, -, e, -⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, -⟩ := e
    obtain rfl : k₂ = k := by omega
    exact ⟨ℓ, p₂, t₁, h2⟩
  · simp only [Prod.mk.injEq] at e
    omega

/-- **Step 2: the star partition of a test of `C` is in `W(C)^⊥`.** For a witness partition `W`, a
generic twin realises it (`realise`); the test is a tree with that twin (`gen_tree`, packaged in
`Iface.tests`), and the tree goes up to the partitions (`TwoSided.forest`, `TwoSided.conn`). -/
theorem test_orth {C : Formula} {w : SequentVertex} (hσ : PolOK σ C w) {N : Nat}
    (hN : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N) {T : RawConstellation signature}
    (hT : oneg (formulaSites C w) (ointerp C w) T) :
    Orth N (Wit C w) (blocks T (fun ℓ => !σ ℓ)) := by
  intro W hW
  have I := iface_allF C w hσ
  obtain ⟨hpre, htree, -⟩ := I.tests hT
  obtain ⟨G, hG, e⟩ := realise C w hσ hW
  obtain ⟨-, gG⟩ := I.gen hG
  obtain ⟨hac, hreach⟩ := htree hG
  have H := twoSided_gen gG hpre hN
  obtain ⟨ℓ₀, hℓ₀⟩ := sites_nonempty C w
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  rw [← e]
  exact ⟨H.forest hac, H.conn hreach, ⟨ℓ₀, .inl (blocks_self ⟨q, .var v, hgq⟩)⟩⟩

end Tests

/-! ## E. Step 1: the links of `M ⊎ T`, and the tree -/

section Pairs

variable {C : Formula} {w : SequentVertex} {T M : RawConstellation signature}

/-- **A bound on the keys of `C`'s sites.** -/
theorem keys_bounded : ∀ (C : Formula) (w : SequentVertex), ∃ N, ∀ ℓ, formulaSites C w ℓ → ℓ.key < N
  | .atom _, w => ⟨(StableSite.address w).key + 1, fun ℓ h => by subst h; omega⟩
  | .negAtom _, w => ⟨(StableSite.address w).key + 1, fun ℓ h => by subst h; omega⟩
  | .tensor a b, w => by
      obtain ⟨N₁, h₁⟩ := keys_bounded a (child w .left)
      obtain ⟨N₂, h₂⟩ := keys_bounded b (child w .right)
      exact ⟨N₁ + N₂, fun ℓ h => h.elim (fun h => by have := h₁ ℓ h; omega)
        (fun h => by have := h₂ ℓ h; omega)⟩
  | .par a b, w => by
      obtain ⟨N₁, h₁⟩ := keys_bounded a (child w .left)
      obtain ⟨N₂, h₂⟩ := keys_bounded b (child w .right)
      exact ⟨N₁ + N₂, fun ℓ h => h.elim (fun h => by have := h₁ ℓ h; omega)
        (fun h => by have := h₂ ℓ h; omega)⟩

/-- **The member signs of `C`, negated, are the member signs of `C^⊥`.** -/
theorem polOK_dual (C : Formula) (w : SequentVertex) : PolOK (fun ℓ => !sg C w ℓ) C.dual w :=
  polOK_aux _ C.dual w fun s hs => by
    rw [ProbeMLLPartitions.sites_dual] at hs
    show (!sg C w s) = sg C.dual w s
    rw [sg_dual C w hs]

theorem not_not_sg (C : Formula) (w : SequentVertex) :
    (fun ℓ => !(fun ℓ => !sg C w ℓ) ℓ) = sg C w :=
  funext fun _ => Bool.not_not _

/-- **A member of `C` is a test of `C^⊥`** (`oitests_dual`): a test side for the negated member
signs, its star partition in `W(C^⊥)^⊥`, every star holding a ray of the member sign. -/
theorem member_facts (hM : ointerp C w M) {N : Nat} (hN : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N) :
    PreTest M (formulaSites C w) (fun ℓ => !sg C w ℓ) ∧ Orth N (Wit C.dual w) (blocks M (sg C w)) ∧
      ∀ k, (M k).isSome → ∃ ℓ, Holds M (sg C w) k ℓ := by
  have hM' : oneg (formulaSites C.dual w) (ointerp C.dual w) M := by
    rw [show oneg (formulaSites C.dual w) (ointerp C.dual w) = oitests C.dual w from rfl,
      oitests_dual]
    exact hM
  have hN' : ∀ ℓ, formulaSites C.dual w ℓ → ℓ.key < N := by
    rw [ProbeMLLPartitions.sites_dual]; exact hN
  have hpre := ((iface_allF C.dual w (polOK_dual C w)).tests hM').1
  rw [ProbeMLLPartitions.sites_dual] at hpre
  have ho := test_orth (polOK_dual C w) hN' hM'
  rw [not_not_sg] at ho
  refine ⟨hpre, ho, fun k hk => ?_⟩
  have := test_holds (polOK_dual C w) hM' hk
  rwa [not_not_sg] at this

/-- **Step 1: the links of `M ⊎ T`** are the pairs of `M`'s ray of the member sign and `T`'s ray of
the test sign at one site. Same-side pairs do not unify (`PreTest.free`); a test's member-sign
ray and a member's test-sign ray never coexist (`no_new_links`). -/
theorem mt_links (hT : oitests C w T) (hM : ointerp C w M)
    (hpM : PreTest M (formulaSites C w) (fun ℓ => !sg C w ℓ)) {a b : Nat × Nat}
    (h : (M.disjointUnion T).LinkedRefs selectStable a b) :
    ∃ ℓ k p k' p' t t', M.rayRef k p = some (ray (sg C w ℓ) ℓ t) ∧
      T.rayRef k' p' = some (ray (!sg C w ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p))) := by
  have hpT : PreTest T (formulaSites C w) (sg C w) := ((ifaceC C w).tests hT).1
  have hU : OLocated (formulaSites C w) (M.disjointUnion T) := (hT.2 M hM).1.2
  obtain ⟨x, y, hx, hy, hd⟩ := h
  obtain ⟨c, ℓ, t₁, t₂, hℓ, -, -, -, rfl, rfl, hu⟩ := dual_obj (hU _ _ _ hx) (hU _ _ _ hy) hd
  have Mfree : ∀ {k p k' p' : Nat} {t s : Term signature},
      M.rayRef k p = some (ray (sg C w ℓ) ℓ t) → M.rayRef k' p' = some (ray (!sg C w ℓ) ℓ s) →
        ¬ Unif t s := fun h1 h2 => hpM.free (by rw [Bool.not_not]; exact h1) h2
  have hc : c = sg C w ℓ ∨ c = !sg C w ℓ := by cases c <;> cases sg C w ℓ <;> simp
  rcases gl_ref (V := M) (T := T) hx with ⟨ha, hx⟩ | ⟨ha, hx⟩ <;>
    rcases gl_ref (V := M) (T := T) hy with ⟨hb, hy⟩ | ⟨hb, hy⟩ <;>
    rcases hc with rfl | rfl
  · exact (Mfree hx hy hu).elim
  · rw [Bool.not_not] at hy
    exact (Mfree hy hx hu.symm).elim
  · exact ⟨ℓ, _, _, _, _, _, _, hx, hy, .inl ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · rw [Bool.not_not] at hy
    exact (no_new_links C w hT hM hℓ hy hx).elim
  · exact (no_new_links C w hT hM hℓ hx hy).elim
  · rw [Bool.not_not] at hy
    exact ⟨ℓ, _, _, _, _, _, _, hy, hx, .inr ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · exact (hpT.free hy hx hu.symm).elim
  · rw [Bool.not_not] at hy
    exact (hpT.free hx hy hu).elim

/-- **`M ⊎ T` is a two-sided constellation**, of the member signs on `M` and the test signs on
`T`; its links unify (`right_links`). -/
theorem twoSided_mt (hT : oitests C w T) (hM : ointerp C w M)
    (hpM : PreTest M (formulaSites C w) (fun ℓ => !sg C w ℓ)) {N : Nat}
    (hN : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N) :
    TwoSided M T (sg C w) (fun ℓ => !sg C w ℓ) N where
  uA := ⟨fun h h' => hpM.uniq (by rw [Bool.not_not]; exact h) (by rw [Bool.not_not]; exact h')⟩
  uB := ⟨((ifaceC C w).tests hT).1.uniq⟩
  links := fun h => mt_links hT hM hpM h
  dual := fun {ℓ _ _ _ _ _ _} hs ht => by
    have hℓ := (loc_ray hpM.loc hs).2
    exact dual_sn (loc_ray hpM.loc hs).1 (loc_ray ((ifaceC C w).tests hT).1.loc ht).1
      (right_links C w hT hM hℓ ht hs).symm
  keyA := fun ⟨_, _, h⟩ => hN _ (loc_ray hpM.loc h).2
  keyB := fun ⟨_, _, h⟩ => hN _ (loc_ray ((ifaceC C w).tests hT).1.loc h).2

/-- **Steps 1–3: the link graph of `M ⊎ T` is a tree containing every star**, for every test `T`
and member `M` of every formula `C` at `w`, in `𝒰ᵒ`. The partitions of `T`'s and `M`'s stars lie in
`W(C)^⊥` and `W(C^⊥)^⊥` (`test_orth`, `member_facts`), so they form a tree (`partition_tree`); the
tree comes down to `M ⊎ T` (`TwoSided.acyclic`, `TwoSided.reach`), every star holding a site. -/
theorem tree_glue (C : Formula) (w : SequentVertex) (hT : oitests C w T) (hM : ointerp C w M) :
    DependencyAcyclic (M.disjointUnion T) selectStable ∧
      ∀ o o' : (M.disjointUnion T).Occurrence,
        (M.disjointUnion T).LinkReach selectStable o.val o'.val := by
  obtain ⟨N, hN⟩ := keys_bounded C w
  have hσ : PolOK (sg C w) C w := polOK_aux _ C w fun _ _ => rfl
  have hpT : PreTest T (formulaSites C w) (sg C w) := ((iface_allF C w hσ).tests hT).1
  have oT : Orth N (Wit C w) (blocks T (fun ℓ => !sg C w ℓ)) := test_orth hσ hN hT
  have sT : ∀ k, (T k).isSome → ∃ ℓ, Holds T (fun ℓ => !sg C w ℓ) k ℓ := fun _ hk =>
    test_holds hσ hT hk
  obtain ⟨hpM, oM, sM⟩ := member_facts hM hN
  have H := twoSided_mt hT hM hpM hN
  have hne : ∃ ℓ, Dom (blocks T (fun ℓ => !sg C w ℓ)) (blocks M (sg C w)) ℓ := by
    obtain ⟨⟨o, ho⟩⟩ := (hT.2 M hM).2.nonempty
    rcases gl_occ ho with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨ℓ, hℓ⟩ := sM _ h
      exact ⟨ℓ, .inr (blocks_self hℓ)⟩
    · obtain ⟨ℓ, hℓ⟩ := sT _ h
      exact ⟨ℓ, .inl (blocks_self hℓ)⟩
  have ht := (partition_tree hN (isPart_blocks H.uB) (isPart_blocks H.uA)
    (fun _ h => blocks_loc hpT.loc h) (fun _ h => blocks_loc hpM.loc h) oT oM hne).symm
  exact ⟨H.acyclic ht.forest, H.reach ht.connected sM sT⟩

end Pairs

/-! ## F. Joint solvability, and identity soundness -/

section Joint

/-- **Every test–member pair is jointly solved**, for every `C` and `w`: the link graph of `M ⊎ T`
is a tree with one class (`tree_glue`), so one substitution per star solves its links
(`class_solution`). -/
theorem jointlySolved_all (C : Formula) (w : SequentVertex) : JointlySolved C w := by
  intro T M hT hM
  have hO := hT.2 M hM
  obtain ⟨hac, hreach⟩ := tree_glue C w hT hM
  obtain ⟨N, hN⟩ := hO.1.1.1
  exact class_solution hN hO.1.1.2.1 hac hO.2 hreach

/-- **Identity soundness for every `C`**, in `𝒰ᵒ`: the identity vehicle is in `⟦⊢ C, C^⊥⟧ᵒ`
(`identity_osequent` with `jointlySolved_all`). -/
theorem identity_osequent_all (C : Formula) :
    osequent [C, C.dual] (idVehicle C r₀ (swapRel 0 1)) :=
  identity_osequent C (jointlySolved_all C r₀)

/-- **The check against `V0Nested`**: `nested_osequent`, re-derived through
`nested_of_jointlySolved`. -/
theorem nested_osequent_of_trees : osequent Γn typedN :=
  nested_of_jointlySolved (jointlySolved_all FL r₀)

end Joint

end TranscendentalSyntax.MLL.ProbeV0Partitions
