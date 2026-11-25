import TranscendentalSyntax.PartitionTreeCount
import Experiments.LocalisedStellar.Admissibility

/-!
# The localised stellar model: the stars, missed leaves and tensors of a member

For every member `Φ` of a nonempty apart placement `Θ`, with `m` its stars (`starCount`), `d` the
leaves where it has no ray of the members' sign (`missingCount`), and `k⊗` the tensors of `Θ`'s
formulas (`placedTensors`):

`m + d = k⊗ + 1` (`member_count`).

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

No admissibility is assumed. The proof is the partition form, with `n` the number of leaves of `Θ`
(`placedLeafCount`).
- The member's star partition, for the members' signs, is orthogonal to every union `W` of witness
  partitions of the duals of `Θ`'s formulas (`placed_starPartition_orth`), so `G(W, P)` is a tree.
- Its links are the sites in both domains: `W` covers every site, and rays of the wrong sign are not
  in the star partition, so the links are the `n − d` sites where `Φ` has the members' ray.
- Its vertices are the `n − k⊗` blocks of `W` (`dualWitFamily_facts`, from `blockCount_wit`: one
  block per leaf and one fewer per par; the pars of `C^⊥` are the tensors of `C`) and the `m` blocks
  of the star partition, one per star (`blockCount_starPartition`: each star holds a site,
  `placed_holdsSite`, and two stars hold none in common).
- The count of a tree (the main library's `SitePartition.tree_count`) gives
  `(n − d) + 1 = (n − k⊗) + m`.

**The admissible case, `d = 0`** (`missingCount_eq_zero`, `admissible_starCount`): an admissible
arrow over a nonempty placement has exactly `k⊗ + 1` stars. Admissibility enters through the
coverage of each formula, read as its star partition (`leafCoverage_iff_starPartition`).

No `hMGU` is used.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.SequentStarPartitions`, through the star partition of a member and its
orthogonality to the witnesses, and of `LocalisedStellar.Admissibility`, through their theorems,
with the main library's partitions and their tree count (`PartitionTreeCount`).

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryMemberCount.lean`, and of `leafCoverage_iff_starPartition` of
`Probe/ExternalCoverage.lean`, of branch `research/c3-v0-profiles` at 2a1c06f (the first at
`research/c3-v0-multiplicative` 97f7640 too), unchanged but for the names. The probe's
`placedLeaves` is `placedLeafCount`, as the main library has a `placedLeaves`, the list of the
leaves, and `isNegativeRoute` is the probe's `litNeg`. `leafCoverage_iff_starPartition`, which
`LocalisedStellar.ExternalCoverage` left on the research branch, is here, beside its one use. The
counts of the blocks of unions and fusions that the proof uses are in the main library's
`PartitionTreeCount`. The probe's checks (`Probe/PolycategoryCountExamples.lean`) are not ported.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Dom DomApart Wit union single fuse wit_basic keyCount
  keyCount_succ keyCount_congr keyCount_or keyCount_eq_zero keyCount_eq_one siteCount
  siteCount_congr siteCount_or siteCount_eq_zero siteCount_single Rep blockCount exists_rep
  rep_unique edgeCount tree_count blockCount_union blockCount_single blockCount_empty
  blockCount_fuse)

open Classical

/-! ## The coverage, as a star partition -/

section Coverage

variable {C : Formula} {w : SequentVertex} {Φ : RawConstellation signature}

/-- **The coverage is the support of the star partition** for the members' signs, at `C`'s
leaves. -/
theorem leafCoverage_iff_starPartition {π : List Branch} :
    leafCoverage C w Φ π ↔ π ∈ C.leafRoutes ∧ starPartition Φ (leafSign C w)
      (.address (w.1, w.2 ++ π)) (.address (w.1, w.2 ++ π)) :=
  and_congr_right fun hπ => by
    show (∃ k p t, _ = some (siteRay (!isNegativeRoute C π) _ t)) ↔ ∃ k, _ ∧ _
    rw [← leafSign_route C w hπ]
    exact ⟨fun ⟨k, h⟩ => ⟨k, h, h⟩, fun ⟨k, h, _⟩ => ⟨k, h⟩⟩

end Coverage

/-! ## Leaves and connectives -/

section Formulas

/-- **The number of leaves of a formula.** -/
def leafCount : Formula → Nat
  | .atom _ => 1
  | .negAtom _ => 1
  | .tensor a b => leafCount a + leafCount b
  | .par a b => leafCount a + leafCount b

/-- **The number of its tensors.** -/
def tensorCount : Formula → Nat
  | .atom _ => 0
  | .negAtom _ => 0
  | .tensor a b => tensorCount a + tensorCount b + 1
  | .par a b => tensorCount a + tensorCount b

/-- **The number of its pars.** -/
def parCount : Formula → Nat
  | .atom _ => 0
  | .negAtom _ => 0
  | .tensor a b => parCount a + parCount b
  | .par a b => parCount a + parCount b + 1

theorem leafCount_dual : ∀ C : Formula, leafCount C.dual = leafCount C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by simp only [Formula.dual, leafCount, leafCount_dual a, leafCount_dual b]
  | .par a b => by simp only [Formula.dual, leafCount, leafCount_dual a, leafCount_dual b]

/-- **The pars of the dual are the tensors.** -/
theorem parCount_dual : ∀ C : Formula, parCount C.dual = tensorCount C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by simp only [Formula.dual, parCount, tensorCount, parCount_dual a,
      parCount_dual b]
  | .par a b => by simp only [Formula.dual, parCount, tensorCount, parCount_dual a,
      parCount_dual b]

/-- **The leaves of a placement**, `n`. -/
def placedLeafCount (Θ : Placement) : Nat := (Θ.map fun c => leafCount c.1).sum

/-- **Its tensors**, `k⊗`. -/
def placedTensors (Θ : Placement) : Nat := (Θ.map fun c => tensorCount c.1).sum

/-- **A formula's sites are its leaves**, counted below a bound on their keys. -/
theorem siteCount_formulaSites {N : Nat} : ∀ (C : Formula) (w : SequentVertex),
    (∀ ℓ, formulaSites C w ℓ → ℓ.key < N) → siteCount N (formulaSites C w) = leafCount C
  | .atom _, w, hN => siteCount_single (hN _ rfl)
  | .negAtom _, w, hN => siteCount_single (hN _ rfl)
  | .tensor a b, w, hN => by
      show siteCount N (fun ℓ => formulaSites a _ ℓ ∨ formulaSites b _ ℓ) = _
      rw [siteCount_or fun ℓ h h' => formulaSites_apart a b w ℓ h h',
        siteCount_formulaSites a _ fun ℓ h => hN ℓ (.inl h),
        siteCount_formulaSites b _ fun ℓ h => hN ℓ (.inr h)]
      rfl
  | .par a b, w, hN => by
      show siteCount N (fun ℓ => formulaSites a _ ℓ ∨ formulaSites b _ ℓ) = _
      rw [siteCount_or fun ℓ h h' => formulaSites_apart a b w ℓ h h',
        siteCount_formulaSites a _ fun ℓ h => hN ℓ (.inl h),
        siteCount_formulaSites b _ fun ℓ h => hN ℓ (.inr h)]
      rfl

/-- **A placement's sites are its leaves.** -/
theorem siteCount_placedSites {N : Nat} : ∀ (Θ : Placement), PlacedApart Θ →
    (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) → siteCount N (placedSites Θ) = placedLeafCount Θ
  | [], _, _ => siteCount_eq_zero fun _ _ ⟨_, hc, _⟩ => by cases hc
  | (C, w) :: Θ, h, hN => by
      rw [placedSites_cons]
      show siteCount N (fun ℓ => formulaSites C w ℓ ∨ placedSites Θ ℓ) = _
      rw [siteCount_or fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂,
        siteCount_formulaSites C w fun ℓ hℓ => hN ℓ ⟨_, List.mem_cons_self, hℓ⟩,
        siteCount_placedSites Θ h.tail fun ℓ hℓ => hN ℓ (by
          rw [placedSites_cons]; exact .inr hℓ)]
      simp [placedLeafCount]

end Formulas

/-! ## The blocks of the witness partitions -/

section Witnesses

variable {N : Nat}

/-- **A witness partition has a block per leaf, less one per par**: one block at a literal, the
union at `⊗`, one fusion at `⅋`. -/
theorem blockCount_wit : ∀ {C : Formula} {w : SequentVertex} {W : Part}, Wit C w W →
    (∀ ℓ, formulaSites C w ℓ → ℓ.key < N) → blockCount N W + parCount C = leafCount C
  | .atom _, _, _, rfl, hN => blockCount_single (hN _ rfl)
  | .negAtom _, _, _, rfl, hN => blockCount_single (hN _ rfl)
  | .tensor a b, w, _, ⟨W₁, W₂, h₁, h₂, rfl⟩, hN => by
      obtain ⟨p₁, d₁, -⟩ := wit_basic h₁
      obtain ⟨p₂, d₂, -⟩ := wit_basic h₂
      rw [blockCount_union p₁ p₂ fun ℓ h h' => formulaSites_apart a b w ℓ (d₁ ℓ h) (d₂ ℓ h')]
      have e₁ := blockCount_wit h₁ fun ℓ h => hN ℓ (.inl h)
      have e₂ := blockCount_wit h₂ fun ℓ h => hN ℓ (.inr h)
      simp only [parCount, leafCount]
      omega
  | .par a b, w, _, ⟨W₁, W₂, x, y, h₁, h₂, hx, hy, rfl⟩, hN => by
      obtain ⟨p₁, d₁, -⟩ := wit_basic h₁
      obtain ⟨p₂, d₂, -⟩ := wit_basic h₂
      have hf := blockCount_fuse (N := N) p₁ p₂
        (fun ℓ h h' => formulaSites_apart a b w ℓ (d₁ ℓ h) (d₂ ℓ h')) hx hy
        (fun ℓ h => h.elim (fun h => hN ℓ (.inl (d₁ ℓ h))) (fun h => hN ℓ (.inr (d₂ ℓ h))))
      have e₁ := blockCount_wit h₁ fun ℓ h => hN ℓ (.inl h)
      have e₂ := blockCount_wit h₂ fun ℓ h => hN ℓ (.inr h)
      simp only [parCount, leafCount]
      omega

/-- **A union of witness partitions of the duals of a placement's formulas**: a partition of
exactly the placement's sites, with `n - k⊗` blocks. -/
theorem dualWitFamily_facts : ∀ {Θ : Placement} {W : Part}, DualWitFamily Θ W → PlacedApart Θ →
    (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) →
      IsPart W ∧ (∀ ℓ, W ℓ ℓ ↔ placedSites Θ ℓ) ∧
        blockCount N W + placedTensors Θ = placedLeafCount Θ
  | [], _, h, _, _ => by
      change _ = SitePartition.empty at h
      subst h
      exact ⟨SitePartition.isPart_empty, fun ℓ => ⟨False.elim, fun ⟨_, hc, _⟩ => by cases hc⟩,
        by rw [blockCount_empty]; rfl⟩
  | (C, w) :: Θ, _, ⟨W₁, W₂, h₁, h₂, rfl⟩, hΘ, hN => by
      have hN' : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N := fun ℓ hℓ => hN ℓ (by
        rw [placedSites_cons]; exact .inr hℓ)
      have hNC : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N := fun ℓ hℓ =>
        hN ℓ ⟨_, List.mem_cons_self, hℓ⟩
      obtain ⟨p₂, d₂, c₂⟩ := dualWitFamily_facts h₂ hΘ.tail hN'
      obtain ⟨p₁, d₁, e₁⟩ := wit_basic h₁
      rw [formulaSites_dual] at d₁ e₁
      have hap : DomApart W₁ W₂ := fun ℓ h h' =>
        formulaSites_apart_placed hΘ.head ℓ (d₁ ℓ h) ((d₂ ℓ).mp h')
      refine ⟨SitePartition.isPart_union p₁ p₂ hap, fun ℓ => ?_, ?_⟩
      · rw [placedSites_cons]
        exact ⟨fun h => h.elim (fun h => .inl (d₁ ℓ h)) (fun h => .inr ((d₂ ℓ).mp h)),
          fun h => h.elim (fun h => .inl (e₁ ℓ h)) (fun h => .inr ((d₂ ℓ).mpr h))⟩
      · rw [blockCount_union p₁ p₂ hap]
        have hw := blockCount_wit h₁ (by rw [formulaSites_dual]; exact hNC)
        rw [parCount_dual, leafCount_dual] at hw
        simp only [placedTensors, placedLeafCount, List.map_cons, List.sum_cons] at c₂ ⊢
        omega

end Witnesses

/-! ## The blocks of a member's star partition are its stars -/

section Stars

/-- **The number of stars** of `Φ` below `M`. -/
noncomputable def starCount (M : Nat) (Φ : RawConstellation signature) : Nat :=
  keyCount M fun k => (Φ k).isSome

/-- **Counting along an injective map**: the keys below `M` with `S`, sent injectively to keys below
`N`, are as many as their images. -/
theorem keyCount_image {M N : Nat} {S : Nat → Prop} {f : Nat → Nat}
    (hf : ∀ k, k < M → S k → f k < N)
    (hinj : ∀ k k', k < M → k' < M → S k → S k' → f k = f k' → k = k') :
    keyCount M S = keyCount N fun j => ∃ k, k < M ∧ S k ∧ f k = j := by
  induction M with
  | zero => exact (keyCount_eq_zero fun _ _ ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _)).symm
  | succ M ih =>
      rw [keyCount_succ, ih (fun k hk => hf k (by omega))
        (fun k k' hk hk' => hinj k k' (by omega) (by omega))]
      by_cases hs : S M
      · have hfM : f M < N := hf M (by omega) hs
        have key : (keyCount N fun j => ∃ k, k < M + 1 ∧ S k ∧ f k = j) =
            keyCount N fun j => (∃ k, k < M ∧ S k ∧ f k = j) ∨ j = f M := by
          refine keyCount_congr fun j _ => ⟨fun ⟨k, hk, h, e⟩ => ?_, fun h => ?_⟩
          · by_cases hkM : k = M
            · subst hkM
              exact .inr e.symm
            · exact .inl ⟨k, by omega, h, e⟩
          · rcases h with ⟨k, hk, h, e⟩ | e
            · exact ⟨k, by omega, h, e⟩
            · exact ⟨M, by omega, hs, e.symm⟩
        rw [key, keyCount_or fun j _ ⟨k, hk, h, e⟩ e' =>
          absurd (hinj k M (by omega) (by omega) h hs (e.trans e')) (by omega),
          keyCount_eq_one hfM, ite_eq_left hs]
      · rw [ite_eq_right hs, Nat.add_zero]
        refine keyCount_congr fun j _ => ⟨fun ⟨k, hk, h, e⟩ => ⟨k, by omega, h, e⟩,
          fun ⟨k, hk, h, e⟩ => ⟨k, ?_, h, e⟩⟩
        by_cases hkM : k = M
        · exact absurd (hkM ▸ h) hs
        · omega

variable {Θ : Placement} {Φ : RawConstellation signature}

/-- **A member has at most one ray of the members' sign at each site.** -/
theorem placed_atMostOneRayPerSite (hΘ : PlacedApart Θ) (h : placed Θ Φ) :
    AtMostOneRayPerSite Φ (placedSign Θ) := by
  have hpre := placed_testSide hΘ h
  refine ⟨fun {ℓ k p k' p' t t'} hx hx' => hpre.uniq (ℓ := ℓ) (t := t) (t' := t')
    (by simpa using hx) (by simpa using hx')⟩

/-- **The representative of the block of the sites of a star.** -/
noncomputable def starRep (Φ : RawConstellation signature) (s : StableSite → Bool) (k : Nat) :
    StableSite :=
  Classical.epsilon fun r => Rep (starPartition Φ s) r ∧ HoldsSite Φ s k r

/-- **The blocks of a member's star partition are its stars**: each star holds a site of the
members' sign (`placed_holdsSite`), and two stars hold no site in common. -/
theorem blockCount_starPartition (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : placed Θ Φ)
    {M N : Nat} (hM : Φ.SupportBelow M) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) :
    blockCount N (starPartition Φ (placedSign Θ)) = starCount M Φ := by
  have hu := placed_atMostOneRayPerSite hΘ h
  have hP := isPart_starPartition hu
  have hl : Located (placedSites Θ) Φ := h.1.2
  -- each star has a representative, held by it
  have hrep : ∀ k, (Φ k).isSome → Rep (starPartition Φ (placedSign Θ)) (starRep Φ _ k) ∧
      HoldsSite Φ (placedSign Θ) k (starRep Φ _ k) := fun k hk => by
    obtain ⟨ℓ, hℓ⟩ := placed_holdsSite hΘ hne h hk
    obtain ⟨r, hr, hrr⟩ := exists_rep hP (starPartition_self hℓ)
    obtain ⟨k', h₁, h₂⟩ := hr
    obtain rfl := hu.star_eq hℓ h₁
    exact Classical.epsilon_spec (p := fun r => Rep (starPartition Φ _) r ∧ HoldsSite Φ _ k r)
      ⟨r, hrr, h₂⟩
  have hkey : ∀ k, k < M → (Φ k).isSome → (starRep Φ (placedSign Θ) k).key < N := fun k _ hk =>
    hN _ (hl.mem_of_starPartition (hrep k hk).1.1)
  have hinj : ∀ k k', k < M → k' < M → (Φ k).isSome → (Φ k').isSome →
      (starRep Φ (placedSign Θ) k).key = (starRep Φ (placedSign Θ) k').key → k = k' :=
    fun k k' _ _ hk hk' e => by
      have e' := StableSite.key_injective e
      exact hu.star_eq (hrep k hk).2 (e' ▸ (hrep k' hk').2)
  unfold starCount blockCount siteCount
  rw [keyCount_image hkey hinj]
  refine keyCount_congr fun j _ => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨k, hk, hs, e⟩ =>
    ⟨_, (hrep k hs).1, e⟩⟩
  obtain ⟨k, hk₁, -⟩ := hx.1
  have hs : (Φ k).isSome := by
    obtain ⟨p, t, hp⟩ := hk₁
    unfold RawConstellation.rayRef at hp
    split at hp
    · rename_i s hs; rw [hs]; rfl
    · cases hp
  refine ⟨k, hM k hs, hs, ?_⟩
  rw [← e]
  congr 1
  exact rep_unique hP (hrep k hs).1 hx ⟨k, (hrep k hs).2, hk₁⟩

end Stars

/-! ## The count -/

section Count

variable {Θ : Placement} {Φ : RawConstellation signature}

/-- **The leaves with no ray of the members' sign**, `d`. -/
noncomputable def missingCount (N : Nat) (Θ : Placement) (Φ : RawConstellation signature) : Nat :=
  siteCount N fun ℓ => placedSites Θ ℓ ∧ ¬ ∃ k, HoldsSite Φ (placedSign Θ) k ℓ

/-- **The count, for every member of a nonempty placement**: `m + d = k⊗ + 1`, with `m` the number
of stars, `d` the number of leaves with no ray of the members' sign, and `k⊗` the number of
tensors. In the partition form: the member's star partition is orthogonal to every union of witness
partitions of the duals (`placed_starPartition_orth`, with no admissibility); the incidence
multigraph is a tree, whose links are the `n - d` sites in both domains and whose vertices are the
`m` stars and the `n - k⊗` blocks of the witness partition (`tree_count`). -/
theorem member_count (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : placed Θ Φ) {M N : Nat}
    (hM : Φ.SupportBelow M) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) :
    starCount M Φ + missingCount N Θ Φ = placedTensors Θ + 1 := by
  obtain ⟨W, hW⟩ := exists_dualWitFamily Θ
  obtain ⟨pW, dW, cW⟩ := dualWitFamily_facts hW hΘ hN
  have hu := placed_atMostOneRayPerSite hΘ h
  have hP := isPart_starPartition hu
  have hl : Located (placedSites Θ) Φ := h.1.2
  have ht := placed_starPartition_orth hΘ hne hN h W hW
  have hdom : ∀ ℓ, Dom W (starPartition Φ (placedSign Θ)) ℓ → ℓ.key < N := fun ℓ hd =>
    hN ℓ (hd.elim (dW ℓ).mp hl.mem_of_starPartition)
  have hc := tree_count pW hP hdom ht
  rw [blockCount_starPartition hΘ hne h hM hN] at hc
  -- the links are the sites held by the member
  have e₁ : edgeCount N W (starPartition Φ (placedSign Θ)) =
      siteCount N fun ℓ => placedSites Θ ℓ ∧ ∃ k, HoldsSite Φ (placedSign Θ) k ℓ :=
    siteCount_congr fun ℓ _ => ⟨fun ⟨h₁, k, h₂, _⟩ => ⟨(dW ℓ).mp h₁, k, h₂⟩,
      fun ⟨h₁, k, h₂⟩ => ⟨(dW ℓ).mpr h₁, k, h₂, h₂⟩⟩
  have e₂ : siteCount N (placedSites Θ) =
      (siteCount N fun ℓ => placedSites Θ ℓ ∧ ∃ k, HoldsSite Φ (placedSign Θ) k ℓ) +
        missingCount N Θ Φ := by
    unfold missingCount
    rw [← siteCount_or fun ℓ h₁ h₂ => h₂.2 h₁.2]
    refine siteCount_congr fun ℓ _ => ⟨fun h => ?_, fun h => h.elim (·.1) (·.1)⟩
    by_cases e : ∃ k, HoldsSite Φ (placedSign Θ) k ℓ
    · exact .inl ⟨h, e⟩
    · exact .inr ⟨h, e⟩
  rw [siteCount_placedSites Θ hΘ hN] at e₂
  omega

/-- **An admissible arrow misses no leaf**: at each leaf it has the members' ray. -/
theorem missingCount_eq_zero (hΘ : PlacedApart Θ) (h : IsAdmissibleArrow Θ Φ) (N : Nat) :
    missingCount N Θ Φ = 0 := by
  refine siteCount_eq_zero fun ℓ _ ⟨⟨c, hc, hℓ⟩, hn⟩ => hn ?_
  have hsign := placedSign_eq_leafSign hΘ hc hℓ
  obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route c.1 c.2).mp hℓ
  obtain ⟨-, k, ⟨p, t, hk⟩, -⟩ :=
    leafCoverage_iff_starPartition.mp ((h.admissible c hc).complete π hπ)
  exact ⟨k, p, t, by rw [hsign]; exact hk⟩

/-- **The admissible case, `d = 0`**: an admissible arrow over a nonempty placement has exactly
`k⊗ + 1` stars. -/
theorem admissible_starCount (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : IsAdmissibleArrow Θ Φ)
    {M N : Nat} (hM : Φ.SupportBelow M) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) :
    starCount M Φ = placedTensors Θ + 1 := by
  have := member_count hΘ hne h.arrow.mem hM hN
  rw [missingCount_eq_zero hΘ h N] at this
  omega

end Count

end TranscendentalSyntax.MLL.LocalisedStellar
