import Experiments.LocalisedStellar.StarPartitions

/-!
# Probe (research only, #58 C3): site matching without duality

Stage G2 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`). The
library's `SiteMatched A B sA sB N` asks, besides the shape of the links, that every pair of a
ray of `A` of sign `sA ℓ` and a ray of `B` of sign `sB ℓ` at one site be dual (its field `dual`).
Its acyclicity, `SiteMatched.dependencyAcyclic`, does not use that field: a forest of the two star
partitions comes down to `A ⊎ B` through the shape of the links alone. For a member `Φ` of a
sequent against a member `u` of a closure (`T₂₃`), duality is not known, so the shape is kept
apart here.

- `WeakSiteMatched A B sA sB N`: the fields `uniqueA`, `uniqueB`, `links`, `keyA` and `keyB` of
  `SiteMatched`, without `dual`; a site-matched union is weakly site-matched
  (`weakSiteMatched_of_siteMatched`).
- `WeakSiteMatched.dependencyAcyclic`: if `G(P_A, P_B)` is a forest, `A ⊎ B` is acyclic. The proof is
  the library's `SiteMatched.dependencyAcyclic`, copied: the links of `A ⊎ B` are relabelled into the
  incidence constellation of the partitions (`SitePartition.acyclic_map`).
- `designated_links`: the links of `A ⊎ B` have the site-matched shape when `A` is a test side for
  the signs `!σ`, `B` one for `σ`, and a ray of `B` of sign `σ ℓ` never meets a ray of `A` of sign
  `!σ ℓ` at one site. Inert rays of either side (of `A` of sign `!σ ℓ`, of `B` of sign `σ ℓ`) are
  allowed: only their meeting is excluded.

Scope: the localised stellar model's star partitions and the main library's partition module,
unchanged. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open SitePartition (Forest incidence blockIndex acyclic_map incidence_left incidence_right
  dual_site_stable)

/-! ## Weak site matching -/

section Weak

/-- **A weakly site-matched union `A ⊎ B`**: `A` has at most one ray of sign `sA ℓ` at each site,
`B` one of sign `sB ℓ`, the links are such pairs at one site, and their keys are below `N`.
`SiteMatched` without its field `dual`. -/
structure WeakSiteMatched (A B : RawConstellation signature) (sA sB : StableSite → Bool)
    (N : Nat) : Prop where
  uniqueA : AtMostOneRayPerSite A sA
  uniqueB : AtMostOneRayPerSite B sB
  links : ∀ {a b : Nat × Nat}, (A.disjointUnion B).LinkedRefs selectStable a b →
    ∃ ℓ k p k' p' t t', A.rayRef k p = some (siteRay (sA ℓ) ℓ t) ∧
      B.rayRef k' p' = some (siteRay (sB ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p)))
  keyA : ∀ {k : Nat} {ℓ : StableSite}, HoldsSite A sA k ℓ → ℓ.key < N
  keyB : ∀ {k : Nat} {ℓ : StableSite}, HoldsSite B sB k ℓ → ℓ.key < N

variable {A B : RawConstellation signature} {sA sB : StableSite → Bool} {N : Nat}

/-- **A site-matched union is weakly site-matched.** -/
theorem weakSiteMatched_of_siteMatched (H : SiteMatched A B sA sB N) :
    WeakSiteMatched A B sA sB N :=
  ⟨H.uniqueA, H.uniqueB, H.links, H.keyA, H.keyB⟩

/-- **A ray of `A ⊎ B` with a partner** is a ray of `A` of sign `sA ℓ`, or of `B` of sign `sB ℓ`
(`SiteMatched.side_of_dual`, which uses only the links). -/
theorem WeakSiteMatched.side_of_dual (H : WeakSiteMatched A B sA sB N) {a a₀ : Nat × Nat}
    {v v₀ : Term signature} (ha : (A.disjointUnion B).rayRef a.1 a.2 = some v)
    (ha₀ : (A.disjointUnion B).rayRef a₀.1 a₀.2 = some v₀) (hd : Dual selectStable v v₀) :
    ∃ ℓ, (∃ k p t, A.rayRef k p = some (siteRay (sA ℓ) ℓ t) ∧ a = (2 * k, p)) ∨
      (∃ k p t, B.rayRef k p = some (siteRay (sB ℓ) ℓ t) ∧ a = (2 * k + 1, p)) := by
  obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, H'⟩ := H.links ⟨v, v₀, ha, ha₀, hd⟩
  rcases H' with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨ℓ, .inl ⟨k, p, t, hA, rfl⟩⟩
  · exact ⟨ℓ, .inr ⟨k', p', t', hB, rfl⟩⟩

/-- **G2: acyclicity comes down from the partitions, without duality**: if `G(P_A, P_B)` is a
forest, so is `A ⊎ B`. The library's `SiteMatched.dependencyAcyclic`, copied: it uses only the
uniqueness, the links and the key bound. -/
theorem WeakSiteMatched.dependencyAcyclic (H : WeakSiteMatched A B sA sB N)
    (hf : Forest N (starPartition A sA) (starPartition B sB)) :
    DependencyAcyclic (A.disjointUnion B) selectStable := by
  let f : Nat × Nat → Nat × Nat := fun a =>
    (if a.1 % 2 = 0 then 2 * blockIndex (starPartition A sA) (heldSite A sA (a.1 / 2))
      else 2 * blockIndex (starPartition B sB) (heldSite B sB (a.1 / 2)) + 1,
      (siteAt (A.disjointUnion B) a.1 a.2).key)
  have fA : ∀ {ℓ k p t}, A.rayRef k p = some (siteRay (sA ℓ) ℓ t) →
      f (2 * k, p) = (2 * blockIndex (starPartition A sA) ℓ, ℓ.key) := fun {ℓ k p t} h => by
    have hΦ : (A.disjointUnion B).rayRef (2 * k) p = some (siteRay (sA ℓ) ℓ t) :=
      ProofStructure.rayRef_even h
    simp only [f, show 2 * k % 2 = 0 by omega, ↓reduceIte, show 2 * k / 2 = k by omega,
      siteAt_eq hΦ, blockIndex_heldSite H.uniqueA ⟨p, t, h⟩]
  have fB : ∀ {ℓ k p t}, B.rayRef k p = some (siteRay (sB ℓ) ℓ t) →
      f (2 * k + 1, p) = (2 * blockIndex (starPartition B sB) ℓ + 1, ℓ.key) :=
    fun {ℓ k p t} h => by
      have hΦ : (A.disjointUnion B).rayRef (2 * k + 1) p = some (siteRay (sB ℓ) ℓ t) :=
        rayRef_odd h
      simp only [f, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * k + 1) / 2 = k by omega, siteAt_eq hΦ, blockIndex_heldSite H.uniqueB ⟨p, t, h⟩]
  refine acyclic_map (R' := incidence N (starPartition A sA) (starPartition B sB)) f ?_ ?_ ?_ hf
  · intro a b v w ha hb hd
    obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, H'⟩ := H.links ⟨v, w, ha, hb, hd⟩
    have hlA : starPartition A sA ℓ ℓ := starPartition_self ⟨p, t, hA⟩
    have hlB : starPartition B sB ℓ ℓ := starPartition_self ⟨p', t', hB⟩
    have hN := H.keyA ⟨p, t, hA⟩
    rcases H' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [fA hA, fB hB]
      exact ⟨_, _, incidence_left hlA hN, incidence_right hlB hN, dual_site_stable ℓ⟩
    · rw [fB hB, fA hA]
      exact ⟨_, _, incidence_right hlB hN, incidence_left hlA hN, (dual_site_stable ℓ).symm⟩
  · intro a b h
    simp only [f, h]
  · intro a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' e
    obtain ⟨ℓ, ⟨k, p, t, hA, rfl⟩ | ⟨k, p, t, hB, rfl⟩⟩ := H.side_of_dual ha ha₀ hd <;>
      obtain ⟨ℓ', ⟨k', p', t', hA', rfl⟩ | ⟨k', p', t', hB', rfl⟩⟩ := H.side_of_dual hb hb₀ hd'
    · rw [fA hA, fA hA'] at e
      obtain rfl : ℓ = ℓ' := StableSite.key_injective (congrArg Prod.snd e)
      have := H.uniqueA.eq hA hA'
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
      have := H.uniqueB.eq hB hB'
      simp only [Prod.mk.injEq] at this ⊢
      omega

end Weak

/-! ## The designated links of two test sides -/

section Designated

variable {S : StableSite → Prop} {σ : StableSite → Bool} {A B : RawConstellation signature}

/-- **The links of `A ⊎ B` are the designated pairs** when `A` is a test side for `!σ`, `B` one for
`σ`, and a ray of `B` of sign `σ ℓ` never meets a ray of `A` of sign `!σ ℓ` at one site: every link
joins `A`'s ray of sign `σ ℓ` and `B`'s ray of sign `!σ ℓ` at one site `ℓ`. No link is inside `A`
or inside `B` (`TestSide.free`). -/
theorem designated_links (pA : TestSide A S (fun ℓ => !σ ℓ)) (pB : TestSide B S σ)
    (hw : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t s : Term signature},
      B.rayRef k p = some (siteRay (σ ℓ) ℓ t) → A.rayRef k' p' = some (siteRay (!σ ℓ) ℓ s) →
        False)
    {a b : Nat × Nat} (hl : (A.disjointUnion B).LinkedRefs selectStable a b) :
    ∃ ℓ k p k' p' t t', A.rayRef k p = some (siteRay (σ ℓ) ℓ t) ∧
      B.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p))) := by
  have hU : Located S (A.disjointUnion B) := fun n q x hx => by
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · exact pA.loc _ _ _ hx
    · exact pB.loc _ _ _ hx
  obtain ⟨x, y, hx, hy, hd⟩ := hl
  obtain ⟨c, ℓ, t₁, t₂, -, -, -, -, rfl, rfl, hu⟩ := dual_located (hU _ _ _ hx) (hU _ _ _ hy) hd
  have Afree : ∀ {k p k' p' : Nat} {t s : Term signature},
      A.rayRef k p = some (siteRay (σ ℓ) ℓ t) →
        A.rayRef k' p' = some (siteRay (!σ ℓ) ℓ s) → ¬ Unifiable t s :=
    fun h1 h2 => pA.free (by rw [Bool.not_not]; exact h1) h2
  have hc : c = σ ℓ ∨ c = !σ ℓ := by
    cases c <;> cases σ ℓ <;> simp
  rw [RawConstellation.rayRef_disjointUnion] at hx hy
  split at hx <;> split at hy <;> rcases hc with rfl | rfl
  · exact (Afree hx hy hu).elim
  · rw [Bool.not_not] at hy
    exact (Afree hy hx hu.symm).elim
  · exact ⟨ℓ, _, _, _, _, _, _, hx, hy, .inl ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · rw [Bool.not_not] at hy
    exact (hw hy hx).elim
  · exact (hw hx hy).elim
  · rw [Bool.not_not] at hy
    exact ⟨ℓ, _, _, _, _, _, _, hy, hx, .inr ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · exact (pB.free hy hx hu.symm).elim
  · rw [Bool.not_not] at hy
    exact (pB.free hx hy hu).elim

end Designated

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
