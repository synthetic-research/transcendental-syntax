import Experiments.CaseTyped.ProductCopyLaw

/-!
# R_c⁺: the copy law on the nose and up to erasure (VDT's R1 and R2)

(Module docstring: to be completed.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Terms, rays and stars -/

/-- **A coloured site ray is one ray up to site only with itself** (support; ledger S0.interface):
`~ps` forgets the sites of plain rays only. -/
theorem eq_of_sameRayUpToSite_siteRay {c : Bool} {ℓ : StableSite} {w x : Term signature}
    (h : LocalisedStellar.SameRayUpToSite (LocalisedStellar.siteRay c ℓ w) x) :
    x = LocalisedStellar.siteRay c ℓ w := by
  rcases h with h | ⟨ℓ₁, ℓ₂, u, hu, h₁, -⟩
  · exact h.symm
  · exact absurd (h₁ ▸ LocalisedStellar.plainTerm_unaryApp hu) LocalisedStellar.siteRay_not_plain

/-- **Two stars of one shape whose rays are all site rays, with payloads matched by a permutation of
the variables, are variants** (support; ledger S0.pres): the rays matched by their signed site. -/
theorem variant_of_starShape_sites {i : StableSite} {os : List StableSite}
    {s s' : RawStar signature} (h : StarShape i os s) (h' : StarShape i os s')
    (hsite : ∀ j, IsSiteRayPos s j) (hsite' : ∀ j, IsSiteRayPos s' j) (ν : VariablePermutation)
    (hpay : ∀ j j' c ℓ w w', s.2 j = LocalisedStellar.siteRay c ℓ w →
      s'.2 j' = LocalisedStellar.siteRay c ℓ w' → Term.rename ν.forward w = w') :
    s.Variant s' := by
  obtain ⟨e, he⟩ := h.evenProfiles h'
  refine ⟨⟨fun j => (e.forward ⟨j, hsite j⟩).1, fun j' => (e.backward ⟨j', hsite' j'⟩).1,
    fun j => ?_, fun j' => ?_⟩, ν, fun j => ?_⟩
  · show (e.backward ⟨(e.forward ⟨j, hsite j⟩).1, hsite' _⟩).1 = j
    rw [show (⟨(e.forward ⟨j, hsite j⟩).1, hsite' _⟩ : {p // IsSiteRayPos s' p}) =
      e.forward ⟨j, hsite j⟩ from rfl, e.leftInv]
  · show (e.forward ⟨(e.backward ⟨j', hsite' j'⟩).1, hsite _⟩).1 = j'
    rw [show (⟨(e.backward ⟨j', hsite' j'⟩).1, hsite _⟩ : {p // IsSiteRayPos s p}) =
      e.backward ⟨j', hsite' j'⟩ from rfl, e.rightInv]
  · obtain ⟨c, ℓ, w, hw⟩ := hsite j
    obtain ⟨w', hw'⟩ := (he ⟨j, hsite j⟩ c ℓ).mp ⟨w, hw⟩
    show Term.rename ν.forward (s.2 j) = s'.2 (e.forward ⟨j, hsite j⟩).1
    rw [hw, hw', LocalisedStellar.rename_siteRay, hpay _ _ c ℓ w w' hw hw']

/-- **Matched rays of `~ps` carry renamed payloads at each signed site** (support; ledger
S0.interface): a ray `±ℓ(w)` of the first star is matched to the second star's ray at `(±, ℓ)`, whose
payload is `w` renamed. -/
theorem payload_of_sameRayUpToSite {i : StableSite} {os : List StableSite}
    {s s' : RawStar signature} (h' : StarShape i os s') {π : Fin s.1 → Fin s'.1} {ν : Nat → Nat}
    (hπ : ∀ j, LocalisedStellar.SameRayUpToSite (Term.rename ν (s.2 j)) (s'.2 (π j)))
    {j : Fin s.1} {c : Bool} {ℓ : StableSite} {w : Term signature}
    (hj : s.2 j = LocalisedStellar.siteRay c ℓ w) {j' : Fin s'.1} {w' : Term signature}
    (hj' : s'.2 j' = LocalisedStellar.siteRay c ℓ w') : w' = Term.rename ν w := by
  have h1 := hπ j
  rw [hj, LocalisedStellar.rename_siteRay] at h1
  have h2 := eq_of_sameRayUpToSite_siteRay h1
  rw [h'.uniq h2 hj'] at h2
  exact (LocalisedStellar.siteRay_inj (hj'.symm.trans h2)).2.2

end TranscendentalSyntax.MLL.CaseTyped
