import Experiments.LocalisedStellar.SequentMembers
import Experiments.LocalisedStellar.UnionContraction

/-!
# The localised stellar model: the links of a cut

At a leaf of a cut formula where both members have their designated ray, the two rays are linked, in
the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**What it proves.** Let `Φ` be a member of `⊢ A, Γ` and `Ψ` one of `⊢ A^⊥, Δ`, at apart placements
with `A` and `A^⊥` at one address, and let `ℓ` be a leaf of `A` where `Φ` has its ray of the member
sign and `Ψ` has its own, of the opposite sign.
- The payloads unify (`cut_unifiable`).
- So the two rays are linked in `Φ ⊎ Ψ` (`cut_linkedRefs`).
A member has at most one ray of the member sign at each site (`placed_memberSign_unique`), and at
each leaf of `A` at least one of the two has its own (`coverage_cut`, `LocalisedStellar.Coverage`).
Where one of them misses a leaf, the ray of the other has no partner there. The contexts are
arbitrary, empty ones included, and nothing is asked of the one against the other.

**The proof.** By forcing at the leaf (`LocalisedStellar.SequentMembers`). At a leaf of `Xⱼ`, the
payload of `Ψ`'s negative ray unifies with the generator's `j·Y` (`placed_unifiable_index_negAtom`),
so `Xⱼ` admits it for tests, and the payload of `Φ`'s ray unifies with it
(`placed_unifiable_of_literalAt`). At a leaf of `Xⱼ^⊥` the two are exchanged.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 2 [H4]: the links of site rays (`dual_siteRay_iff`).
- Items 4–9 [H1–H4] only through the members of placements and the payloads that a leaf admits.
Items 1, 3 and 10 (the execution, the selection and the vehicles) are not used.

**Changes from the research proofs.** The probe proves the two statements under `hMGU`, through the
execution of `Ψ` against a test of `Δ` (its `residual_ray`, not promoted). Here nothing is executed,
and no `hMGU` is used; the statements are otherwise the probe's, with the apartness of the two
placements as the only hypotheses beside the members and the rays.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** That `Φ ⊎ Ψ` has no other link. Statements of the research probe `Probe/CutLinks.lean`
(branch `research/c3-v0-formula-associativity`, unchanged); #58 issuecomment-7129265830.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

section Links

variable {A : Formula} {w : SequentVertex} {Γ Δ : Placement}
  {Φ Ψ : RawConstellation signature} {ℓ : StableSite} {k p k' p' : Nat} {t t' : Term signature}

/-- **The designated payloads of a cut unify.** For a member `Φ` of `⊢ A, Γ` and a member `Ψ` of
`⊢ A^⊥, Δ`, with `A` and `A^⊥` at one address, at a site `ℓ` of `A` where `Φ` has its ray of the
member sign and `Ψ` has its own, the opposite one, the payloads unify. -/
theorem cut_unifiable (hapΓ : PlacedApart ((A, w) :: Γ)) (hapΔ : PlacedApart ((A.dual, w) :: Δ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) (hℓ : formulaSites A w ℓ)
    (h₁ : Φ.rayRef k p = some (siteRay (leafSign A w ℓ) ℓ t))
    (h₂ : Ψ.rayRef k' p' = some (siteRay (!leafSign A w ℓ) ℓ t')) : Unifiable t t' := by
  have pt : PlainTerm t := (hΦ.1.2.rayRef_siteRay h₁).1
  have pt' : PlainTerm t' := (hΨ.1.2.rayRef_siteRay h₂).1
  obtain ⟨L, v, hl⟩ := exists_literalAt A w ℓ hℓ
  have hl' := literalAt_dual hl
  have hv := eq_address_of_literalAt hl
  have s₁ : placedSign ((A, w) :: Γ) ℓ = leafSign A w ℓ :=
    placedSign_eq_leafSign hapΓ (c := (A, w)) List.mem_cons_self hℓ
  have s₂ : placedSign ((A.dual, w) :: Δ) ℓ = !leafSign A w ℓ := by
    rw [placedSign_eq_leafSign hapΔ (c := (A.dual, w)) List.mem_cons_self
      (by rw [formulaSites_dual]; exact hℓ), leafSign_dual A w hℓ]
  have hL : leafSign A w ℓ = literalSign L :=
    eq_literalSign_of_literalAt (hasLeafSigns_of_agree _ A w fun _ _ => rfl) hl
  rcases atom_or_negAtom_of_literalAt hl with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- a leaf of `Xⱼ`: forcing types the payload of `Ψ`, at a leaf of `Xⱼ^⊥`, then that of `Φ`
    have hu : Unifiable (dot (indexTerm j) X) t' :=
      placed_unifiable_index_negAtom hapΔ hΨ List.mem_cons_self hl' (by rw [hL] at h₂; exact h₂)
    exact (placed_unifiable_of_literalAt hapΓ hΦ List.mem_cons_self hl pt'
      (show tests (.atom j) v (oneRay false ℓ t') by rw [hv]; exact oneRay_test pt' hu.symm)
      (by rw [s₁]; exact h₁)).symm
  · -- a leaf of `Xⱼ^⊥`: the same, with the two exchanged
    have hu : Unifiable (dot (indexTerm j) X) t :=
      placed_unifiable_index_negAtom hapΓ hΦ List.mem_cons_self hl (by rw [hL] at h₁; exact h₁)
    exact placed_unifiable_of_literalAt hapΔ hΨ List.mem_cons_self hl' pt
      (show tests (.atom j) v (oneRay false ℓ t) by rw [hv]; exact oneRay_test pt hu.symm)
      (by rw [s₂]; exact h₂)

/-- **The designated pairs of a cut are its links**, as references of `Φ ⊎ Ψ` (`Φ` at the even
indices, `Ψ` at the odd ones). -/
theorem cut_linkedRefs (hapΓ : PlacedApart ((A, w) :: Γ)) (hapΔ : PlacedApart ((A.dual, w) :: Δ))
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) (hℓ : formulaSites A w ℓ)
    (h₁ : Φ.rayRef k p = some (siteRay (leafSign A w ℓ) ℓ t))
    (h₂ : Ψ.rayRef k' p' = some (siteRay (!leafSign A w ℓ) ℓ t')) :
    (Φ.disjointUnion Ψ).LinkedRefs selectStable (2 * k, p) (2 * k' + 1, p') :=
  ⟨_, _, by rw [rayRef_disjointUnion_even]; exact h₁, by rw [rayRef_union_odd]; exact h₂,
    (dual_siteRay_iff (hΦ.1.2.rayRef_siteRay h₁).1 (hΨ.1.2.rayRef_siteRay h₂).1).mpr
      ⟨(Bool.not_not _).symm, rfl, cut_unifiable hapΓ hapΔ hΦ hΨ hℓ h₁ h₂⟩⟩

end Links

end TranscendentalSyntax.MLL.LocalisedStellar
