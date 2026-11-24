import Probe.CutAcyclic

/-!
# Probe (research only, #58 C3): two-sided unions with a common sign map

Support for the three-member tree (stage T3, branch `research/c3-v0-formula-associativity`).
The constellation half of FC1's argument, generalised: a **signed side** is a test side whose
designated sign at a site is `d`, and every negative ray of which is at a site of negative
designated sign (`SignedSide`). For a member of a placement, `d` is its member sign; for a test, the
test sign `!placedSign` (`signedSide_member`, `signedSide_test`).

- Signed sides are closed under disjoint union with a common sign map on apart sites
  (`SignedSide.union`), and under equal signs on the sites (`SignedSide.congr`).
- **Acyclicity** (`signed_acyclic`): two signed sides with opposite designated signs, and a forest
  of their star partitions, have an acyclic union: the links are the designated pairs, since two
  inert rays cannot meet (one of the two opposite signs is negative, so designated), and the
  links lie in the forest (`WeakSiteMatched.dependencyAcyclic`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged. No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open SitePartition (Forest)
open ProbeFormulaAssociativity (placedTests_no_negativeRay placed_no_negativeRay_of_placedSign
  placed_testSide WeakSiteMatched designated_links)

section Signed

variable {X Y : RawConstellation signature} {S S₁ S₂ : StableSite → Prop} {d d' : StableSite → Bool}

/-- **A signed side**: a test side on `S` with designated sign `d ℓ` at each site (so its test
signs are `!d`), whose negative rays are all designated: `d ℓ = false` at their sites. -/
structure SignedSide (X : RawConstellation signature) (S : StableSite → Prop)
    (d : StableSite → Bool) : Prop where
  side : TestSide X S (fun ℓ => !d ℓ)
  negative : ∀ {ℓ : StableSite} {k p : Nat} {q : Term signature},
    X.rayRef k p = some (siteRay false ℓ q) → d ℓ = false

theorem SignedSide.congr (h : SignedSide X S d) (hd : ∀ ℓ, S ℓ → d' ℓ = d ℓ) :
    SignedSide X S d' :=
  ⟨h.side.congr fun ℓ hℓ => by
      show (!d' ℓ) = !d ℓ
      rw [hd ℓ hℓ],
    fun {ℓ _ _ _} hr => by
      rw [hd ℓ (h.side.loc.rayRef_siteRay hr).2]; exact h.negative hr⟩

theorem SignedSide.union (h₁ : SignedSide X S₁ d) (h₂ : SignedSide Y S₂ d)
    (hdis : ∀ ℓ, S₁ ℓ → S₂ ℓ → False) (hS : ∀ ℓ, S₁ ℓ ∨ S₂ ℓ → S ℓ) :
    SignedSide (X.disjointUnion Y) S d :=
  ⟨TestSide.union h₁.side h₂.side hdis hS, fun {ℓ k p q} hr => by
    rw [RawConstellation.rayRef_disjointUnion] at hr
    split at hr
    · exact h₁.negative hr
    · exact h₂.negative hr⟩

/-- **A member of an apart placement is a signed side for its member signs.** -/
theorem signedSide_member {Θ : Placement} (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : placed Θ Φ) : SignedSide Φ (placedSites Θ) (placedSign Θ) :=
  ⟨placed_testSide hΘ h, fun {ℓ k p q} hr => by
    cases hs : placedSign Θ ℓ with
    | false => rfl
    | true => exact (placed_no_negativeRay_of_placedSign hΘ h hs hr).elim⟩

/-- **A test of an apart placement is a signed side for the test signs.** -/
theorem signedSide_test {Θ : Placement} (hΘ : PlacedApart Θ) {T : RawConstellation signature}
    (hT : placedTests Θ T) : SignedSide T (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  refine ⟨((placedTests_facts Θ hΘ hN hT).1).congr fun ℓ _ => ?_, fun {ℓ k p q} hr => ?_⟩
  · show (!(!placedSign Θ ℓ)) = placedSign Θ ℓ
    rw [Bool.not_not]
  · cases hs : placedSign Θ ℓ with
    | true => rfl
    | false => exact (placedTests_no_negativeRay Θ hΘ hT hs hr).elim

/-- **Two signed sides with opposite designated signs and a forest of their star partitions have an
acyclic union.** Their links are the designated pairs at common sites (inert rays never meet: one of
the two is negative). -/
theorem signed_acyclic {A B : RawConstellation signature} {N : Nat} (hA : SignedSide A S d)
    (hB : SignedSide B S (fun ℓ => !d ℓ)) (hN : ∀ ℓ, S ℓ → ℓ.key < N)
    (hf : Forest N (starPartition A d) (starPartition B (fun ℓ => !d ℓ))) :
    DependencyAcyclic (A.disjointUnion B) selectStable := by
  have pA : TestSide A S (fun ℓ => !d ℓ) := hA.side
  have pB : TestSide B S d := hB.side.congr fun ℓ _ => by
    show d ℓ = !(!d ℓ)
    rw [Bool.not_not]
  have hw : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t s : Term signature},
      B.rayRef k p = some (siteRay (d ℓ) ℓ t) →
        A.rayRef k' p' = some (siteRay (!d ℓ) ℓ s) → False := by
    intro ℓ k p k' p' t s hrB hrA
    cases hd : d ℓ with
    | true =>
      rw [hd] at hrA
      have h := hA.negative hrA
      rw [hd] at h
      cases h
    | false =>
      rw [hd] at hrB
      have h := hB.negative hrB
      rw [hd] at h
      cases h
  have H : WeakSiteMatched A B d (fun ℓ => !d ℓ) N :=
    { uniqueA := ⟨fun h h' => pA.uniq (by rw [Bool.not_not]; exact h)
        (by rw [Bool.not_not]; exact h')⟩
      uniqueB := ⟨pB.uniq⟩
      links := fun hl => designated_links pA pB hw hl
      keyA := fun ⟨_, _, h⟩ => hN _ (pA.loc.rayRef_siteRay h).2
      keyB := fun ⟨_, _, h⟩ => hN _ (pB.loc.rayRef_siteRay h).2 }
  exact H.dependencyAcyclic hf

end Signed

end TranscendentalSyntax.MLL.ProbeFrozenCut
