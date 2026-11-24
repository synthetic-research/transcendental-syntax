import Experiments.LocalisedStellar.Placements
import Experiments.LocalisedStellar.SequentMembers

/-!
# The localised stellar model: signed sides

Unions of two test sides of opposite signs whose negative rays are all designated, in the localised
stellar model ((V0) in #58, C3). When their star partitions make a forest, such a union is acyclic,
whether or not the rays that meet at a site unify. The members and the tests of an apart placement
are such sides, and so are their unions at apart sites: this is the acyclicity step for a member
against a test, and for the members and tests of several placements put together. Like the rest of
the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as
printed; (c) stays the established reconstruction in the main library.

**What it proves.** A *signed side* `X` on the sites `S`, with designated signs `d` (`SignedSide`),
is a test side for the signs `!d` whose negative rays are all designated. So at each site `ℓ` at
most one ray of `X` has the designated sign `d ℓ`, and it unifies with none of `X`'s rays of the
opposite sign there; and the rays of the opposite sign, the *inert* ones, are positive, so at sites
where `d` is `−`. Inert rays are neither excluded nor bounded in number.
- *Closure.* A signed side depends on the designated signs at its sites only (`SignedSide.congr`),
  and two signed sides at apart sites, for one sign map, make one (`SignedSide.union`).
- *Members and tests.* A member of an apart placement is a signed side for the member signs
  (`placed_signedSide`), a test of it one for the test signs (`placedTests_signedSide`), that is, on
  the dual placement (`placedTests_signedSide_dual`, with the star partition of
  `starPartition_dualPlacement`).
- *On placements.* Two signed sides on the parts of an apart placement, for their signs, make one on
  it (`SignedSide.append`), whose star partition is the union of theirs
  (`SignedSide.starPartition_append`).
- *Acyclicity* (`SignedSide.dependencyAcyclic`). Let `A` and `B` be signed sides on the same sites
  with opposite designated signs `d` and `!d`, whose star partitions make a forest. Then `A ⊎ B` is
  acyclic. So is the union of two signed sides on dual placements
  (`SignedSide.dependencyAcyclic_of_dual`).
- *A member and a test side* (`placed_dependencyAcyclic_of_tree`). For a member `Φ` of an apart
  placement and a test side `B` for the placement's signs, with no negative ray where the member
  sign is `−`, a tree of the star partitions makes `Φ ⊎ B` acyclic. That hypothesis on negative rays
  is kept under unions (`no_negativeRay_disjointUnion`).

**The proof** (#58 issuecomment-7124715434, §4, for acyclicity without duality; the signed sides are
for the three-member trees of issuecomment-7130001595). Two inert rays never meet: at a site one of
the two opposite signs is negative, and a negative ray is designated. So the links of `A ⊎ B` are at
the pairs of designated rays at one site (`designated_links`), the union is weakly site-matched, and
the forest of the star partitions comes down to it (`WeakSiteMatched.dependencyAcyclic`).

**What is not claimed.** Connectivity, which needs the duality of the designated pairs, what
`SiteMatched` has and `WeakSiteMatched` does not (`placed_test_siteMatched` gives it for a member
and a test). Nor is the forest of the star partitions proved here: it is a hypothesis
(`LocalisedStellar.BlockDecomposition` proves one, for a member and the tests of two iterated pars,
and `LocalisedStellar.CutPartitions` and `LocalisedStellar.TwoCutTrees` one for a cut and for two
cuts, with tests of their contexts).

**The key bound.** As in `LocalisedStellar.StarPartitions`, the incidence constellation of two star
partitions puts the ray of a site `ℓ` at the position `ℓ.key`, below a bound `N`:
`SignedSide.dependencyAcyclic` and `placed_dependencyAcyclic_of_tree` ask `N` to bound the keys of
the sites.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the dependency graph of the library's ray-injective execution and its acyclicity
  (`DependencyAcyclic`), through the weakly site-matched unions of
  `LocalisedStellar.StarPartitions`.
- Item 2 [H4]: site rays and their links, through `designated_links`.
Items 4–9 enter only through the test sides and signs of `LocalisedStellar.SequentMembers`. Items 3
and 10 (the selection and the vehicles) are not used.

**Changes from the research proofs.** The statements are those of the probes, with these renamings:
`placed_signedSide` (the probe's `signedSide_member`), `placedTests_signedSide` (`signedSide_test`),
`SignedSide.dependencyAcyclic` (`signed_acyclic`) and `placed_dependencyAcyclic_of_tree`
(`dependencyAcyclic_of_tree`). The last is derived here from the third, where the probes prove both.
The signed sides on placements and their acyclicity on dual placements are new, for the cuts.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. No most general unifiers (`hMGU`) are used.

Statements of the research probes `Probe/SignedSides.lean` and `Probe/ReflectionAcyclicLeft.lean`
(its assembly at placement generality; its instance at a left bracketing is not promoted here), of
branch `research/c3-v0-formula-associativity`, unchanged. The weakly site-matched unions and the
designated links, of `Probe/WeakSiteMatched.lean`, are in `LocalisedStellar.StarPartitions`.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Tree Forest)

/-! ## Signed sides -/

section Signed

variable {X Y : RawConstellation signature} {S S₁ S₂ : StableSite → Prop} {d d' : StableSite → Bool}

/-- **A signed side**: a test side on `S` with the designated sign `d ℓ` at each site (so for the
signs `!d`), whose negative rays are all designated: `d ℓ = false` at their sites. -/
structure SignedSide (X : RawConstellation signature) (S : StableSite → Prop)
    (d : StableSite → Bool) : Prop where
  side : TestSide X S (fun ℓ => !d ℓ)
  negative : ∀ {ℓ : StableSite} {k p : Nat} {q : Term signature},
    X.rayRef k p = some (siteRay false ℓ q) → d ℓ = false

/-- **A signed side depends on the designated signs only at its sites.** -/
theorem SignedSide.congr (h : SignedSide X S d) (hd : ∀ ℓ, S ℓ → d' ℓ = d ℓ) :
    SignedSide X S d' :=
  ⟨h.side.congr fun ℓ hℓ => by
      show (!d' ℓ) = !d ℓ
      rw [hd ℓ hℓ],
    fun {ℓ _ _ _} hr => by
      rw [hd ℓ (h.side.loc.rayRef_siteRay hr).2]; exact h.negative hr⟩

/-- **Two signed sides on apart sites make one**, for one map of designated signs. -/
theorem SignedSide.union (h₁ : SignedSide X S₁ d) (h₂ : SignedSide Y S₂ d)
    (hdis : ∀ ℓ, S₁ ℓ → S₂ ℓ → False) (hS : ∀ ℓ, S₁ ℓ ∨ S₂ ℓ → S ℓ) :
    SignedSide (X.disjointUnion Y) S d :=
  ⟨TestSide.union h₁.side h₂.side hdis hS, fun {ℓ k p q} hr => by
    rw [RawConstellation.rayRef_disjointUnion] at hr
    split at hr
    · exact h₁.negative hr
    · exact h₂.negative hr⟩

/-- **A member of an apart placement is a signed side for the member signs.** -/
theorem placed_signedSide {Θ : Placement} (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : placed Θ Φ) : SignedSide Φ (placedSites Θ) (placedSign Θ) :=
  ⟨placed_testSide hΘ h, fun {ℓ k p q} hr => by
    cases hs : placedSign Θ ℓ with
    | false => rfl
    | true => exact (placed_no_negativeRay_of_placedSign hΘ h hs hr).elim⟩

/-- **A test of an apart placement is a signed side for the test signs.** -/
theorem placedTests_signedSide {Θ : Placement} (hΘ : PlacedApart Θ) {T : RawConstellation signature}
    (hT : placedTests Θ T) : SignedSide T (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  refine ⟨((placedTests_facts Θ hΘ hN hT).1).congr fun ℓ _ => ?_, fun {ℓ k p q} hr => ?_⟩
  · show (!(!placedSign Θ ℓ)) = placedSign Θ ℓ
    rw [Bool.not_not]
  · cases hs : placedSign Θ ℓ with
    | true => rfl
    | false => exact (placedTests_no_negativeRay Θ hΘ hT hs hr).elim

end Signed

/-! ## Signed sides on placements -/

section Placements

variable {X Y T : RawConstellation signature} {Θ Θ₁ Θ₂ : Placement}

/-- **Two signed sides on the parts of an apart placement make one on it**, for its signs. -/
theorem SignedSide.append (hap : PlacedApart (Θ₁ ++ Θ₂))
    (h₁ : SignedSide X (placedSites Θ₁) (placedSign Θ₁))
    (h₂ : SignedSide Y (placedSites Θ₂) (placedSign Θ₂)) :
    SignedSide (X.disjointUnion Y) (placedSites (Θ₁ ++ Θ₂)) (placedSign (Θ₁ ++ Θ₂)) :=
  (h₁.congr fun _ hℓ => placedSign_append_left hap hℓ).union
    (h₂.congr fun _ hℓ => placedSign_append_right hap hℓ) (placedSites_append_apart hap)
    fun _ h => by rw [placedSites_append]; exact h

/-- **The star partition of their union** is the union of theirs. -/
theorem SignedSide.starPartition_append (hap : PlacedApart (Θ₁ ++ Θ₂))
    (h₁ : SignedSide X (placedSites Θ₁) (placedSign Θ₁))
    (h₂ : SignedSide Y (placedSites Θ₂) (placedSign Θ₂)) :
    starPartition (X.disjointUnion Y) (placedSign (Θ₁ ++ Θ₂)) =
      SitePartition.union (starPartition X (placedSign Θ₁)) (starPartition Y (placedSign Θ₂)) := by
  rw [starPartition_disjointUnion,
    starPartition_congr h₁.side.loc fun _ hℓ => placedSign_append_left hap hℓ,
    starPartition_congr h₂.side.loc fun _ hℓ => placedSign_append_right hap hℓ]

/-- **A test of an apart placement is a signed side on the dual placement.** -/
theorem placedTests_signedSide_dual (hΘ : PlacedApart Θ) (hT : placedTests Θ T) :
    SignedSide T (placedSites (dualPlacement Θ)) (placedSign (dualPlacement Θ)) := by
  rw [placedSites_dualPlacement]
  exact (placedTests_signedSide hΘ hT).congr fun _ hℓ => placedSign_dualPlacement hΘ hℓ

/-- **Its star partition for the signs of the dual placement** is the one for the test signs. -/
theorem starPartition_dualPlacement (hΘ : PlacedApart Θ) (hT : placedTests Θ T) :
    starPartition T (placedSign (dualPlacement Θ)) = starPartition T fun ℓ => !placedSign Θ ℓ :=
  starPartition_congr (placedTests_located Θ hT) fun _ hℓ => placedSign_dualPlacement hΘ hℓ

end Placements

/-! ## Acyclicity -/

section Acyclic

variable {S : StableSite → Prop} {d : StableSite → Bool} {A B : RawConstellation signature}

/-- **Two signed sides with opposite designated signs and a forest of their star partitions have an
acyclic union.** Their links are at the pairs of designated rays at one site: two inert rays never
meet, since one of the two opposite signs there is negative, so designated. -/
theorem SignedSide.dependencyAcyclic {N : Nat} (hA : SignedSide A S d)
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

/-- **Two signed sides on dual placements, whose star partitions make a forest, have an acyclic
union.** The dual of the second placement is a part of the first, in any order (the count is checked
by `omega`). -/
theorem SignedSide.dependencyAcyclic_of_dual {Θ Θ' : Placement} (hΘ : PlacedApart Θ)
    (hΘ' : PlacedApart Θ') {N : Nat} (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
    (hA : SignedSide A (placedSites Θ) (placedSign Θ))
    (hB : SignedSide B (placedSites Θ') (placedSign Θ'))
    (hf : Forest N (starPartition A (placedSign Θ)) (starPartition B (placedSign Θ')))
    (h : ∀ c, (dualPlacement Θ').count c ≤ Θ.count c := by
      intro c
      simp only [dualPlacement_append, dualPlacement_cons, dualPlacement_nil,
        dualPlacement_dualPlacement, Formula.dual_dual, List.count_append, List.count_cons,
        List.count_nil]
      omega) : DependencyAcyclic (A.disjointUnion B) selectStable := by
  have hd : ∀ ℓ, placedSites Θ' ℓ → (!placedSign Θ ℓ) = placedSign Θ' ℓ := fun ℓ hℓ => by
    rw [(placedSign_of_dual hΘ hΘ' h hℓ).2, Bool.not_not]
  refine hA.dependencyAcyclic (N := N) ⟨⟨hB.side.loc.mono fun ℓ hℓ =>
      (placedSign_of_dual hΘ hΘ' h hℓ).1, ?_, ?_⟩, ?_⟩ hN ?_
  · exact (hB.congr hd).side.uniq
  · exact (hB.congr hd).side.free
  · exact (hB.congr hd).negative
  · rw [starPartition_congr hB.side.loc hd]
    exact hf

/-- **A member and a test side in sign normal form, whose star partitions make a tree, make an
acyclic union.** For a member `Φ` of an apart placement `Θ`, a test side `B` for the placement's
signs with no negative ray where the member sign is `−`, and a tree of the star partitions of `B`
(test signs) and `Φ` (member signs), `Φ ⊎ B` is acyclic. -/
theorem placed_dependencyAcyclic_of_tree {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ B : RawConstellation signature} (h : placed Θ Φ)
    (pB : TestSide B (placedSites Θ) (placedSign Θ))
    (hneg : ∀ {ℓ : StableSite} {k p : Nat} {q : Term signature}, placedSign Θ ℓ = false →
      B.rayRef k p = some (siteRay false ℓ q) → False)
    {N : Nat} (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
    (t : Tree N (starPartition B (fun ℓ => !placedSign Θ ℓ)) (starPartition Φ (placedSign Θ))) :
    DependencyAcyclic (Φ.disjointUnion B) selectStable := by
  have sB : SignedSide B (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) :=
    ⟨pB.congr fun ℓ _ => by
      show (!(!placedSign Θ ℓ)) = placedSign Θ ℓ
      rw [Bool.not_not],
    fun {ℓ k p q} hr => by
      cases hs : placedSign Θ ℓ with
      | true => rfl
      | false => exact (hneg hs hr).elim⟩
  exact (placed_signedSide hΘ h).dependencyAcyclic sB hN t.symm.forest

/-- **No negative ray at a site in a union where neither side has one there.** -/
theorem no_negativeRay_disjointUnion {ℓ : StableSite}
    (hA : ∀ {k p : Nat} {q : Term signature}, A.rayRef k p = some (siteRay false ℓ q) → False)
    (hB : ∀ {k p : Nat} {q : Term signature}, B.rayRef k p = some (siteRay false ℓ q) → False)
    {k p : Nat} {q : Term signature}
    (hq : (A.disjointUnion B).rayRef k p = some (siteRay false ℓ q)) : False := by
  rw [RawConstellation.rayRef_disjointUnion] at hq
  split at hq
  · exact hA hq
  · exact hB hq

end Acyclic

end TranscendentalSyntax.MLL.LocalisedStellar
