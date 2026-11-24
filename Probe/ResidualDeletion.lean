import Probe.AtomIdentities
import Probe.AdmissibleCategory
import Probe.SequentHoldsSite
import Probe.CutDerivationExamples

/-!
# Probe (research only, #58 C3): what deleting rays or stars can and cannot do (R0, R1)

First steps of the comparative study of residual policies and identity. The reference is the
current model: the wired cut freezes what is left at the interface. A *residual policy* changes
what happens to it: here, deleting rays or stars, and the question is whether that restores the
identity law for the members that are not admissible.

**R0, the obstruction** (`wrongSign_output_not_restored`, `wrongSign_input_not_restored`). Let
`f : A → B` be a morphism with a ray of the wrong sign (the tests') at a leaf of its output `B`,
which is one way of failing `AdmissibleAt` (its field `rightSigns`). Compose it with the canonical
identity of `B`. Then no constellation whose active site rays are among the composite's
(`SiteRaysAmong`) is `PlainSiteEquivalent` to `f` moved to the far end of the identity. The reason is
the invariance of the external profile: at the far end, the composite has exactly the rays of the
identity (`admissibleAt_output`), which has none of the wrong sign; deleting can only remove rays.
This covers every postprocessing of the composite that deletes rays, stars or components, in any
order (`RaysAmong`, `raysAmong_keepStars`, `raysAmong_keepRays`). The same holds at the input.

**R1 (b), the other kind of failure** (`missingLeaf_output_not_restored`,
`missingLeaf_input_not_restored`). If `f` misses a leaf of `B` (no designated ray there), anything
that keeps the composite's active rays at the far end is not `f` moved there: the identity's ray at
that leaf remains. Deleting the frozen rays, which are plain, keeps every active ray
(`hasSiteRay_keepRays_notPlain`).

**R1 (a), deleting stars breaks closure** (`starDeletion_not_closed`). Write the policies as
operations on the contracted constellation at the cut sites, in place of freezing (`policyCut`;
with `freeze` it is the reference frozen cut). `[+ℓ(X)]`, a member of `⊢ Xᵢ` at `w`, cut at `w` with
`∅`, a member of `⊢ Xᵢ^⊥`, leaves one star whose only ray is at the cut. Freezing it gives a member
of the empty sequent. Deleting the stars with a ray at the cut (`dropStarsAt`) leaves the empty
constellation, which has no class, so it is not a member of the empty sequent.

**R1 (b), deleting rays passes that case** (`rayDeletion_empty_sequent`). Deleting only the rays at
the cut (`dropRaysAt`), and keeping the stars, leaves one star with no rays, which has one class:
a member of the empty sequent. At a single cut, it has exactly the active site rays of the frozen
cut (`hasSiteRay_dropRaysAt`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; the wired cut of
`Probe/WiredAssoc.lean` and the frozen cut of `Probe/FrozenCutCoherence.lean`. `hMGU` appears where
an execution does. MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeResidual

open SourceStellar LocalisedStellar ProbeFrozenCut
open LocalisedStellar.CutWiring (litNeg etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open LocalisedStellar.BlockFacts (placedSites_singleton)

/-! ## Rays among the rays of another constellation -/

section Among

variable {Φ Φ' Φ'' : RawConstellation signature}

/-- **The active site rays of `Φ'` are among those of `Φ`**, sign and site. -/
def SiteRaysAmong (Φ' Φ : RawConstellation signature) : Prop :=
  ∀ (s : Bool) (ℓ : StableSite), HasSiteRay Φ' s ℓ → HasSiteRay Φ s ℓ

/-- **Every ray of `Φ'` is a ray of `Φ`**, the same term, at any star and position. Any result of
deleting rays, stars or whole components of `Φ`, in any order and with any reindexing, is so. -/
def RaysAmong (Φ' Φ : RawConstellation signature) : Prop :=
  ∀ (k p : Nat) (x : Term signature), Φ'.rayRef k p = some x → ∃ k' p', Φ.rayRef k' p' = some x

theorem RaysAmong.refl (Φ : RawConstellation signature) : RaysAmong Φ Φ :=
  fun k p _ h => ⟨k, p, h⟩

theorem RaysAmong.trans (h : RaysAmong Φ'' Φ') (h' : RaysAmong Φ' Φ) : RaysAmong Φ'' Φ :=
  fun k p x hx =>
    let ⟨k', p', hx'⟩ := h k p x hx
    h' k' p' x hx'

theorem RaysAmong.siteRaysAmong (h : RaysAmong Φ' Φ) : SiteRaysAmong Φ' Φ :=
  fun _ _ ⟨k, p, t, hx⟩ =>
    let ⟨k', p', hx'⟩ := h k p _ hx
    ⟨k', p', t, hx'⟩

open Classical in
/-- **Keeping the stars that satisfy `K`**, at their indices, and deleting the others: this deletes
stars, or whole components. -/
noncomputable def keepStars (K : Nat → RawStar signature → Prop) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  fun k => match Φ k with
    | some s => if K k s then some s else none
    | none => none

open Classical in
/-- **Keeping the rays that satisfy `P`** in every star, and deleting the others. Every star is
kept, possibly with no ray. -/
noncomputable def keepRays (P : Term signature → Prop) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  fun k => (Φ k).map fun s => listStar ((List.ofFn s.2).filter fun t => decide (P t))

/-- **Deleting stars keeps rays among the old ones.** -/
theorem raysAmong_keepStars (K : Nat → RawStar signature → Prop) (Φ : RawConstellation signature) :
    RaysAmong (keepStars K Φ) Φ := by
  intro k p x hx
  refine ⟨k, p, ?_⟩
  unfold RawConstellation.rayRef keepStars at hx
  unfold RawConstellation.rayRef
  cases hk : Φ k with
  | none => simp [hk] at hx
  | some s =>
      simp only [hk] at hx
      by_cases hK : K k s
      · simpa [hK] using hx
      · simp [hK] at hx

/-- **A ray by reference, at a star that is there.** -/
theorem rayRef_of_some {Φ : RawConstellation signature} {k : Nat} {s : RawStar signature}
    (hk : Φ k = some s) (p : Nat) :
    Φ.rayRef k p = if h : p < s.1 then some (s.2 ⟨p, h⟩) else none := by
  unfold RawConstellation.rayRef
  rw [hk]

/-- **The rays of a star after keeping some of them.** -/
theorem rayRef_keepRays {P : Term signature → Prop} {Φ : RawConstellation signature} {k p : Nat}
    {x : Term signature} (hx : (keepRays P Φ).rayRef k p = some x) :
    P x ∧ ∃ q, Φ.rayRef k q = some x := by
  classical
  cases hk : Φ k with
  | none =>
      unfold RawConstellation.rayRef keepRays at hx
      rw [hk] at hx
      cases hx
  | some s =>
      have hk' : keepRays P Φ k =
          some (listStar ((List.ofFn s.2).filter fun t => decide (P t))) := by
        unfold keepRays
        rw [hk]
        rfl
      rw [rayRef_of_some hk'] at hx
      split at hx
      · rename_i hp
        obtain rfl := Option.some.inj hx
        have hmem := List.getElem_mem (l := (List.ofFn s.2).filter fun t => decide (P t)) hp
        obtain ⟨hmem', hP⟩ := List.mem_filter.mp hmem
        obtain ⟨q, hq⟩ := List.mem_ofFn.mp hmem'
        refine ⟨of_decide_eq_true hP, q.val, ?_⟩
        rw [rayRef_of_some hk, dite_eq_left q.isLt]
        exact congrArg some hq
      · cases hx

/-- **Deleting rays keeps rays among the old ones.** -/
theorem raysAmong_keepRays (P : Term signature → Prop) (Φ : RawConstellation signature) :
    RaysAmong (keepRays P Φ) Φ := fun _ _ _ hx =>
  let ⟨_, q, hq⟩ := rayRef_keepRays hx
  ⟨_, q, hq⟩

/-- **The rays that are kept are all there**: a ray of `Φ` that satisfies `P` is a ray of
`keepRays P Φ`, in the same star. -/
theorem rayRef_keepRays_of {P : Term signature → Prop} {Φ : RawConstellation signature} {k q : Nat}
    {x : Term signature} (hx : Φ.rayRef k q = some x) (hP : P x) :
    ∃ p, (keepRays P Φ).rayRef k p = some x := by
  classical
  cases hk : Φ k with
  | none =>
      unfold RawConstellation.rayRef at hx
      rw [hk] at hx
      cases hx
  | some s =>
      rw [rayRef_of_some hk] at hx
      split at hx
      · rename_i hq
        obtain rfl := Option.some.inj hx
        have hmem : s.2 ⟨q, hq⟩ ∈ (List.ofFn s.2).filter fun t => decide (P t) :=
          List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨⟨q, hq⟩, rfl⟩, decide_eq_true hP⟩
        obtain ⟨p, hp, hpx⟩ := List.mem_iff_getElem.mp hmem
        have hk' : keepRays P Φ k =
            some (listStar ((List.ofFn s.2).filter fun t => decide (P t))) := by
          unfold keepRays
          rw [hk]
          rfl
        refine ⟨p, ?_⟩
        rw [rayRef_of_some hk', dite_eq_left (show p < (listStar _).1 from hp)]
        exact congrArg some hpx
      · cases hx

/-- **Deleting the plain rays keeps every active site ray**: a site ray is not plain. In
particular, deleting the frozen rays of a composite, which are plain, keeps all its active rays. -/
theorem hasSiteRay_keepRays_notPlain {Φ : RawConstellation signature} {s : Bool} {ℓ : StableSite} :
    HasSiteRay (keepRays (fun t => ¬ PlainTerm t) Φ) s ℓ ↔ HasSiteRay Φ s ℓ := by
  constructor
  · exact (raysAmong_keepRays _ Φ).siteRaysAmong s ℓ
  · rintro ⟨k, q, t, hx⟩
    obtain ⟨p, hp⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hx siteRay_not_plain
    exact ⟨k, p, t, hp⟩

end Among

/-! ## R0: no deletion restores a member with a ray of the wrong sign -/

section Obstruction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {a a₀ a₁ b b' c : SequentVertex} {f : RawConstellation signature}

/-- **After the canonical identity, no ray of the wrong sign at the far end.** For any morphism
`f : A → B`, its composite with the canonical identity of `B` is admissible at the far end `c`
(external profile, `admissibleAt_output`), so at no leaf of `B` there does it have an active ray of
the tests' sign. -/
theorem identity_output_rightSigns (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsMorphism A B a b f) {π : List Branch} (hπ : π ∈ B.leafRoutes) :
    ¬ HasSiteRay (wiredCut hMGU B b b' f (etaWires B.dual b' c)) (litNeg B π)
      (.address (c.1, c.2 ++ π)) :=
  ((admissibleAt_output hMGU hap hf
      (canonicalIdentity_isMorphism B (hap.tail.tail.head _ List.mem_cons_self))).mpr
    (canonicalIdentity_isAdmissible B (hap.tail.tail.head _ List.mem_cons_self)).output).rightSigns
    π hπ

/-- **And at the far end of an identity at the input.** -/
theorem identity_input_rightSigns (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)])
    (hf : IsMorphism A B a b f) {π : List Branch} (hπ : π ∈ A.dual.leafRoutes) :
    ¬ HasSiteRay (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) (litNeg A.dual π)
      (.address (a₀.1, a₀.2 ++ π)) :=
  ((admissibleAt_input hMGU hap
      (canonicalIdentity_isMorphism A (hap.head _ List.mem_cons_self)) hf).mpr
    (canonicalIdentity_isAdmissible A (hap.head _ List.mem_cons_self)).input).rightSigns π hπ

/-- **R0, at the output.** Let `f : A → B` have, at a leaf `π` of its output `B`, an active ray of
the wrong sign (the tests'), so that it fails `AdmissibleAt` through `rightSigns`. Compose it with
the canonical identity of `B`, at `b'` and `c`. Then no constellation `Φ'` whose active site rays are
among the composite's is `PlainSiteEquivalent` to `f` moved from `b` to `c`, by any relocation.

The hypothesis on `Φ'` holds for every postprocessing of the composite that deletes rays, stars or
components, in any order (`RaysAmong.siteRaysAmong`, `raysAmong_keepStars`, `raysAmong_keepRays`):
none of them restores the identity law for such an `f`. -/
theorem wrongSign_output_not_restored
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    {π : List Branch} (hπ : π ∈ B.leafRoutes)
    (hwrong : HasSiteRay f (litNeg B π) (.address (b.1, b.2 ++ π)))
    {ρ : SiteRelocation} (hρ : ρ.MovesBelow b c) {Φ' : RawConstellation signature}
    (hΦ' : SiteRaysAmong Φ' (wiredCut hMGU B b b' f (etaWires B.dual b' c))) :
    ¬ PlainSiteEquivalent Φ' (ρ.relocate f) := by
  intro e
  have h₁ : HasSiteRay (ρ.relocate f) (litNeg B π) (.address (c.1, c.2 ++ π)) := by
    have h := (hasSiteRay_relocate ρ hf.mem.1.2 (ℓ := .address (b.1, b.2 ++ π))).mpr hwrong
    rwa [hρ π] at h
  exact identity_output_rightSigns hMGU hap hf hπ (hΦ' _ _ ((hasSiteRay_plainSite e).mpr h₁))

/-- **R0, at the input.** Let `f : A → B` have an active ray of the wrong sign at a leaf of its input
`A^⊥`, and compose the canonical identity of `A`, at `a₀` and `a₁`, with it. Then no constellation
whose active site rays are among the composite's, in particular no result of deleting rays, stars or
components of it, is `PlainSiteEquivalent` to `f` moved from `a` to `a₀`. -/
theorem wrongSign_input_not_restored
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)]) (hf : IsMorphism A B a b f)
    {π : List Branch} (hπ : π ∈ A.dual.leafRoutes)
    (hwrong : HasSiteRay f (litNeg A.dual π) (.address (a.1, a.2 ++ π)))
    {ρ : SiteRelocation} (hρ : ρ.MovesBelow a a₀) {Φ' : RawConstellation signature}
    (hΦ' : SiteRaysAmong Φ' (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f)) :
    ¬ PlainSiteEquivalent Φ' (ρ.relocate f) := by
  intro e
  have h₁ : HasSiteRay (ρ.relocate f) (litNeg A.dual π) (.address (a₀.1, a₀.2 ++ π)) := by
    have h := (hasSiteRay_relocate ρ hf.mem.1.2 (ℓ := .address (a.1, a.2 ++ π))).mpr hwrong
    rwa [hρ π] at h
  exact identity_input_rightSigns hMGU hap hf hπ (hΦ' _ _ ((hasSiteRay_plainSite e).mpr h₁))

/-- **R0, with the hypothesis as the failure of `rightSigns`**: if `f` has a ray of the wrong sign
at some leaf of `B`, no deletion from its composite with the canonical identity of `B` is `f` moved
to the far end. -/
theorem not_rightSigns_not_restored
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    (hnot : ¬ ∀ π ∈ B.leafRoutes, ¬ HasSiteRay f (litNeg B π) (.address (b.1, b.2 ++ π)))
    {ρ : SiteRelocation} (hρ : ρ.MovesBelow b c) {Φ' : RawConstellation signature}
    (hΦ' : SiteRaysAmong Φ' (wiredCut hMGU B b b' f (etaWires B.dual b' c))) :
    ¬ PlainSiteEquivalent Φ' (ρ.relocate f) := by
  obtain ⟨π, hπ, hwrong⟩ : ∃ π ∈ B.leafRoutes, HasSiteRay f (litNeg B π) (.address (b.1, b.2 ++ π)) :=
    Classical.byContradiction fun h => hnot fun π hπ hw => h ⟨π, hπ, hw⟩
  exact wrongSign_output_not_restored hMGU hap hf hπ hwrong hρ hΦ'

/-- **The instance of the inert star** (the scratch `deletion_cannot_restore`): the morphism
`inertStar : Xᵢ^⊥ → Xⱼ^⊥` has the wrong sign at its output, so no deletion from its composite with
the canonical identity of `Xⱼ^⊥` is the star moved to the far end. -/
theorem inertStar_not_restored (i j : Nat) {ρ : SiteRelocation} (hρ : ρ.MovesBelow icB icC)
    {Φ' : RawConstellation signature}
    (hΦ' : SiteRaysAmong Φ' (wiredCut hMGU (.negAtom j) icB icB' (inertStar icA icB j)
      (etaWires (Formula.negAtom j).dual icB' icC))) :
    ¬ PlainSiteEquivalent Φ' (ρ.relocate (inertStar icA icB j)) :=
  wrongSign_output_not_restored hMGU
    (placedApart_roots [((Formula.negAtom i).dual, 0), (Formula.negAtom j, 1),
      ((Formula.negAtom j).dual, 2), (Formula.negAtom j, 3)]
      (by show ([0, 1, 2, 3] : List Nat).Nodup; decide))
    (inertStar_isMorphism i j) (π := []) (List.mem_singleton.mpr rfl)
    (hasSiteRay_inertStar (u := icA) (v := icB) (j := j)) hρ hΦ'

end Obstruction

/-! ## R1 (b): keeping the active rays at the far end does not restore a missing leaf -/

section Missing

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {a a₀ a₁ b b' c : SequentVertex} {f : RawConstellation signature}

/-- **R1 (b), at the output.** Let `f : A → B` miss the leaf `π` of `B`: no designated ray there.
Its composite with the canonical identity of `B` has the identity's designated ray at the leaf `π`
of the far end `c`. So no constellation that keeps the composite's active rays at the sites of `B`
at `c` is `PlainSiteEquivalent` to `f` moved from `b` to `c`. Deleting the frozen rays, which are
plain, keeps all active rays (`hasSiteRay_keepRays_notPlain`), so it does not restore `f`. -/
theorem missingLeaf_output_not_restored
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    {π : List Branch} (hπ : π ∈ B.leafRoutes) (hmiss : ¬ leafCoverage B b f π)
    {ρ : SiteRelocation} (hρ : ρ.MovesBelow b c) {Φ' : RawConstellation signature}
    (hkeep : ∀ (s : Bool) (ℓ : StableSite), placedSites [(B, c)] ℓ →
      HasSiteRay (wiredCut hMGU B b b' f (etaWires B.dual b' c)) s ℓ → HasSiteRay Φ' s ℓ) :
    ¬ PlainSiteEquivalent Φ' (ρ.relocate f) := by
  intro e
  have hc : Apart (Below b') (Below c) := hap.tail.tail.head _ List.mem_cons_self
  have hout := ((admissibleAt_output hMGU hap hf (canonicalIdentity_isMorphism B hc)).mpr
    (canonicalIdentity_isAdmissible B hc).output).complete π hπ
  have hℓ : placedSites [(B, c)] (.address (c.1, c.2 ++ π)) := by
    rw [placedSites_singleton]
    exact formulaSites_of_route B c hπ
  have h₁ := (hasSiteRay_plainSite e).mp (hkeep _ _ hℓ hout.2)
  rw [← hρ π] at h₁
  exact hmiss ⟨hπ, (hasSiteRay_relocate ρ hf.mem.1.2).mp h₁⟩

/-- **R1 (b), at the input.** If `f : A → B` misses a leaf of its input `A^⊥`, nothing that keeps the
active rays, at the far end `a₀`, of the composite of the canonical identity of `A` with `f` is
`PlainSiteEquivalent` to `f` moved from `a` to `a₀`. -/
theorem missingLeaf_input_not_restored
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)]) (hf : IsMorphism A B a b f)
    {π : List Branch} (hπ : π ∈ A.dual.leafRoutes) (hmiss : ¬ leafCoverage A.dual a f π)
    {ρ : SiteRelocation} (hρ : ρ.MovesBelow a a₀) {Φ' : RawConstellation signature}
    (hkeep : ∀ (s : Bool) (ℓ : StableSite), placedSites [(A.dual, a₀)] ℓ →
      HasSiteRay (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f) s ℓ → HasSiteRay Φ' s ℓ) :
    ¬ PlainSiteEquivalent Φ' (ρ.relocate f) := by
  intro e
  have ha : Apart (Below a₀) (Below a₁) := hap.head _ List.mem_cons_self
  have hin := ((admissibleAt_input hMGU hap (canonicalIdentity_isMorphism A ha) hf).mpr
    (canonicalIdentity_isAdmissible A ha).input).complete π hπ
  have hℓ : placedSites [(A.dual, a₀)] (.address (a₀.1, a₀.2 ++ π)) := by
    rw [placedSites_singleton]
    exact formulaSites_of_route A.dual a₀ hπ
  have h₁ := (hasSiteRay_plainSite e).mp (hkeep _ _ hℓ hin.2)
  rw [← hρ π] at h₁
  exact hmiss ⟨hπ, (hasSiteRay_relocate ρ hf.mem.1.2).mp h₁⟩

/-- **So deleting the frozen rays of the composite does not restore a member that misses a leaf.**
The frozen rays are plain; deleting the plain rays of the composite keeps all its active rays. -/
theorem missingLeaf_not_restored_keepRays
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    {π : List Branch} (hπ : π ∈ B.leafRoutes) (hmiss : ¬ leafCoverage B b f π)
    {ρ : SiteRelocation} (hρ : ρ.MovesBelow b c) :
    ¬ PlainSiteEquivalent
      (keepRays (fun t => ¬ PlainTerm t) (wiredCut hMGU B b b' f (etaWires B.dual b' c)))
      (ρ.relocate f) :=
  missingLeaf_output_not_restored hMGU hap hf hπ hmiss hρ fun _ _ _ h =>
    hasSiteRay_keepRays_notPlain.mpr h

end Missing

/-! ## Residual policies at a cut: R1 (a) and (b) at the empty sequent -/

section Policies

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

open TreeExecution (siteColours freeze contracted)

open Classical in
/-- **Policy: delete the rays at the cut.** In the contracted constellation, the rays with a colour
of `L`, which the reference freezes, are deleted; the stars are kept. -/
noncomputable def dropRaysAt (L : StableSite → Prop) (R : RawConstellation signature) :
    RawConstellation signature :=
  keepRays (fun t => ¬ HasSelectedColour (siteColours L) t) R

open Classical in
/-- **Policy: delete the stars with a ray at the cut**, those that the reference would leave with a
frozen ray. -/
noncomputable def dropStarsAt (L : StableSite → Prop) (R : RawConstellation signature) :
    RawConstellation signature :=
  keepStars (fun _ s => ∀ q, ¬ HasSelectedColour (siteColours L) (s.2 q)) R

/-- **The cut under a residual policy `P`**: `X ⊎ Y` contracted for the colours of `L`, then `P L` on
what is left at the cut. With `P = freeze` it is the reference, the frozen cut
(`policyCut_freeze`). -/
noncomputable abbrev policyCut
    (P : (StableSite → Prop) → RawConstellation signature → RawConstellation signature)
    (L : StableSite → Prop) (X Y : RawConstellation signature) : RawConstellation signature :=
  P L (contracted hMGU (X.disjointUnion Y) (siteColours L))

theorem policyCut_freeze (L : StableSite → Prop) (X Y : RawConstellation signature) :
    policyCut hMGU freeze L X Y = FrozenCutCoherence.frozenCut hMGU L X Y := rfl

/-- **At one cut, deleting the rays at the cut leaves the active rays of freezing them**: the same
signs at the same sites. -/
theorem hasSiteRay_dropRaysAt {L : StableSite → Prop} {R : RawConstellation signature} {s : Bool}
    {ℓ : StableSite} : HasSiteRay (dropRaysAt L R) s ℓ ↔ HasSiteRay (freeze L R) s ℓ := by
  constructor
  · rintro ⟨k, p, t, hx⟩
    obtain ⟨hns, q, hq⟩ := rayRef_keepRays hx
    refine ⟨k, q, t, ?_⟩
    unfold freeze
    rw [RawConstellation.rayRef_mapRays, hq]
    exact congrArg some (TreeExecution.freezeRay_of_not hns)
  · rintro ⟨k, q, t, hx⟩
    unfold freeze at hx
    rw [RawConstellation.rayRef_mapRays] at hx
    cases hy : R.rayRef k q with
    | none => rw [hy] at hx; cases hx
    | some y =>
        rw [hy] at hx
        have hy' : TreeExecution.freezeRay L y = siteRay s ℓ t := Option.some.inj hx
        by_cases hsel : HasSelectedColour (siteColours L) y
        · rw [TreeExecution.freezeRay_of_sel hsel] at hy'
          exact absurd (hy' ▸ PlainTerm.underlying_is_plain y) siteRay_not_plain
        · rw [TreeExecution.freezeRay_of_not hsel] at hy'
          subst hy'
          obtain ⟨p, hp⟩ :=
            rayRef_keepRays_of (P := fun t => ¬ HasSelectedColour (siteColours L) t) hy hsel
          exact ⟨k, p, t, hp⟩

/-! ### A constellation presented by one ray at the cut -/

variable {L : StableSite → Prop} {R : RawConstellation signature} {b : Bool} {ℓ : StableSite}

/-- **Each of its rays is at the cut.** -/
theorem selected_of_equiv_oneRay (e : R.PresentationEquivalent (oneRay b ℓ X)) (hℓ : L ℓ)
    {k p : Nat} {x : Term signature} (hx : R.rayRef k p = some x) :
    HasSelectedColour (siteColours L) x := by
  obtain ⟨k', p', π, h⟩ := FrozenCutRelocation.exists_ray_of_equivalent e hx
  have hv := (oneRay_rayRef h).2.2
  rw [← hasSelectedColour_rename _ π x, hv]
  exact (TreeExecution.hasSelectedColour_siteRay plainTerm_X).mpr hℓ

/-- **It has a ray.** -/
theorem exists_ray_of_equiv_oneRay (e : R.PresentationEquivalent (oneRay b ℓ X)) :
    ∃ k p x, R.rayRef k p = some x := by
  obtain ⟨e⟩ := e
  obtain ⟨k', p', π, h⟩ := FrozenCutRelocation.exists_ray_of_equivalent ⟨e.symm⟩
    (k := 0) (p := 0) (x := siteRay b ℓ X) rfl
  exact ⟨k', p', _, h⟩

/-- **It has one star.** -/
theorem occurrence_eq_of_equiv_oneRay (e : R.PresentationEquivalent (oneRay b ℓ X))
    (o o' : R.Occurrence) : o = o' := by
  obtain ⟨e⟩ := e
  have h₀ : ∀ q : (oneRay b ℓ X).Occurrence, q.val = 0 := fun q => by
    have := RawConstellation.ofList_isSome_iff.mp q.property
    simp at this
    exact this
  have h : e.occurrence.forward o = e.occurrence.forward o' := Subtype.ext ((h₀ _).trans (h₀ _).symm)
  have := congrArg e.occurrence.backward h
  rwa [e.occurrence.leftInv, e.occurrence.leftInv] at this

/-- **A star that is there holds the ray at its reference.** -/
theorem occurs_of_rayRef {k p : Nat} {x : Term signature} (hx : R.rayRef k p = some x) :
    (R k).isSome := by
  unfold RawConstellation.rayRef at hx
  cases hk : R k with
  | none => rw [hk] at hx; cases hx
  | some _ => rfl

/-- **Deleting the stars with a ray at the cut leaves nothing.** -/
theorem dropStarsAt_eq_empty (e : R.PresentationEquivalent (oneRay b ℓ X)) (hℓ : L ℓ) :
    dropStarsAt L R = emptyConstellation signature := by
  classical
  obtain ⟨k₀, p₀, x₀, h₀⟩ := exists_ray_of_equiv_oneRay e
  funext k
  unfold dropStarsAt keepStars
  cases hk : R k with
  | none => rfl
  | some s =>
      have hkk : k = k₀ := congrArg Subtype.val (occurrence_eq_of_equiv_oneRay e
        ⟨k, by rw [hk]; rfl⟩ ⟨k₀, occurs_of_rayRef h₀⟩)
      subst hkk
      rw [rayRef_of_some hk] at h₀
      split at h₀
      · rename_i hp
        have hsel := selected_of_equiv_oneRay e hℓ (show R.rayRef k p₀ = some x₀ by
          rw [rayRef_of_some hk, dite_eq_left hp]; exact h₀)
        obtain rfl := Option.some.inj h₀
        simp only
        rw [ite_eq_right (fun h => h ⟨p₀, hp⟩ hsel)]
        rfl
      · cases h₀

/-- **Deleting only the rays at the cut leaves one star with no ray**, a member of the empty
sequent: it has one class. -/
theorem dropRaysAt_mem_sequent_nil (e : R.PresentationEquivalent (oneRay b ℓ X)) (hℓ : L ℓ) :
    sequent [] (dropRaysAt L R) := by
  obtain ⟨k₀, p₀, x₀, h₀⟩ := exists_ray_of_equiv_oneRay e
  have hocc : ∀ n, (dropRaysAt L R n).isSome = (R n).isSome := fun n => by
    unfold dropRaysAt keepRays
    rw [Option.isSome_map]
  have hnone : ∀ (k p : Nat) (x : Term signature), (dropRaysAt L R).rayRef k p = some x → False :=
    fun k p x hx => by
      obtain ⟨hns, q, hq⟩ := rayRef_keepRays hx
      exact hns (selected_of_equiv_oneRay e hℓ hq)
  have huniq : ∀ n, (R n).isSome → n = k₀ := fun n hn => congrArg Subtype.val
    (occurrence_eq_of_equiv_oneRay e ⟨n, hn⟩ ⟨k₀, occurs_of_rayRef h₀⟩)
  have hN : (dropRaysAt L R).SupportBelow (k₀ + 1) := fun n hn => by
    have := huniq n ((hocc n) ▸ hn)
    omega
  have hU : Universe (placedSites (rootPlacement [] 0)) (dropRaysAt L R) :=
    ⟨RawConstellation.linearConstellations_of_noLink (fun a _ x _ hx _ _ => hnone _ _ x hx) hN,
     fun k p x hx => (hnone k p x hx).elim⟩
  have hsc : (dropRaysAt L R).SingleClass selectStable := by
    refine (RawConstellation.singleClass_iff_of_noLink (fun a _ x _ hx _ _ => hnone _ _ x hx)
      hN).mpr ⟨⟨⟨k₀, (hocc k₀).symm ▸ occurs_of_rayRef h₀⟩⟩, fun o o' => ?_⟩
    rw [huniq o.val ((hocc _) ▸ o.property), huniq o'.val ((hocc _) ▸ o'.property)]
  refine ⟨hU, fun T hT => ?_⟩
  change T = emptyConstellation signature at hT
  subst hT
  exact ⟨hU.of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_left _).symm,
    (ProbeFormulaAssociativity.empty_union_singleClass_iff _ _).mpr hsc⟩

/-! ### The example: `[+ℓ(X)]` cut with `∅` -/

/-- **The contraction of `[+ℓ(X)] ⊎ ∅` at the site of `ℓ` is `[+ℓ(X)]`**: there is no link. -/
theorem contracted_oneRay_empty (L : StableSite → Prop) (b : Bool) (ℓ : StableSite) :
    (contracted hMGU ((oneRay b ℓ X).disjointUnion (emptyConstellation signature))
      (siteColours L)).PresentationEquivalent (oneRay b ℓ X) := by
  obtain ⟨e₁⟩ := FrozenCutCoherence.contracted_equivalent hMGU (B := siteColours L)
    ⟨RawConstellation.disjointUnion_empty_right (oneRay b ℓ X)⟩
  obtain ⟨e₂⟩ := FrozenCutCoherence.contracted_of_unlinked hMGU (B := siteColours L)
    (FrozenCutRelocation.oneRay_unlinked (b := b) (ℓ := ℓ) (TreeExecution.siteColours_le L))
  exact ⟨e₁.trans e₂⟩

/-- **The site of `Xᵢ` at `w` is at the cut.** -/
theorem formulaSites_atom_address (i : Nat) (w : SequentVertex) :
    formulaSites (.atom i) w (.address w) := by
  have h := formulaSites_of_route (Formula.atom i) w (π := []) (List.mem_singleton.mpr rfl)
  rwa [List.append_nil] at h

/-- **R1 (a): deleting the stars with a frozen ray breaks closure at the empty sequent.**
`[+ℓ(X)]` is a member of `⊢ Xᵢ` at `w`, and `∅` one of `⊢ Xᵢ^⊥` at `w`. Their frozen cut at `w` is
one star whose only ray is frozen, and a member of the empty sequent (the reference closure). Under
the policy that deletes the stars with a ray at the cut, the cut is the empty constellation, which has
no class: not a member of the empty sequent. -/
theorem starDeletion_not_closed (i : Nat) (w : SequentVertex) :
    placed [(.atom i, w)] (oneRay true (.address w) X) ∧
      placed [(.negAtom i, w)] (emptyConstellation signature) ∧
      (policyCut hMGU freeze (formulaSites (.atom i) w) (oneRay true (.address w) X)
          (emptyConstellation signature)).PresentationEquivalent
        (RawConstellation.ofList [unaryStar (unaryApp (StableSite.address w).colour X)]) ∧
      sequent [] (policyCut hMGU freeze (formulaSites (.atom i) w) (oneRay true (.address w) X)
        (emptyConstellation signature)) ∧
      policyCut hMGU dropStarsAt (formulaSites (.atom i) w) (oneRay true (.address w) X)
          (emptyConstellation signature) = emptyConstellation signature ∧
      ¬ sequent [] (policyCut hMGU dropStarsAt (formulaSites (.atom i) w)
        (oneRay true (.address w) X) (emptyConstellation signature)) := by
  have e := contracted_oneRay_empty hMGU (formulaSites (.atom i) w) true (.address w)
  have hL := formulaSites_atom_address i w
  have hdrop := dropStarsAt_eq_empty e hL
  refine ⟨(ProbeDerivations.oneRay_admissible_atom i w).1, empty_placed_negAtom i w, ?_,
    cut_closure_nil hMGU (A := .atom i) (ProbeDerivations.oneRay_admissible_atom i w).1
      (empty_placed_negAtom i w), hdrop, ?_⟩
  · obtain ⟨e'⟩ := e
    have h := FrozenCutChecks.freeze_equiv (formulaSites (.atom i) w) e'
    rw [FrozenCutRelocation.freeze_oneRay hL] at h
    exact ⟨h⟩
  · show ¬ sequent [] (dropStarsAt _ _)
    rw [hdrop]
    exact ProbeFormulaAssociativity.not_empty_mem_sequent_nil

/-- **R1 (b): deleting the frozen rays, keeping the stars, passes that case**: the cut is one star
with no ray, which has one class, a member of the empty sequent. -/
theorem rayDeletion_empty_sequent (i : Nat) (w : SequentVertex) :
    sequent [] (policyCut hMGU dropRaysAt (formulaSites (.atom i) w) (oneRay true (.address w) X)
      (emptyConstellation signature)) :=
  dropRaysAt_mem_sequent_nil (contracted_oneRay_empty hMGU _ true (.address w))
    (formulaSites_atom_address i w)

end Policies

end TranscendentalSyntax.MLL.ProbeResidual
