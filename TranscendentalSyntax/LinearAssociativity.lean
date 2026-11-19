import TranscendentalSyntax.IndexedAssociativity
import TranscendentalSyntax.LinearLocated

/-!
# Associativity of the indexed connectives in the linear universe

The gate that #300's review (section 1) and #299's (section 2) set for #58's C3 programme: a theorem
or a counterexample for context-stable closure, or associativity, in an actual finite-execution
pole, without postulating `hAB`, `hBC` or `ForeignSitesEliminable`. This module is a reconstruction
(#58's evidence label 6), on the library's ray-injective execution, which ES2022 Def 2.16 does not
ask for, at the stable sites (`stableLocations`, `selectStable`); it is not the sources' semantics.

**The result, in the linear universe.** The base is #292's linear constellations
(`LinearConstellations`, here `linearBase`): finite support, at most one partner for each ray, and
finitely many correct saturated classes, the counting-classes reading. In it:
- **foreign sites are eliminable** (`sitesEliminable_linear`, `foreignSitesEliminable_linear`): for
  `M ⊆ L`, every member `τ` of `𝒰_L` has a member `σ` of `𝒰_M` that every member of `𝒰_M` meets as
  it meets `τ`. So #300's sufficient condition has an instance;
- **closures extend** (`biorthogonalIn_extend_linear`): the closure at `M` of a pre-behaviour of
  `𝒰_M` is the part at `M` of its closure at `L`, so #299's `hAB` and `hBC` hold
  (`tensorAt_subset_closure_linear`);
- **the indexed tensor and par are associative** (`tensorAt_assoc_linear`, `parAt_assoc_linear`) for
  behaviours, or pre-behaviours for the par, at `L₁`, `L₂`, `L₃` with `L₁, L₂` and `L₂, L₃` apart, and
  the bundled forms at pairwise apart sites (`IndexedBehaviour.tensor_assoc_linear`,
  `IndexedBehaviour.par_assoc_linear`). This is ES2022 Prop 5.17(2) and Remark 5.19 in this
  reconstruction, not an instance of them: their premise is Def 5.14's disjointness (Def 3.15,
  not formalised), not apart sites;
- **the indexed tensor is #300's closure in all sites, restricted** (`tensorAt_eq_globalTensorAt_linear`).

**The proof: contracting foreign links.** At the stable sites a located ray with a site colour is
`±ℓ(Y)`, and for located constellations with at most one partner, finitely many classes is
acyclicity (`RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic`). A link of a
test `τ ∈ 𝒰_L` at a site outside `M` joins two distinct stars, as `τ` is acyclic, and its two rays
are each other's only partners in `Φ ⊎ τ` for every `Φ ∈ 𝒰_M`, which has no ray at that site. The
two stars are merged, with the two linked rays "erased" (`RawStar.mergeErasing`,
`RawConstellation.replaceTwo`, `MergeSetup`). Erasing does not delete ray positions: it keeps them
and puts an erasing term with no selected colour (`Term.var 0` in use) in place of both rays, so the
selected-link relation, and with it at most one partner, acyclicity and finiteness of classes, is
unchanged. The replacement is equivalent as a test against every member of `𝒰_M` under this base's
predicate, counting classes; it is not the same execution object, and preservation of execution
entries, free-ray payloads, substitutions or roots, naturality under scoped embeddings, and
root-sensitive observations are not claimed. This keeps at most one partner both ways
(`MergeSetup.atMostOnePartner_merge`, `MergeSetup.atMostOnePartner_of_merge`), and acyclicity both
ways: a closed walk of the merged constellation lifts, with the link inserted where it crosses the
merged star (`MergeSetup.walk_lift`, `MergeSetup.dependencyAcyclic_merge`), and a closed walk of
`Ψ` projects, with the link deleted (`MergeSetup.walk_delete`,
`MergeSetup.dependencyAcyclic_of_merge`). So membership of the linear base is unchanged
(`MergeSetup.linearConstellations_iff`), for `τ` and for each `Φ ⊎ τ`
(`RawConstellation.disjointUnion_replaceTwo`). Each merge removes an occurrence
(`RawConstellation.occCount_replaceTwo_lt`). When no link outside `M` is left, the rays there have
no partner and are erased, again by turning them into unselected variable rays rather than
deleting them (`eraseForeign`, `linkedRefs_iff_of_erase`,
`linearConstellations_iff_of_linked`). By induction, the result is at `M` and meets every member of
`𝒰_M` as `τ` does (`eliminatesTo`). The references used throughout (`RawConstellation.rayRef`,
`DependencyDart.tailRef`, `RawConstellation.LinkedRefs`) read rays, traversals and links by star
and position.

**The normalising constellations, counting classes and on sets of entries under `hMGU`: not
decided.** By hand, not in Lean: at the stable sites every diagram of a located constellation is
correct, and it is saturated when each of its free rays has no dual in the constellation. The proof
above uses that a foreign link's two rays are each other's only partners. Without that, #300's
doubted test `[−ℓ(X), +k(X)] + [−k(X), +k(X), +k(X)]`, at a foreign `k`, has a ray with two partners:
by counting `k` rays, no saturated diagram contains it, yet it gives every free `+ℓ` ray a partner,
so it removes the classes with a free `+ℓ` ray and adds none. A star at `M` with that effect must be
kept out of saturated diagrams by its rays at sites of `M`, which members of `𝒰_M` can complete, for
instance one-ray stars closing an excess of rays there. So the iff form of `SitesEliminable` is
plausibly too strong there. No
counterexample to `hAB` is known: a separating test must remove the divergent classes of every
member of `A ⊙ B` but not those of a member of the closure at `L₁ ∪ L₂`; for `A = 𝒰_{L₁}` and
`B = 𝒰_{L₂}`, stars with an excess at `L₁` or `L₂` reach every ray at those sites that a saturated
diagram can use, which suggests `hAB` holds for that pair; and a counterexample with smaller `A` and
`B` needs a proof that its member passes every test at `L₁ ∪ L₂` of `A ⊙ B`, a statement over all
constellations for which this library has no tool. On sets of entries, the linear base's reading is
not this one either: a cycle with no free ray has one entry (`CyclicCoversExamples.loop_singleEntry`).

**What is not claimed.** No result for the normalising constellations, counting classes or on sets
of entries; no unconditional associativity for every base (#300's `IndexedAssociativityExamples`
refutes that); no monoidal or `*`-autonomous structure, since the units are #299's empty-site
neutral object, not ES2022's `1` and `⊥` (Defs 5.25, 5.28); no instance of a printed result. The
linear universe is a further restriction (#292), a reading of the sources' linearity conditions on
ray occurrences, not ES2022's semantics, and the result is for the stable sites only.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Rays by reference -/

section Refs

/-- **The ray of `R` at star `i`, position `t`**, if there is one. -/
def RawConstellation.rayRef (R : RawConstellation σ) (i t : Nat) : Option (Term σ) :=
  match R i with
  | some s => if h : t < s.1 then some (s.2 ⟨t, h⟩) else none
  | none => none

variable {R : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A ray is at its reference.** -/
theorem IndexedRay.rayRef_eq {i : Nat} (r : IndexedRay R i) :
    R.rayRef i r.index.val = some r.value := by
  obtain ⟨n, s, h, k⟩ := r
  simp [RawConstellation.rayRef, h, IndexedRay.value, k.isLt]

/-- **A reference with a ray gives an indexed ray.** -/
theorem RawConstellation.exists_ray_of_rayRef {i t : Nat} {v : Term σ}
    (h : R.rayRef i t = some v) : ∃ r : IndexedRay R i, r.index.val = t ∧ r.value = v := by
  unfold RawConstellation.rayRef at h
  split at h
  · rename_i s hR
    obtain ⟨n, f⟩ := s
    by_cases ht : t < n
    · simp only [ht, ↓reduceDIte] at h
      exact ⟨⟨n, f, hR, ⟨t, ht⟩⟩, rfl, Option.some.inj h⟩
    · simp only [ht, ↓reduceDIte] at h
      cases h
  · cases h

/-- **A star with a ray occurs.** -/
theorem RawConstellation.isSome_of_rayRef {i t : Nat} {v : Term σ} (h : R.rayRef i t = some v) :
    (R i).isSome := by
  obtain ⟨r, -, -⟩ := RawConstellation.exists_ray_of_rayRef h
  rw [r.found]
  rfl

/-- **At most one partner, by references.** -/
theorem RawConstellation.atMostOnePartner_iff_refs :
    R.AtMostOnePartner S ↔ ∀ (a b c : Nat × Nat) (v w w' : Term σ), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → R.rayRef c.1 c.2 = some w' → Dual S v w → Dual S v w' →
      b = c := by
  constructor
  · intro h a b c v w w' ha hb hc hw hw'
    obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
    obtain ⟨s, hs, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
    obtain ⟨s', hs', rfl⟩ := RawConstellation.exists_ray_of_rayRef hc
    obtain ⟨e₁, e₂⟩ := h r s s' hw hw'
    exact Prod.ext e₁ (hs.symm.trans (e₂.trans hs'))
  · intro h i j j' r s s' hw hw'
    have e := h (i, r.index.val) (j, s.index.val) (j', s'.index.val) _ _ _ r.rayRef_eq s.rayRef_eq
      s'.rayRef_eq hw hw'
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

namespace DependencyDart

/-- The star and position a traversal leaves by. -/
def tailRef (d : DependencyDart R S) : Nat × Nat := (d.tail, d.tailPosition)

/-- The star and position a traversal arrives by. -/
def headRef (d : DependencyDart R S) : Nat × Nat := (d.head, d.headPosition)

/-- **Traversing back, by references.** -/
theorem reverses_iff {t u : DependencyDart R S} :
    t.Reverses u ↔ u.tailRef = t.headRef ∧ u.headRef = t.tailRef := by
  unfold Reverses tailRef headRef
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨Prod.ext h₁ h₂, Prod.ext h₃ h₄⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨congrArg Prod.fst h₁, congrArg Prod.snd h₁, congrArg Prod.fst h₂, congrArg Prod.snd h₂⟩

/-- **A traversal joins two dual rays**, the one it leaves by and the one it arrives by. -/
theorem linkedRefs (d : DependencyDart R S) : ∃ v w, R.rayRef d.tailRef.1 d.tailRef.2 = some v ∧
    R.rayRef d.headRef.1 d.headRef.2 = some w ∧ Dual S v w := by
  obtain ⟨⟨src, tgt, l, r, hd⟩, rev⟩ := d
  cases rev
  · exact ⟨l.value, r.value, l.rayRef_eq, r.rayRef_eq, hd⟩
  · exact ⟨r.value, l.value, r.rayRef_eq, l.rayRef_eq, hd.symm⟩

/-- **Two dual rays give a traversal** from the first to the second. -/
theorem exists_of_linked {a b : Nat × Nat} {v w : Term σ} (ha : R.rayRef a.1 a.2 = some v)
    (hb : R.rayRef b.1 b.2 = some w) (h : Dual S v w) :
    ∃ d : DependencyDart R S, d.tailRef = a ∧ d.headRef = b := by
  obtain ⟨r, hr, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
  obtain ⟨s, hs, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
  exact ⟨⟨⟨a.1, b.1, r, s, h⟩, false⟩, Prod.ext rfl hr, Prod.ext rfl hs⟩

end DependencyDart

/-- **A walk extended at its end** by a traversal that does not go back. -/
theorem DependencyWalk.snoc {t l k : DependencyDart R S} (w : DependencyWalk t l)
    (chain : k.tail = l.head) (forward : ¬ l.Reverses k) : DependencyWalk t k := by
  induction w with
  | single => exact .cons chain forward (.single k)
  | cons c f _ ih => exact .cons c f (ih chain forward)

/-- **Acyclicity is reflected along the same links**: if every pair of linked references of `R`
is linked in `R'`, a closed walk of `R` is one of `R'`. -/
theorem DependencyAcyclic.of_sameRefs {R' : RawConstellation σ}
    (h : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v → R.rayRef b.1 b.2 = some w →
      Dual S v w → ∃ v' w', R'.rayRef a.1 a.2 = some v' ∧ R'.rayRef b.1 b.2 = some w' ∧
        Dual S v' w')
    (hacyc : DependencyAcyclic R' S) : DependencyAcyclic R S := by
  have key : ∀ {t l : DependencyDart R S}, DependencyWalk t l → ∀ t' : DependencyDart R' S,
      t'.tailRef = t.tailRef → t'.headRef = t.headRef →
      ∃ l' : DependencyDart R' S, l'.headRef = l.headRef ∧ DependencyWalk t' l' := by
    intro t l w
    induction w with
    | single => exact fun t' _ h₂ => ⟨t', h₂, .single _⟩
    | @cons t u l chain forward _ ih =>
        intro t' h₁ h₂
        obtain ⟨v, w, hv, hw, hd⟩ := u.linkedRefs
        obtain ⟨v', w', hv', hw', hd'⟩ := h _ _ _ _ hv hw hd
        obtain ⟨u', e₁, e₂⟩ := DependencyDart.exists_of_linked hv' hw' hd'
        obtain ⟨l', hl, w'⟩ := ih u' e₁ e₂
        refine ⟨l', hl, .cons ?_ ?_ w'⟩
        · show u'.tailRef.1 = t'.headRef.1
          rw [e₁, h₂]
          exact chain
        · rw [DependencyDart.reverses_iff, e₁, e₂, h₁, h₂]
          rwa [DependencyDart.reverses_iff] at forward
  intro t l w hcl
  obtain ⟨v, w', hv, hw, hd⟩ := t.linkedRefs
  obtain ⟨v', w'', hv', hw', hd'⟩ := h _ _ _ _ hv hw hd
  obtain ⟨t', e₁, e₂⟩ := DependencyDart.exists_of_linked hv' hw' hd'
  obtain ⟨l', hl, w''⟩ := key w t' e₁ e₂
  refine hacyc t' l' w'' ?_
  show l'.headRef.1 = t'.tailRef.1
  rw [hl, e₁]
  exact hcl

end Refs

/-! ## Merging two linked stars -/

section Merge

/-- **Two stars merged into one**: the rays of `s₁` then those of `s₂`, with the ray of `s₁` at
`p` and that of `s₂` at `q` replaced by `e`. -/
def RawStar.mergeErasing (e : Term σ) (s₁ : RawStar σ) (p : Nat) (s₂ : RawStar σ) (q : Nat) :
    RawStar σ :=
  ⟨s₁.1 + s₂.1, fun t =>
    if h : t.val < s₁.1 then (if t.val = p then e else s₁.2 ⟨t.val, h⟩)
    else if t.val - s₁.1 = q then e else s₂.2 ⟨t.val - s₁.1, by have := t.isLt; omega⟩⟩

/-- **`Ψ` with the star at `i₁` replaced by `m` and the star at `i₂` removed.** -/
def RawConstellation.replaceTwo (Ψ : RawConstellation σ) (i₁ i₂ : Nat) (m : RawStar σ) :
    RawConstellation σ :=
  fun j => if j = i₂ then none else if j = i₁ then some m else Ψ j

/-- The reference of `Ψ` that a reference of the merged constellation comes from. -/
def mergeDown (n₁ i₁ i₂ : Nat) (a : Nat × Nat) : Nat × Nat :=
  if a.1 = i₁ then (if a.2 < n₁ then (i₁, a.2) else (i₂, a.2 - n₁)) else a

/-- The reference of the merged constellation that a reference of `Ψ` goes to. -/
def mergeUp (n₁ i₁ i₂ : Nat) (a : Nat × Nat) : Nat × Nat :=
  if a.1 = i₂ then (i₁, n₁ + a.2) else a

/-- The down map on the first half of the merged star. -/
theorem mergeDown_left {n₁ i₁ i₂ : Nat} {a : Nat × Nat} (h : a.1 = i₁) (hx : a.2 < n₁) :
    mergeDown n₁ i₁ i₂ a = (i₁, a.2) := by
  simp [mergeDown, h, hx]

/-- The down map on the second half of the merged star. -/
theorem mergeDown_right {n₁ i₁ i₂ : Nat} {a : Nat × Nat} (h : a.1 = i₁) (hx : ¬ a.2 < n₁) :
    mergeDown n₁ i₁ i₂ a = (i₂, a.2 - n₁) := by
  simp [mergeDown, h, hx]

/-- The down map off the merged star. -/
theorem mergeDown_other {n₁ i₁ i₂ : Nat} {a : Nat × Nat} (h : a.1 ≠ i₁) :
    mergeDown n₁ i₁ i₂ a = a := by
  simp [mergeDown, h]

/-- **The rays of an occurring star.** -/
theorem RawConstellation.rayRef_of_eq {R : RawConstellation σ} {i : Nat} {s : RawStar σ}
    (h : R i = some s) (t : Nat) :
    R.rayRef i t = if h : t < s.1 then some (s.2 ⟨t, h⟩) else none := by
  simp [RawConstellation.rayRef, h]

variable {e : Term σ} {Ψ : RawConstellation σ} {i₁ i₂ p q : Nat} {s₁ s₂ : RawStar σ}

/-- **No ray at the removed star.** -/
theorem rayRef_merge_removed (t : Nat) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef i₂ t = none := by
  simp [RawConstellation.rayRef, RawConstellation.replaceTwo]

/-- **The other stars are kept.** -/
theorem rayRef_merge_other {j : Nat} (hj₁ : j ≠ i₁) (hj₂ : j ≠ i₂) (t : Nat) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef j t = Ψ.rayRef j t := by
  simp [RawConstellation.rayRef, RawConstellation.replaceTwo, hj₁, hj₂]

/-- **The merged star.** -/
theorem rayRef_merge_merged (hne : i₁ ≠ i₂) (t : Nat) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef i₁ t =
      if h : t < s₁.1 + s₂.1 then some ((RawStar.mergeErasing e s₁ p s₂ q).2 ⟨t, h⟩) else none := by
  simp only [RawConstellation.rayRef, RawConstellation.replaceTwo, hne, ↓reduceIte]
  rfl

/-- **Its rays from the first star.** -/
theorem rayRef_merge_left (h₁ : Ψ i₁ = some s₁) (hne : i₁ ≠ i₂) {t : Nat} (ht : t < s₁.1)
    (htp : t ≠ p) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef i₁ t = Ψ.rayRef i₁ t := by
  rw [rayRef_merge_merged hne, RawConstellation.rayRef_of_eq h₁, dite_eq_left (by omega), dite_eq_left ht]
  simp [RawStar.mergeErasing, ht, htp]

/-- **Its rays from the second star.** -/
theorem rayRef_merge_right (h₂ : Ψ i₂ = some s₂) (hne : i₁ ≠ i₂) {t : Nat} (ht : ¬ t < s₁.1)
    (htq : t - s₁.1 ≠ q) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef i₁ t =
      Ψ.rayRef i₂ (t - s₁.1) := by
  rw [rayRef_merge_merged hne, RawConstellation.rayRef_of_eq h₂]
  by_cases hb : t < s₁.1 + s₂.1
  · rw [dite_eq_left hb, dite_eq_left (by omega)]
    simp [RawStar.mergeErasing, ht, htq]
  · rw [dite_eq_right hb, dite_eq_right (by omega)]

/-- **The first erased position.** -/
theorem rayRef_merge_left_erased (hne : i₁ ≠ i₂) (hp : p < s₁.1) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef i₁ p = some e := by
  rw [rayRef_merge_merged hne, dite_eq_left (by omega)]
  simp [RawStar.mergeErasing, hp]

/-- **The second erased position.** -/
theorem rayRef_merge_right_erased (hne : i₁ ≠ i₂) (hq : q < s₂.1) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef i₁ (s₁.1 + q) = some e := by
  rw [rayRef_merge_merged hne, dite_eq_left (by omega)]
  simp [RawStar.mergeErasing, show ¬ s₁.1 + q < s₁.1 by omega]

/-- **A position with a ray lies within its star.** -/
theorem RawConstellation.lt_of_rayRef {R : RawConstellation σ} {i t : Nat} {s : RawStar σ}
    {v : Term σ} (h : R i = some s) (h' : R.rayRef i t = some v) : t < s.1 := by
  rw [RawConstellation.rayRef_of_eq h] at h'
  by_cases ht : t < s.1
  · exact ht
  · rw [dite_eq_right ht] at h'
    cases h'

/-- **The data of a merge**: two stars of `Ψ` at `i₁ ≠ i₂`, dual rays `v₁` and `v₂` at `p` and
`q` that are each other's only partners, and an erasing term with no selected colour. -/
structure MergeSetup (S : Bool → Nat → Prop) (e : Term σ) (Ψ : RawConstellation σ)
    (i₁ i₂ p q : Nat) (s₁ s₂ : RawStar σ) (v₁ v₂ : Term σ) : Prop where
  first : Ψ i₁ = some s₁
  second : Ψ i₂ = some s₂
  ne : i₁ ≠ i₂
  left : Ψ.rayRef i₁ p = some v₁
  right : Ψ.rayRef i₂ q = some v₂
  dual : Dual S v₁ v₂
  erased : ¬ HasSelectedColour S e
  only_left : ∀ (b : Nat × Nat) (w : Term σ), Ψ.rayRef b.1 b.2 = some w → Dual S v₁ w →
    b = (i₂, q)
  only_right : ∀ (b : Nat × Nat) (w : Term σ), Ψ.rayRef b.1 b.2 = some w → Dual S v₂ w →
    b = (i₁, p)

namespace MergeSetup

variable {S : Bool → Nat → Prop} {v₁ v₂ : Term σ}
  (H : MergeSetup S e Ψ i₁ i₂ p q s₁ s₂ v₁ v₂)
include H

/-- The first linked ray is within its star. -/
theorem p_lt : p < s₁.1 := RawConstellation.lt_of_rayRef H.first H.left

/-- The second linked ray is within its star. -/
theorem q_lt : q < s₂.1 := RawConstellation.lt_of_rayRef H.second H.right

/-- A ray with a selected colour is not the erasing term. -/
theorem ne_erased {x : Term σ} (hx : HasSelectedColour S x) : x ≠ e :=
  fun h => H.erased (h ▸ hx)

/-- **Down: a ray of the merged constellation other than `e` is a ray of `Ψ`.** -/
theorem rayRef_down {a : Nat × Nat} {v : Term σ}
    (h : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef a.1 a.2 = some v)
    (hv : v ≠ e) : Ψ.rayRef (mergeDown s₁.1 i₁ i₂ a).1 (mergeDown s₁.1 i₁ i₂ a).2 = some v := by
  obtain ⟨j, t⟩ := a
  by_cases hj₂ : j = i₂
  · subst hj₂
    rw [rayRef_merge_removed] at h
    cases h
  by_cases hj₁ : j = i₁
  · subst hj₁
    simp only [mergeDown, ↓reduceIte]
    by_cases ht : t < s₁.1
    · simp only [ht, ↓reduceIte]
      by_cases htp : t = p
      · subst htp
        rw [rayRef_merge_left_erased H.ne ht] at h
        exact absurd (Option.some.inj h).symm hv
      · rwa [rayRef_merge_left H.first H.ne ht htp] at h
    · simp only [ht, ↓reduceIte]
      by_cases htq : t - s₁.1 = q
      · rw [rayRef_merge_merged H.ne] at h
        by_cases hb : t < s₁.1 + s₂.1
        · rw [dite_eq_left hb] at h
          simp [RawStar.mergeErasing, ht, htq] at h
          exact absurd h hv.symm
        · rw [dite_eq_right hb] at h
          cases h
      · rwa [rayRef_merge_right H.second H.ne ht htq] at h
  · simp only [mergeDown, hj₁, ↓reduceIte]
    rwa [rayRef_merge_other hj₁ hj₂] at h

/-- **Up: a ray of `Ψ` other than the two linked ones is a ray of the merged constellation.** -/
theorem rayRef_up {a : Nat × Nat} {v : Term σ} (h : Ψ.rayRef a.1 a.2 = some v)
    (hp : a ≠ (i₁, p)) (hq : a ≠ (i₂, q)) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef (mergeUp s₁.1 i₁ i₂ a).1
      (mergeUp s₁.1 i₁ i₂ a).2 = some v := by
  obtain ⟨j, t⟩ := a
  by_cases hj₂ : j = i₂
  · subst hj₂
    simp only [mergeUp, ↓reduceIte]
    rw [rayRef_merge_right H.second H.ne (by omega) (by
      intro h'
      exact hq (by rw [show t = q by omega]))]
    rwa [show s₁.1 + t - s₁.1 = t by omega]
  · simp only [mergeUp, hj₂, ↓reduceIte]
    by_cases hj₁ : j = i₁
    · subst hj₁
      rw [rayRef_merge_left H.first H.ne (RawConstellation.lt_of_rayRef H.first h)
        (fun h' => hp (Prod.ext rfl h'))]
      exact h
    · rwa [rayRef_merge_other hj₁ hj₂]

/-- **The down map is injective on the rays of the merged constellation.** -/
theorem down_injective {a b : Nat × Nat} {v w : Term σ}
    (ha : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef a.1 a.2 = some v)
    (hb : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).rayRef b.1 b.2 = some w)
    (h : mergeDown s₁.1 i₁ i₂ a = mergeDown s₁.1 i₁ i₂ b) : a = b := by
  obtain ⟨j, t⟩ := a
  obtain ⟨k, u⟩ := b
  have hj : j ≠ i₂ := fun e' => by subst e'; rw [rayRef_merge_removed] at ha; cases ha
  have hk : k ≠ i₂ := fun e' => by subst e'; rw [rayRef_merge_removed] at hb; cases hb
  have hne := H.ne
  unfold mergeDown at h
  by_cases hj₁ : j = i₁ <;> by_cases hk₁ : k = i₁ <;> by_cases ht : t < s₁.1 <;>
    by_cases hu : u < s₁.1 <;> simp only [hj₁, hk₁, ht, hu, ↓reduceIte, Prod.mk.injEq] at h
  all_goals (simp only [Prod.mk.injEq]; first | omega | exact h.1.elim)

/-- **The up map is injective on the rays of `Ψ`.** -/
theorem up_injective {a b : Nat × Nat} {v w : Term σ} (ha : Ψ.rayRef a.1 a.2 = some v)
    (hb : Ψ.rayRef b.1 b.2 = some w)
    (h : mergeUp s₁.1 i₁ i₂ a = mergeUp s₁.1 i₁ i₂ b) : a = b := by
  obtain ⟨j, t⟩ := a
  obtain ⟨k, u⟩ := b
  have hne := H.ne
  have lt₁ : ∀ {x : Nat} {y : Term σ}, Ψ.rayRef i₁ x = some y → x < s₁.1 :=
    fun hx => RawConstellation.lt_of_rayRef H.first hx
  unfold mergeUp at h
  by_cases hj : j = i₂ <;> by_cases hk : k = i₂ <;>
    simp only [hj, hk, ↓reduceIte, Prod.mk.injEq] at h <;> simp only [Prod.mk.injEq]
  · omega
  · subst hj
    obtain ⟨rfl, rfl⟩ := h
    have := lt₁ hb
    omega
  · subst hk
    obtain ⟨rfl, rfl⟩ := h
    have := lt₁ ha
    omega
  · exact h

/-- **The merged constellation keeps at most one partner.** -/
theorem atMostOnePartner_merge (h : Ψ.AtMostOnePartner S) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).AtMostOnePartner S := by
  rw [RawConstellation.atMostOnePartner_iff_refs] at h ⊢
  intro a b c v w w' ha hb hc hw hw'
  exact H.down_injective hb hc (h _ _ _ v w w' (H.rayRef_down ha (H.ne_erased hw.1))
    (H.rayRef_down hb (H.ne_erased hw.2.1)) (H.rayRef_down hc (H.ne_erased hw'.2.1)) hw hw')

/-- **And conversely**, as the two merged rays are each other's only partners. -/
theorem atMostOnePartner_of_merge
    (h : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).AtMostOnePartner S) :
    Ψ.AtMostOnePartner S := by
  rw [RawConstellation.atMostOnePartner_iff_refs] at h ⊢
  intro a b c v w w' ha hb hc hw hw'
  by_cases hap : a = (i₁, p)
  · subst hap
    obtain rfl : v = v₁ := Option.some.inj (ha.symm.trans H.left)
    rw [H.only_left b w hb hw, H.only_left c w' hc hw']
  by_cases haq : a = (i₂, q)
  · subst haq
    obtain rfl : v = v₂ := Option.some.inj (ha.symm.trans H.right)
    rw [H.only_right b w hb hw, H.only_right c w' hc hw']
  have avoid : ∀ (x : Nat × Nat) (y : Term σ), Ψ.rayRef x.1 x.2 = some y → Dual S v y →
      x ≠ (i₁, p) ∧ x ≠ (i₂, q) := by
    intro x y hx hy
    refine ⟨fun e' => ?_, fun e' => ?_⟩
    · subst e'
      obtain rfl : y = v₁ := Option.some.inj (hx.symm.trans H.left)
      exact haq (H.only_left a v ha hy.symm)
    · subst e'
      obtain rfl : y = v₂ := Option.some.inj (hx.symm.trans H.right)
      exact hap (H.only_right a v ha hy.symm)
  obtain ⟨hb₁, hb₂⟩ := avoid b w hb hw
  obtain ⟨hc₁, hc₂⟩ := avoid c w' hc hw'
  exact H.up_injective hb hc (h _ _ _ v w w' (H.rayRef_up ha hap haq) (H.rayRef_up hb hb₁ hb₂)
    (H.rayRef_up hc hc₁ hc₂) hw hw')

omit H in
/-- The star a star of `Ψ` goes to. -/
theorem mergeUp_fst (a : Nat × Nat) :
    (mergeUp s₁.1 i₁ i₂ a).1 = if a.1 = i₂ then i₁ else a.1 := by
  unfold mergeUp
  by_cases h : a.1 = i₂ <;> simp [h]

/-- **A traversal of the merged constellation comes from one of `Ψ`.** -/
theorem exists_down
    (d : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S) :
    ∃ d₀ : DependencyDart Ψ S, d₀.tailRef = mergeDown s₁.1 i₁ i₂ d.tailRef ∧
      d₀.headRef = mergeDown s₁.1 i₁ i₂ d.headRef := by
  obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
  exact DependencyDart.exists_of_linked (H.rayRef_down hv (H.ne_erased hd.1))
    (H.rayRef_down hw (H.ne_erased hd.2.1)) hd

/-- **A traversal of `Ψ` that avoids the merged link goes to one of the merged constellation.** -/
theorem exists_up (d : DependencyDart Ψ S) (h₁ : d.tailRef ≠ (i₁, p)) (h₂ : d.tailRef ≠ (i₂, q))
    (h₃ : d.headRef ≠ (i₁, p)) (h₄ : d.headRef ≠ (i₂, q)) :
    ∃ d' : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S,
      d'.tailRef = mergeUp s₁.1 i₁ i₂ d.tailRef ∧ d'.headRef = mergeUp s₁.1 i₁ i₂ d.headRef := by
  obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
  exact DependencyDart.exists_of_linked (H.rayRef_up hv h₁ h₂) (H.rayRef_up hw h₃ h₄) hd

/-- **The traversal of the merged link**, from `i₁` to `i₂`. -/
theorem exists_link :
    ∃ κ : DependencyDart Ψ S, κ.tailRef = (i₁, p) ∧ κ.headRef = (i₂, q) :=
  DependencyDart.exists_of_linked H.left H.right H.dual

/-- **And back.** -/
theorem exists_link_back :
    ∃ κ : DependencyDart Ψ S, κ.tailRef = (i₂, q) ∧ κ.headRef = (i₁, p) :=
  DependencyDart.exists_of_linked H.right H.left H.dual.symm

/-- **The merged constellation has no link at an erased position.** -/
theorem not_erased_left
    (d : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S) :
    d.tailRef ≠ (i₁, p) ∧ d.headRef ≠ (i₁, p) := by
  obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
  have he := rayRef_merge_left_erased (e := e) (Ψ := Ψ) (s₂ := s₂) (q := q) H.ne H.p_lt
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at hv
    exact H.ne_erased hd.1 (Option.some.inj (hv.symm.trans he))
  · rw [h] at hw
    exact H.ne_erased hd.2.1 (Option.some.inj (hw.symm.trans he))

/-- **Nor at the other erased position.** -/
theorem not_erased_right
    (d : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S) :
    d.tailRef ≠ (i₁, s₁.1 + q) ∧ d.headRef ≠ (i₁, s₁.1 + q) := by
  obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
  have he := rayRef_merge_right_erased (e := e) (Ψ := Ψ) (s₁ := s₁) (p := p) H.ne H.q_lt
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at hv
    exact H.ne_erased hd.1 (Option.some.inj (hv.symm.trans he))
  · rw [h] at hw
    exact H.ne_erased hd.2.1 (Option.some.inj (hw.symm.trans he))

/-- **Lifting a walk of the merged constellation to `Ψ`**: each traversal by the one it comes
from, with the merged link inserted where the walk passes from one half of the merged star to the
other. -/
theorem walk_lift
    {t' l' : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S}
    (w : DependencyWalk t' l') :
    ∀ t : DependencyDart Ψ S, t.tailRef = mergeDown s₁.1 i₁ i₂ t'.tailRef →
      t.headRef = mergeDown s₁.1 i₁ i₂ t'.headRef →
      ∃ l : DependencyDart Ψ S, l.headRef = mergeDown s₁.1 i₁ i₂ l'.headRef ∧
        DependencyWalk t l := by
  induction w with
  | single => exact fun t _ h₂ => ⟨t, h₂, .single _⟩
  | @cons t' u' l' chain forward _ ih =>
      intro t ht₁ ht₂
      obtain ⟨u, hu₁, hu₂⟩ := H.exists_down u'
      obtain ⟨l, hl, wl⟩ := ih u hu₁ hu₂
      refine ⟨l, hl, ?_⟩
      have hc : u'.tailRef.1 = t'.headRef.1 := chain
      obtain ⟨vt, wt, -, hwt, -⟩ := t'.linkedRefs
      obtain ⟨vu, -, hvu, -, -⟩ := u'.linkedRefs
      by_cases hs : (mergeDown s₁.1 i₁ i₂ u'.tailRef).1 = (mergeDown s₁.1 i₁ i₂ t'.headRef).1
      · refine .cons ?_ ?_ wl
        · show u.tailRef.1 = t.headRef.1
          rw [hu₁, ht₂]
          exact hs
        · rw [DependencyDart.reverses_iff, hu₁, hu₂, ht₁, ht₂]
          rintro ⟨e₁, e₂⟩
          exact forward (DependencyDart.reverses_iff.mpr
            ⟨H.down_injective hvu hwt e₁, H.down_injective (u'.linkedRefs.choose_spec.choose_spec.2.1)
              (t'.linkedRefs.choose_spec.choose_spec.1) e₂⟩)
      · -- the walk crosses the merged star from one half to the other
        have hj : t'.headRef.1 = i₁ := by
          refine Classical.byContradiction fun hj => hs ?_
          rw [mergeDown_other hj, mergeDown_other (by rw [hc]; exact hj), hc]
        have hj' : u'.tailRef.1 = i₁ := hc.trans hj
        have nt := H.not_erased_left t'
        have nt' := H.not_erased_right t'
        have nu := H.not_erased_left u'
        have nu' := H.not_erased_right u'
        by_cases hx : t'.headRef.2 < s₁.1 <;> by_cases hy : u'.tailRef.2 < s₁.1
        · exact absurd (by rw [mergeDown_left hj hx, mergeDown_left hj' hy]) hs
        · rw [mergeDown_left hj hx] at ht₂
          rw [mergeDown_right hj' hy] at hu₁
          obtain ⟨κ, hκ₁, hκ₂⟩ := H.exists_link
          refine .cons (u := κ) ?_ ?_ (.cons ?_ ?_ wl)
          · show κ.tailRef.1 = t.headRef.1
            rw [hκ₁, ht₂]
          · rw [DependencyDart.reverses_iff, hκ₁, ht₂]
            rintro ⟨e₁, -⟩
            exact nt.2 (Prod.ext hj (by have := congrArg Prod.snd e₁; simp only at this; omega))
          · show u.tailRef.1 = κ.headRef.1
            rw [hu₁, hκ₂]
          · rw [DependencyDart.reverses_iff, hu₁, hκ₂]
            rintro ⟨e₁, -⟩
            exact nu'.1 (Prod.ext hj' (by have := congrArg Prod.snd e₁; simp only at this; omega))
        · rw [mergeDown_right hj hx] at ht₂
          rw [mergeDown_left hj' hy] at hu₁
          obtain ⟨κ, hκ₁, hκ₂⟩ := H.exists_link_back
          refine .cons (u := κ) ?_ ?_ (.cons ?_ ?_ wl)
          · show κ.tailRef.1 = t.headRef.1
            rw [hκ₁, ht₂]
          · rw [DependencyDart.reverses_iff, hκ₁, ht₂]
            rintro ⟨e₁, -⟩
            exact nt'.2 (Prod.ext hj (by have := congrArg Prod.snd e₁; simp only at this; omega))
          · show u.tailRef.1 = κ.headRef.1
            rw [hu₁, hκ₂]
          · rw [DependencyDart.reverses_iff, hu₁, hκ₂]
            rintro ⟨e₁, -⟩
            exact nu.1 (Prod.ext hj' (by have := congrArg Prod.snd e₁; simpa using this))
        · exact absurd (by rw [mergeDown_right hj hx, mergeDown_right hj' hy]) hs

/-- **Merging keeps acyclicity**: a closed walk of the merged constellation lifts to one of `Ψ`,
closed with the merged link if it starts and ends in different halves of the merged star. -/
theorem dependencyAcyclic_merge (h : DependencyAcyclic Ψ S) :
    DependencyAcyclic (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S := by
  intro t' l' w hcl
  obtain ⟨t, ht₁, ht₂⟩ := H.exists_down t'
  obtain ⟨l, hl, wl⟩ := H.walk_lift w t ht₁ ht₂
  have hcl' : l'.headRef.1 = t'.tailRef.1 := hcl
  by_cases heq : l.head = t.tail
  · exact h t l wl heq
  have hj : l'.headRef.1 = i₁ := by
    refine Classical.byContradiction fun hj => heq ?_
    show l.headRef.1 = t.tailRef.1
    rw [hl, ht₁, mergeDown_other hj, mergeDown_other (by rw [← hcl']; exact hj), hcl']
  have hj' : t'.tailRef.1 = i₁ := hcl'.symm.trans hj
  have nl := H.not_erased_left l'
  have nl' := H.not_erased_right l'
  have hl₁ : l.head = l.headRef.1 := rfl
  have ht₀ : t.tail = t.tailRef.1 := rfl
  by_cases hx : l'.headRef.2 < s₁.1 <;> by_cases hy : t'.tailRef.2 < s₁.1
  · exact heq (by rw [hl₁, ht₀, hl, ht₁, mergeDown_left hj hx, mergeDown_left hj' hy])
  · rw [mergeDown_left hj hx] at hl
    rw [mergeDown_right hj' hy] at ht₁
    obtain ⟨κ, hκ₁, hκ₂⟩ := H.exists_link
    refine h t κ (wl.snoc ?_ ?_) ?_
    · show κ.tailRef.1 = l.headRef.1
      rw [hκ₁, hl]
    · rw [DependencyDart.reverses_iff, hκ₁, hl]
      rintro ⟨e₁, -⟩
      exact nl.2 (Prod.ext hj (by have := congrArg Prod.snd e₁; simp only at this; omega))
    · show κ.headRef.1 = t.tailRef.1
      rw [hκ₂, ht₁]
  · rw [mergeDown_right hj hx] at hl
    rw [mergeDown_left hj' hy] at ht₁
    obtain ⟨κ, hκ₁, hκ₂⟩ := H.exists_link_back
    refine h t κ (wl.snoc ?_ ?_) ?_
    · show κ.tailRef.1 = l.headRef.1
      rw [hκ₁, hl]
    · rw [DependencyDart.reverses_iff, hκ₁, hl]
      rintro ⟨e₁, -⟩
      exact nl'.2 (Prod.ext hj (by have := congrArg Prod.snd e₁; simp only at this; omega))
    · show κ.headRef.1 = t.tailRef.1
      rw [hκ₂, ht₁]
  · exact heq (by rw [hl₁, ht₀, hl, ht₁, mergeDown_right hj hx, mergeDown_right hj' hy])

/-- A traversal **of the merged link**. -/
def IsLink (d : DependencyDart Ψ S) : Prop := d.tailRef = (i₁, p) ∨ d.tailRef = (i₂, q)

/-- **A traversal leaving by the first linked ray arrives by the second.** -/
theorem head_of_tail_left {d : DependencyDart Ψ S} (h : d.tailRef = (i₁, p)) :
    d.headRef = (i₂, q) := by
  obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
  rw [h] at hv
  obtain rfl : v = v₁ := Option.some.inj (hv.symm.trans H.left)
  exact H.only_left _ w hw hd

/-- **And conversely.** -/
theorem head_of_tail_right {d : DependencyDart Ψ S} (h : d.tailRef = (i₂, q)) :
    d.headRef = (i₁, p) := by
  obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
  rw [h] at hv
  obtain rfl : v = v₂ := Option.some.inj (hv.symm.trans H.right)
  exact H.only_right _ w hw hd

/-- **A traversal not of the merged link avoids its rays.** -/
theorem avoids {d : DependencyDart Ψ S} (hd : ¬ IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) d) :
    d.tailRef ≠ (i₁, p) ∧ d.tailRef ≠ (i₂, q) ∧ d.headRef ≠ (i₁, p) ∧ d.headRef ≠ (i₂, q) := by
  obtain ⟨v, w, hv, hw, hvw⟩ := d.linkedRefs
  refine ⟨fun h => hd (.inl h), fun h => hd (.inr h), fun h => ?_, fun h => ?_⟩
  · rw [h] at hw
    obtain rfl : w = v₁ := Option.some.inj (hw.symm.trans H.left)
    exact hd (.inr (H.only_left _ v hv hvw.symm))
  · rw [h] at hw
    obtain rfl : w = v₂ := Option.some.inj (hw.symm.trans H.right)
    exact hd (.inl (H.only_right _ v hv hvw.symm))

/-- The stars at the two ends of the merged link both go to `i₁`. -/
theorem link_ends {d : DependencyDart Ψ S} (hd : IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) d) :
    (if d.tail = i₂ then i₁ else d.tail) = i₁ ∧ (if d.head = i₂ then i₁ else d.head) = i₁ ∧
      d.tail ≠ d.head := by
  have hne := H.ne
  have ht : d.tail = d.tailRef.1 := rfl
  have hh : d.head = d.headRef.1 := rfl
  rcases hd with h | h
  · rw [ht, hh, h, H.head_of_tail_left h]
    simp [hne]
  · rw [ht, hh, h, H.head_of_tail_right h]
    simp [hne, Ne.symm hne]

/-- **Projecting a walk of `Ψ` to the merged constellation**, deleting the traversals of the
merged link. From a traversal not of the link, the projection starts at its image; from one of the
link, the walk is that traversal alone or continues with one that is not, whose image starts the
projection. Either way the projection ends where the walk does, up to the merge. -/
theorem walk_delete {t l : DependencyDart Ψ S} (w : DependencyWalk t l) :
    (¬ IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) t →
      ∀ t' : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S,
        t'.tailRef = mergeUp s₁.1 i₁ i₂ t.tailRef → t'.headRef = mergeUp s₁.1 i₁ i₂ t.headRef →
        ∃ l' : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S,
          l'.head = (if l.head = i₂ then i₁ else l.head) ∧ DependencyWalk t' l') ∧
    (IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) t → l = t ∨
      ∃ u : DependencyDart Ψ S, ¬ IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) u ∧
        u.tail = t.head ∧ u.tail ≠ t.tail ∧
        ∀ u' : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S,
          u'.tailRef = mergeUp s₁.1 i₁ i₂ u.tailRef →
          u'.headRef = mergeUp s₁.1 i₁ i₂ u.headRef →
          ∃ l' : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S,
            l'.head = (if l.head = i₂ then i₁ else l.head) ∧ DependencyWalk u' l') := by
  have hhead : ∀ (d : DependencyDart Ψ S)
      (d' : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S),
      d'.headRef = mergeUp s₁.1 i₁ i₂ d.headRef → d'.head = if d.head = i₂ then i₁ else d.head :=
    fun d d' h => (congrArg Prod.fst h).trans (mergeUp_fst _)
  have htail : ∀ (d : DependencyDart Ψ S)
      (d' : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S),
      d'.tailRef = mergeUp s₁.1 i₁ i₂ d.tailRef → d'.tail = if d.tail = i₂ then i₁ else d.tail :=
    fun d d' h => (congrArg Prod.fst h).trans (mergeUp_fst _)
  induction w with
  | single t =>
      exact ⟨fun _ t' _ h₂ => ⟨t', hhead t t' h₂, .single _⟩, fun _ => .inl rfl⟩
  | @cons t u l chain forward _ ih =>
      obtain ⟨ihA, ihB⟩ := ih
      -- a traversal following one of the merged link is not one
      have next : IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) t →
          ¬ IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) u := by
        intro ht hu
        have hne := H.ne
        have hc : u.tailRef.1 = t.headRef.1 := chain
        apply forward
        rw [DependencyDart.reverses_iff]
        rcases ht with ht | ht <;> rcases hu with hu | hu
        · rw [hu, H.head_of_tail_left ht] at hc
          exact absurd hc hne
        · exact ⟨hu.trans (H.head_of_tail_left ht).symm, (H.head_of_tail_right hu).trans ht.symm⟩
        · exact ⟨hu.trans (H.head_of_tail_right ht).symm, (H.head_of_tail_left hu).trans ht.symm⟩
        · rw [hu, H.head_of_tail_right ht] at hc
          exact absurd hc (Ne.symm hne)
      refine ⟨fun ht t' ht₁ ht₂ => ?_, fun ht => .inr ⟨u, next ht, chain, ?_, ihA (next ht)⟩⟩
      · obtain ⟨a₁, a₂, a₃, a₄⟩ := H.avoids ht
        by_cases hu : IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) u
        · obtain ⟨hu₁, hu₂, hu₃⟩ := H.link_ends hu
          rcases ihB hu with rfl | ⟨v, hv, hvu, hvu', cont⟩
          · refine ⟨t', ?_, .single _⟩
            rw [hhead t t' ht₂, ← chain, hu₁, hu₂]
          · obtain ⟨b₁, b₂, b₃, b₄⟩ := H.avoids hv
            obtain ⟨v', hv₁, hv₂⟩ := H.exists_up v b₁ b₂ b₃ b₄
            obtain ⟨l', hl', wl'⟩ := cont v' hv₁ hv₂
            refine ⟨l', hl', .cons ?_ ?_ wl'⟩
            · rw [htail v v' hv₁, hhead t t' ht₂, hvu, ← chain, hu₁, hu₂]
            · rw [DependencyDart.reverses_iff, hv₁, ht₂]
              rintro ⟨e₁, -⟩
              obtain ⟨_, _, hx, -, -⟩ := v.linkedRefs
              obtain ⟨_, _, -, hy, -⟩ := t.linkedRefs
              have := congrArg Prod.fst (H.up_injective hx hy e₁)
              exact hvu' (this.trans chain.symm)
        · obtain ⟨b₁, b₂, b₃, b₄⟩ := H.avoids hu
          obtain ⟨u', hu₁, hu₂⟩ := H.exists_up u b₁ b₂ b₃ b₄
          obtain ⟨l', hl', wl'⟩ := ihA hu u' hu₁ hu₂
          refine ⟨l', hl', .cons ?_ ?_ wl'⟩
          · rw [htail u u' hu₁, hhead t t' ht₂, chain]
          · rw [DependencyDart.reverses_iff, hu₁, hu₂, ht₁, ht₂]
            rintro ⟨e₁, e₂⟩
            obtain ⟨_, _, hx, hx', -⟩ := u.linkedRefs
            obtain ⟨_, _, hy, hy', -⟩ := t.linkedRefs
            exact forward (DependencyDart.reverses_iff.mpr
              ⟨H.up_injective hx hy' e₁, H.up_injective hx' hy e₂⟩)
      · obtain ⟨-, -, hne'⟩ := H.link_ends ht
        rw [chain]
        exact Ne.symm hne'

/-- **Merging reflects acyclicity**: a closed walk of `Ψ` projects to one of the merged
constellation. -/
theorem dependencyAcyclic_of_merge
    (h : DependencyAcyclic (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S) :
    DependencyAcyclic Ψ S := by
  intro t l w hcl
  have hup : ∀ (d : DependencyDart Ψ S)
      (d' : DependencyDart (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) S),
      d'.tailRef = mergeUp s₁.1 i₁ i₂ d.tailRef → d'.tail = if d.tail = i₂ then i₁ else d.tail :=
    fun d d' h => (congrArg Prod.fst h).trans (mergeUp_fst _)
  by_cases ht : IsLink (i₁ := i₁) (i₂ := i₂) (p := p) (q := q) t
  · obtain ⟨ht₁, ht₂, ht₃⟩ := H.link_ends ht
    rcases (H.walk_delete w).2 ht with rfl | ⟨u, hu, hut, -, cont⟩
    · exact ht₃ hcl.symm
    · obtain ⟨b₁, b₂, b₃, b₄⟩ := H.avoids hu
      obtain ⟨u', hu₁, hu₂⟩ := H.exists_up u b₁ b₂ b₃ b₄
      obtain ⟨l', hl', wl'⟩ := cont u' hu₁ hu₂
      exact h u' l' wl' (by rw [hl', hup u u' hu₁, hcl, hut, ht₁, ht₂])
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := H.avoids ht
    obtain ⟨t', ht₁, ht₂⟩ := H.exists_up t a₁ a₂ a₃ a₄
    obtain ⟨l', hl', wl'⟩ := (H.walk_delete w).1 ht t' ht₁ ht₂
    exact h t' l' wl' (by rw [hl', hup t t' ht₁, hcl])

/-- **The merged constellation is located where `Ψ` is**: its rays with a selected colour are rays
of `Ψ`. -/
theorem locatedAt {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop} (h : Λ.LocatedAt L S Ψ) :
    Λ.LocatedAt L S (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) := by
  intro j r hr
  obtain ⟨r₀, -, hv⟩ := RawConstellation.exists_ray_of_rayRef
    (H.rayRef_down (a := (j, r.index.val)) r.rayRef_eq (H.ne_erased hr))
  rw [← hv] at hr ⊢
  exact h r₀ hr

/-- **And has bounded support when `Ψ` has.** -/
theorem supportBelow {N : Nat} (h : Ψ.SupportBelow N) :
    (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).SupportBelow N := by
  intro j hj
  unfold RawConstellation.replaceTwo at hj
  by_cases h₂ : j = i₂
  · simp [h₂] at hj
  · by_cases h₁ : j = i₁
    · subst h₁
      exact h _ (by rw [H.first]; rfl)
    · simp only [h₂, h₁, ↓reduceIte] at hj
      exact h j hj

/-- **Conversely.** -/
theorem supportBelow_of_merge {N : Nat}
    (h : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).SupportBelow N) :
    Ψ.SupportBelow (N + i₂ + 1) := by
  intro j hj
  by_cases h₂ : j = i₂
  · omega
  · by_cases h₁ : j = i₁
    · have := h j (by simp [RawConstellation.replaceTwo, h₁, H.ne])
      omega
    · have := h j (by simpa [RawConstellation.replaceTwo, h₂, h₁] using hj)
      omega

/-- **The linear constellations do not see a merge**, for a located `Ψ`: at most one partner and
acyclicity are kept both ways, and finitely many classes are acyclicity for both
(`RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic`). -/
theorem linearConstellations_iff {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop}
    (hl : Λ.LocatedAt L S Ψ) :
    LinearConstellations S Ψ ↔
      LinearConstellations S (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)) := by
  constructor
  · rintro ⟨⟨N, hN⟩, hone, hf⟩
    have hone' : (Ψ.replaceTwo i₁ i₂ (RawStar.mergeErasing e s₁ p s₂ q)).AtMostOnePartner S :=
      H.atMostOnePartner_merge hone
    refine ⟨⟨N, H.supportBelow hN⟩, hone', ?_⟩
    rw [RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic (H.supportBelow hN)
      hone' (Locations.LocatedAt.renamingLinked (H.locatedAt hl))]
    exact H.dependencyAcyclic_merge
      ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN hone
        (Locations.LocatedAt.renamingLinked hl)).mp hf)
  · rintro ⟨⟨N, hN⟩, hone, hf⟩
    have hone' : Ψ.AtMostOnePartner S := H.atMostOnePartner_of_merge hone
    refine ⟨⟨_, H.supportBelow_of_merge hN⟩, hone', ?_⟩
    rw [RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic
      (H.supportBelow_of_merge hN) hone' (Locations.LocatedAt.renamingLinked hl)]
    exact H.dependencyAcyclic_of_merge
      ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN hone
        (Locations.LocatedAt.renamingLinked (H.locatedAt hl))).mp hf)

end MergeSetup

end Merge

/-! ## Constellations with the same links -/

section SameLinks

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Two references of `R` are linked**: their rays are dual. -/
def RawConstellation.LinkedRefs (R : RawConstellation σ) (S : Bool → Nat → Prop) (a b : Nat × Nat) :
    Prop :=
  ∃ v w, R.rayRef a.1 a.2 = some v ∧ R.rayRef b.1 b.2 = some w ∧ Dual S v w

/-- **At most one partner is a property of the links.** -/
theorem RawConstellation.atMostOnePartner_iff_linked :
    R.AtMostOnePartner S ↔ ∀ a b c, R.LinkedRefs S a b → R.LinkedRefs S a c → b = c := by
  rw [RawConstellation.atMostOnePartner_iff_refs]
  constructor
  · rintro h a b c ⟨v, w, ha, hb, hw⟩ ⟨v', w', ha', hc, hw'⟩
    have e₀ : v' = v := Option.some.inj (ha'.symm.trans ha)
    exact h a b c v w w' ha hb hc hw (e₀ ▸ hw')
  · intro h a b c v w w' ha hb hc hw hw'
    exact h a b c ⟨v, w, ha, hb, hw⟩ ⟨v, w', ha, hc, hw'⟩

/-- **The linear constellations are a property of the links**, for located constellations with the
same occurrences. -/
theorem linearConstellations_iff_of_linked {Loc : Type} {Λ : Locations σ Loc} {L L' : Loc → Prop}
    (hl : Λ.LocatedAt L S R) (hl' : Λ.LocatedAt L' S R')
    (hocc : ∀ i, (R i).isSome = (R' i).isSome) (hlink : ∀ a b, R.LinkedRefs S a b ↔ R'.LinkedRefs S a b) :
    LinearConstellations S R ↔ LinearConstellations S R' := by
  have hsb : ∀ N, R.SupportBelow N ↔ R'.SupportBelow N := fun N =>
    ⟨fun h i hi => h i (by rw [hocc]; exact hi), fun h i hi => h i (by rw [← hocc]; exact hi)⟩
  have hone : R.AtMostOnePartner S ↔ R'.AtMostOnePartner S := by
    rw [RawConstellation.atMostOnePartner_iff_linked, RawConstellation.atMostOnePartner_iff_linked]
    exact ⟨fun h a b c h₁ h₂ => h a b c ((hlink a b).mpr h₁) ((hlink a c).mpr h₂),
      fun h a b c h₁ h₂ => h a b c ((hlink a b).mp h₁) ((hlink a c).mp h₂)⟩
  have hacyc : DependencyAcyclic R S ↔ DependencyAcyclic R' S :=
    ⟨DependencyAcyclic.of_sameRefs fun a b v w ha hb hd => (hlink a b).mpr ⟨v, w, ha, hb, hd⟩,
      DependencyAcyclic.of_sameRefs fun a b v w ha hb hd => (hlink a b).mp ⟨v, w, ha, hb, hd⟩⟩
  constructor
  · rintro ⟨⟨N, hN⟩, h₁, hf⟩
    have h₁' : R'.AtMostOnePartner S := hone.mp h₁
    refine ⟨⟨N, (hsb N).mp hN⟩, h₁', ?_⟩
    rw [RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic ((hsb N).mp hN) h₁'
      (Locations.LocatedAt.renamingLinked hl')]
    exact hacyc.mp ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN h₁
      (Locations.LocatedAt.renamingLinked hl)).mp hf)
  · rintro ⟨⟨N, hN⟩, h₁, hf⟩
    have h₁' : R.AtMostOnePartner S := hone.mpr h₁
    refine ⟨⟨N, (hsb N).mpr hN⟩, h₁', ?_⟩
    rw [RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic ((hsb N).mpr hN) h₁'
      (Locations.LocatedAt.renamingLinked hl)]
    exact hacyc.mpr ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN h₁
      (Locations.LocatedAt.renamingLinked hl')).mp hf)

/-- **The rays of a constellation with its rays mapped.** -/
theorem RawConstellation.rayRef_mapRays (f : Term σ → Term σ) (R : RawConstellation σ) (i t : Nat) :
    (R.mapRays f).rayRef i t = (R.rayRef i t).map f := by
  unfold RawConstellation.rayRef RawConstellation.mapRays
  cases R i with
  | none => rfl
  | some s =>
      by_cases h : t < s.1
      · simp [h, RawStar.mapRays]
      · simp [h, RawStar.mapRays]

/-- **The rays of a union.** -/
theorem RawConstellation.rayRef_disjointUnion (Φ Ψ : RawConstellation σ) (k t : Nat) :
    (Φ.disjointUnion Ψ).rayRef k t =
      if k % 2 = 0 then Φ.rayRef (k / 2) t else Ψ.rayRef (k / 2) t := by
  by_cases hk : k % 2 = 0
  · simp [RawConstellation.rayRef, RawConstellation.disjointUnion, hk]
  · simp [RawConstellation.rayRef, RawConstellation.disjointUnion, hk]

/-- **Merging in the right side of a union** is merging in the union. -/
theorem RawConstellation.disjointUnion_replaceTwo (Φ Ψ : RawConstellation σ) (i₁ i₂ : Nat)
    (m : RawStar σ) :
    (Φ.disjointUnion Ψ).replaceTwo (2 * i₁ + 1) (2 * i₂ + 1) m =
      Φ.disjointUnion (Ψ.replaceTwo i₁ i₂ m) := by
  funext k
  unfold RawConstellation.replaceTwo RawConstellation.disjointUnion
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have h₁ : 2 * j ≠ 2 * i₁ + 1 := by omega
    have h₂ : 2 * j ≠ 2 * i₂ + 1 := by omega
    have e₁ : 2 * j % 2 = 0 := by omega
    have e₂ : 2 * j / 2 = j := by omega
    simp only [h₁, h₂, e₁, e₂, ↓reduceIte]
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    have e₁ : (2 * j + 1) % 2 = 1 := by omega
    have e₂ : (2 * j + 1) / 2 = j := by omega
    have f₁ : (2 * j + 1 = 2 * i₁ + 1) = (j = i₁) := propext (by omega)
    have f₂ : (2 * j + 1 = 2 * i₂ + 1) = (j = i₂) := propext (by omega)
    simp only [e₁, e₂, f₁, f₂, Nat.one_ne_zero, ↓reduceIte]

end SameLinks

/-! ## Counting occurrences -/

section Count

/-- **The occurrences of `R` below `N`.** -/
def RawConstellation.occCount (R : RawConstellation σ) (N : Nat) : Nat :=
  ((List.range N).filter fun i => (R i).isSome).length

/-- Filtering by a smaller predicate keeps fewer elements. -/
private theorem filter_length_le {f g : Nat → Bool} (hle : ∀ i, g i = true → f i = true) :
    ∀ N, ((List.range N).filter g).length ≤ ((List.range N).filter f).length
  | 0 => by simp
  | N + 1 => by
      have ih := filter_length_le hle N
      rw [List.range_succ, List.filter_append, List.filter_append, List.length_append,
        List.length_append]
      cases hg : g N <;> cases hf : f N <;> simp [hg, hf] <;> try omega
      exact absurd (hle N hg) (by rw [hf]; decide)

/-- Strictly fewer, when the two differ below the bound. -/
private theorem filter_length_lt {f g : Nat → Bool} (hle : ∀ i, g i = true → f i = true)
    {k : Nat} (hg : g k = false) (hf : f k = true) :
    ∀ {N}, k < N → ((List.range N).filter g).length < ((List.range N).filter f).length
  | 0, h => absurd h (Nat.not_lt_zero k)
  | N + 1, h => by
      rw [List.range_succ, List.filter_append, List.filter_append, List.length_append,
        List.length_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
      · have ih := filter_length_lt hle hg hf h'
        cases hg' : g N <;> cases hf' : f N <;> simp [hg', hf'] <;> try omega
        exact absurd (hle N hg') (by rw [hf']; decide)
      · have := filter_length_le hle k
        simp [hg, hf]
        omega

/-- **A merge removes an occurrence.** -/
theorem RawConstellation.occCount_replaceTwo_lt {Ψ : RawConstellation σ} {i₁ i₂ N : Nat}
    {m : RawStar σ} (hN : Ψ.SupportBelow N) (h₁ : (Ψ i₁).isSome) (h₂ : (Ψ i₂).isSome) :
    (Ψ.replaceTwo i₁ i₂ m).occCount N < Ψ.occCount N := by
  refine filter_length_lt (fun i hi => ?_) (by simp [RawConstellation.replaceTwo]) h₂ (hN i₂ h₂)
  unfold RawConstellation.replaceTwo at hi
  by_cases e₂ : i = i₂
  · simp [e₂] at hi
  · by_cases e₁ : i = i₁
    · rw [e₁]
      exact h₁
    · simpa [e₂, e₁] using hi

end Count

/-! ## Erasing unlinked rays -/

section Erase

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Mapping rays so that every ray that changes is unlinked and becomes unselected keeps the
links.** -/
theorem linkedRefs_iff_of_erase {f : Term σ → Term σ}
    (hray : ∀ a : Nat × Nat, R'.rayRef a.1 a.2 = (R.rayRef a.1 a.2).map f)
    (hf : ∀ (a : Nat × Nat) (v : Term σ), R.rayRef a.1 a.2 = some v →
      f v = v ∨ (¬ HasSelectedColour S (f v) ∧
        ∀ (b : Nat × Nat) (w : Term σ), R.rayRef b.1 b.2 = some w → ¬ Dual S v w))
    (a b : Nat × Nat) : R.LinkedRefs S a b ↔ R'.LinkedRefs S a b := by
  constructor
  · rintro ⟨v, w, ha, hb, hd⟩
    have ev : f v = v := (hf a v ha).resolve_right fun h => h.2 b w hb hd
    have ew : f w = w := (hf b w hb).resolve_right fun h => h.2 a v ha hd.symm
    exact ⟨v, w, by rw [hray, ha]; simp [ev], by rw [hray, hb]; simp [ew], hd⟩
  · rintro ⟨v', w', ha, hb, hd⟩
    rw [hray] at ha hb
    cases ha₀ : R.rayRef a.1 a.2 with
    | none => rw [ha₀] at ha; cases ha
    | some v =>
      cases hb₀ : R.rayRef b.1 b.2 with
      | none => rw [hb₀] at hb; cases hb
      | some w =>
        rw [ha₀] at ha
        rw [hb₀] at hb
        obtain rfl : f v = v' := Option.some.inj ha
        obtain rfl : f w = w' := Option.some.inj hb
        have ev : f v = v := (hf a v ha₀).resolve_right fun h => h.1 hd.1
        have ew : f w = w := (hf b w hb₀).resolve_right fun h => h.1 hd.2.1
        exact ⟨v, w, ha₀, hb₀, by rw [ev, ew] at hd; exact hd⟩

end Erase

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Eliminating foreign sites in the linear universe -/

section LinearElimination

/-- **The linear base at the stable sites** (`LinearConstellations`, #292). -/
abbrev linearBase : PreBehaviour signature := LinearConstellations selectStable

/-- **Erasing the rays at sites outside `M`**: such a ray becomes the uncoloured variable. -/
noncomputable def eraseForeign (M : StableSite → Prop) (t : Term signature) : Term signature := by
  classical
  exact if HasSelectedColour selectStable t ∧ ∃ ℓ, ¬ M ℓ ∧ stableLocations.At ℓ t then .var 0
    else t

variable {M L : StableSite → Prop}

/-- **A variable has no selected colour.** -/
theorem not_selected_var (x : Nat) :
    ¬ HasSelectedColour selectStable (Term.var x : Term signature) := fun h => h

/-- **A ray is kept, or it is at a site outside `M` and becomes the uncoloured variable.** -/
theorem eraseForeign_cases (t : Term signature) :
    (eraseForeign M t = t ∧
        ¬ (HasSelectedColour selectStable t ∧ ∃ ℓ, ¬ M ℓ ∧ stableLocations.At ℓ t)) ∨
      (eraseForeign M t = .var 0 ∧ HasSelectedColour selectStable t ∧
        ∃ ℓ, ¬ M ℓ ∧ stableLocations.At ℓ t) := by
  classical
  unfold eraseForeign
  by_cases h : HasSelectedColour selectStable t ∧ ∃ ℓ, ¬ M ℓ ∧ stableLocations.At ℓ t
  · exact .inr ⟨by simp [h], h⟩
  · exact .inl ⟨by simp [h], h⟩

/-- **A selected ray at a site outside `M` has no partner in a constellation located at `M`.** -/
theorem not_dual_of_foreign {Φ : RawConstellation signature}
    (hΦ : stableLocations.LocatedAt M selectStable Φ) {ℓ : StableSite} (hℓ : ¬ M ℓ)
    {v : Term signature} (hv : stableLocations.At ℓ v) {b : Nat × Nat} {w : Term signature}
    (hb : Φ.rayRef b.1 b.2 = some w) : ¬ Dual selectStable v w := by
  intro hd
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
  obtain ⟨ℓ', hℓ', hat⟩ := hΦ r hd.2.1
  exact Locations.not_dual_of_ne hv hat (fun e => hℓ (e ▸ hℓ')) hd

/-- **Dual rays of a located constellation are at one site.** -/
theorem at_of_dual {τ : RawConstellation signature}
    (hτ : stableLocations.LocatedAt L selectStable τ) {ℓ : StableSite} {v w : Term signature}
    (hv : stableLocations.At ℓ v) {b : Nat × Nat} (hb : τ.rayRef b.1 b.2 = some w)
    (hd : Dual selectStable v w) : stableLocations.At ℓ w := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
  obtain ⟨ℓ', -, hat⟩ := hτ r hd.2.1
  by_cases e : ℓ = ℓ'
  · subst e
    exact hat
  · exact absurd hd (Locations.not_dual_of_ne hv hat e)

/-- **The rays of a constellation located at `M` are kept.** -/
theorem eraseForeign_of_located {Φ : RawConstellation signature}
    (hΦ : stableLocations.LocatedAt M selectStable Φ) {b : Nat × Nat} {w : Term signature}
    (hb : Φ.rayRef b.1 b.2 = some w) : eraseForeign M w = w := by
  rcases eraseForeign_cases (M := M) w with h | ⟨-, hs, ℓ, hℓ, hat⟩
  · exact h.1
  · obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
    obtain ⟨ℓ', hℓ', hat'⟩ := hΦ r hs
    exact absurd (at_unique hs hat hat' ▸ hℓ') hℓ

/-- **The rays of the right side of a union, at odd indices.** -/
theorem rayRef_union_odd (Φ τ : RawConstellation signature) (j t : Nat) :
    (Φ.disjointUnion τ).rayRef (2 * j + 1) t = τ.rayRef j t := by
  rw [RawConstellation.rayRef_disjointUnion]
  have e₁ : (2 * j + 1) % 2 = 1 := by omega
  have e₂ : (2 * j + 1) / 2 = j := by omega
  simp [e₁, e₂]

/-- The conclusion of the elimination, for a test `τ`. -/
def EliminatesTo (M : StableSite → Prop) (τ : RawConstellation signature) : Prop :=
  ∃ σ', stableLocations.UniverseAt selectStable linearBase M σ' ∧
    ∀ Φ, stableLocations.UniverseAt selectStable linearBase M Φ →
      (linearBase (Φ.disjointUnion τ) ↔ linearBase (Φ.disjointUnion σ'))

/-- **One step**: merge a link at a site outside `M`, or, when there is none, erase the rays at
those sites. -/
private theorem eliminate_step (hML : ∀ ℓ, M ℓ → L ℓ) (τ : RawConstellation signature) (N : Nat)
    (hN : τ.SupportBelow N) (hτ : stableLocations.UniverseAt selectStable linearBase L τ)
    (ih : ∀ τ', τ'.SupportBelow N → τ'.occCount N < τ.occCount N →
      stableLocations.UniverseAt selectStable linearBase L τ' → EliminatesTo M τ') :
    EliminatesTo M τ := by
  have hl : stableLocations.LocatedAt L selectStable τ := hτ.2
  have hone := (RawConstellation.atMostOnePartner_iff_refs (R := τ) (S := selectStable)).mp
    hτ.1.2.1
  by_cases hF : ∃ (a b : Nat × Nat) (v w : Term signature) (ℓ : StableSite),
      τ.rayRef a.1 a.2 = some v ∧ τ.rayRef b.1 b.2 = some w ∧ Dual selectStable v w ∧
      ¬ M ℓ ∧ stableLocations.At ℓ v
  · obtain ⟨⟨i₁, p⟩, ⟨i₂, q⟩, v, w, ℓ, hv, hw, hd, hℓ, hat⟩ := hF
    have onlyL : ∀ (c : Nat × Nat) (w' : Term signature), τ.rayRef c.1 c.2 = some w' →
        Dual selectStable v w' → c = (i₂, q) :=
      fun c w' hc hd' => (hone (i₁, p) (i₂, q) c v w w' hv hw hc hd hd').symm
    have onlyR : ∀ (c : Nat × Nat) (v' : Term signature), τ.rayRef c.1 c.2 = some v' →
        Dual selectStable w v' → c = (i₁, p) :=
      fun c v' hc hd' => (hone (i₂, q) (i₁, p) c w v v' hw hv hc hd.symm hd').symm
    have hne : i₁ ≠ i₂ := by
      intro e
      subst e
      obtain ⟨d, hd₁, hd₂⟩ := DependencyDart.exists_of_linked (S := selectStable) hv hw hd
      exact Locations.LinearAt.dependencyAcyclic hτ d d (.single d)
        (show d.headRef.1 = d.tailRef.1 by rw [hd₁, hd₂])
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hv)
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hw)
    have hwℓ : stableLocations.At ℓ w := at_of_dual hl hat hw hd
    have H : MergeSetup selectStable (.var 0) τ i₁ i₂ p q s₁ s₂ v w :=
      ⟨hs₁, hs₂, hne, hv, hw, hd, not_selected_var 0, onlyL, onlyR⟩
    have hτ' : stableLocations.UniverseAt selectStable linearBase L
        (τ.replaceTwo i₁ i₂ (RawStar.mergeErasing (.var 0) s₁ p s₂ q)) :=
      ⟨(H.linearConstellations_iff hl).mp hτ.1, H.locatedAt hl⟩
    obtain ⟨σ', hσ', hiff⟩ := ih _ (H.supportBelow hN)
      (RawConstellation.occCount_replaceTwo_lt hN (by rw [hs₁]; rfl) (by rw [hs₂]; rfl)) hτ'
    refine ⟨σ', hσ', fun Φ hΦ => ?_⟩
    rw [← hiff Φ hΦ, ← RawConstellation.disjointUnion_replaceTwo]
    have only : ∀ {x y : Term signature} {c₀ : Nat × Nat}, stableLocations.At ℓ x →
        (∀ (c : Nat × Nat) (y' : Term signature), τ.rayRef c.1 c.2 = some y' →
          Dual selectStable x y' → c = c₀) →
        ∀ (c : Nat × Nat) (y' : Term signature), (Φ.disjointUnion τ).rayRef c.1 c.2 = some y' →
          Dual selectStable x y' → c = (2 * c₀.1 + 1, c₀.2) := by
      intro x y c₀ hx honly c y' hc hd'
      obtain ⟨k, t⟩ := c
      obtain ⟨c₁, c₂⟩ := c₀
      rw [RawConstellation.rayRef_disjointUnion] at hc
      by_cases hk : k % 2 = 0
      · simp only [hk, ↓reduceIte] at hc
        exact absurd hd' (not_dual_of_foreign (b := (k / 2, t)) hΦ.2 hℓ hx hc)
      · simp only [hk, ↓reduceIte] at hc
        have e := honly (k / 2, t) y' hc hd'
        simp only [Prod.mk.injEq] at e ⊢
        omega
    have HU : MergeSetup selectStable (.var 0) (Φ.disjointUnion τ) (2 * i₁ + 1) (2 * i₂ + 1) p q
        s₁ s₂ v w :=
      ⟨by rw [RawConstellation.disjointUnion_odd]; exact hs₁,
        by rw [RawConstellation.disjointUnion_odd]; exact hs₂, by omega,
        by rw [rayRef_union_odd]; exact hv, by rw [rayRef_union_odd]; exact hw, hd,
        not_selected_var 0, only (y := w) hat onlyL, only (y := v) hwℓ onlyR⟩
    exact HU.linearConstellations_iff
      (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono hML hΦ.2) hl)
  · -- no link at a site outside `M`: erase the rays there
    have hfτ : ∀ (a : Nat × Nat) (v : Term signature), τ.rayRef a.1 a.2 = some v →
        eraseForeign M v = v ∨ (¬ HasSelectedColour selectStable (eraseForeign M v) ∧
          ∀ (b : Nat × Nat) (w : Term signature), τ.rayRef b.1 b.2 = some w →
            ¬ Dual selectStable v w) := by
      intro a v hv
      rcases eraseForeign_cases (M := M) v with h | ⟨h₁, -, ℓ, hℓ, hat⟩
      · exact .inl h.1
      · refine .inr ⟨by rw [h₁]; exact not_selected_var 0, fun b w hw hd => ?_⟩
        exact hF ⟨a, b, v, w, ℓ, hv, hw, hd, hℓ, hat⟩
    have hray : ∀ a : Nat × Nat, (τ.mapRays (eraseForeign M)).rayRef a.1 a.2 =
        (τ.rayRef a.1 a.2).map (eraseForeign M) := fun a =>
      RawConstellation.rayRef_mapRays _ _ _ _
    have hocc : ∀ i, (τ i).isSome = ((τ.mapRays (eraseForeign M)) i).isSome := fun i => by
      simp [RawConstellation.mapRays]
    have hlocM : stableLocations.LocatedAt M selectStable (τ.mapRays (eraseForeign M)) := by
      intro i r hr
      have h := r.rayRef_eq
      rw [RawConstellation.rayRef_mapRays] at h
      cases hv : τ.rayRef i r.index.val with
      | none => rw [hv] at h; cases h
      | some v =>
        rw [hv] at h
        have ev : eraseForeign M v = r.value := Option.some.inj h
        rcases eraseForeign_cases (M := M) v with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
        · rw [← ev, h₁] at hr ⊢
          obtain ⟨r₀, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hv
          obtain ⟨ℓ, -, hat⟩ := hl r₀ hr
          exact ⟨ℓ, Classical.byContradiction fun hM => h₂ ⟨hr, ℓ, hM, hat⟩, hat⟩
        · rw [← ev, h₁] at hr
          exact absurd hr (not_selected_var 0)
    have hσ : linearBase (τ.mapRays (eraseForeign M)) :=
      (linearConstellations_iff_of_linked hl hlocM hocc (linkedRefs_iff_of_erase hray hfτ)).mp hτ.1
    refine ⟨τ.mapRays (eraseForeign M), ⟨hσ, hlocM⟩, fun Φ hΦ => ?_⟩
    refine linearConstellations_iff_of_linked
      (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono hML hΦ.2) hl)
      (Locations.LocatedAt.disjointUnion hΦ.2 hlocM) (fun k => ?_)
      (linkedRefs_iff_of_erase (f := eraseForeign M) (fun a => ?_) (fun a v hv => ?_))
    · by_cases hk : k % 2 = 0
      · simp [RawConstellation.disjointUnion, hk]
      · simp [RawConstellation.disjointUnion, hk, RawConstellation.mapRays]
    · obtain ⟨k, t⟩ := a
      rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
      by_cases hk : k % 2 = 0
      · simp only [hk, ↓reduceIte]
        cases hw : Φ.rayRef (k / 2) t with
        | none => rfl
        | some w =>
          simp only [Option.map_some]
          rw [eraseForeign_of_located (b := (k / 2, t)) hΦ.2 hw]
      · simp only [hk, ↓reduceIte]
        exact RawConstellation.rayRef_mapRays _ _ _ _
    · obtain ⟨k, t⟩ := a
      rw [RawConstellation.rayRef_disjointUnion] at hv
      by_cases hk : k % 2 = 0
      · simp only [hk, ↓reduceIte] at hv
        exact .inl (eraseForeign_of_located (b := (k / 2, t)) hΦ.2 hv)
      · simp only [hk, ↓reduceIte] at hv
        rcases eraseForeign_cases (M := M) v with h | ⟨h₁, -, ℓ, hℓ, hat⟩
        · exact .inl h.1
        · refine .inr ⟨by rw [h₁]; exact not_selected_var 0, fun b w hw hd => ?_⟩
          obtain ⟨k', t'⟩ := b
          rw [RawConstellation.rayRef_disjointUnion] at hw
          by_cases hk' : k' % 2 = 0
          · simp only [hk', ↓reduceIte] at hw
            exact not_dual_of_foreign (b := (k' / 2, t')) hΦ.2 hℓ hat hw hd
          · simp only [hk', ↓reduceIte] at hw
            exact hF ⟨(k / 2, t), (k' / 2, t'), v, w, ℓ, hv, hw, hd, hℓ, hat⟩

/-- **Every test at `L` eliminates to one at `M ⊆ L`**, by induction on its occurrences. -/
theorem eliminatesTo (hML : ∀ ℓ, M ℓ → L ℓ) :
    ∀ (n : Nat) (τ : RawConstellation signature) (N : Nat), τ.SupportBelow N → τ.occCount N ≤ n →
      stableLocations.UniverseAt selectStable linearBase L τ → EliminatesTo M τ := by
  intro n
  induction n with
  | zero =>
      intro τ N hN hc hτ
      exact eliminate_step hML τ N hN hτ fun _ _ hlt _ => absurd hlt (by omega)
  | succ n ih =>
      intro τ N hN hc hτ
      exact eliminate_step hML τ N hN hτ fun τ' hN' hlt hτ' => ih τ' N hN' (by omega) hτ'

/-- **Foreign sites are eliminable in the linear universe** (`SitesEliminable`), for every
`M ⊆ L`. -/
theorem sitesEliminable_linear (hML : ∀ ℓ, M ℓ → L ℓ) : SitesEliminable linearBase M L := by
  intro τ hτ
  obtain ⟨N, hN⟩ := hτ.1.1
  exact eliminatesTo hML _ τ N hN (Nat.le_refl _) hτ

/-- **So for every pair.** -/
theorem foreignSitesEliminable_linear : ForeignSitesEliminable linearBase :=
  fun _ _ h => sitesEliminable_linear h

/-- **The linear base is a base.** -/
theorem baseUniverse_linearBase : PreBehaviour.BaseUniverse selectStable linearBase :=
  baseUniverse_linearConstellations selectStable

variable {L₁ L₂ L₃ : StableSite → Prop} {A B C : PreBehaviour signature}

/-- **Closures extend in the linear universe**: for `M ⊆ L`, the closure at `M` of a
pre-behaviour of `𝒰_M` lies in its closure at `L`; with `biorthogonalIn_restrict`, it is the part
at `M` of the closure at `L`. -/
theorem biorthogonalIn_extend_linear {M : StableSite → Prop} (hML : ∀ ℓ, M ℓ → L ℓ)
    {X : PreBehaviour signature}
    (hX : ∀ Φ, X Φ → stableLocations.UniverseAt selectStable linearBase M Φ)
    {Φ : RawConstellation signature} (h : negAt linearBase M (negAt linearBase M X) Φ) :
    negAt linearBase L (negAt linearBase L X) Φ :=
  biorthogonalIn_extend baseUniverse_linearBase (sitesEliminable_linear hML) hML hX h

/-- **`hAB` holds in the linear universe**: the tensor at `L₁ ∪ L₂` lies in the closure of the
pre-tensor at any larger `L`. -/
theorem tensorAt_subset_closure_linear (h₁ : ∀ ℓ, L₁ ℓ → L ℓ) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ)
    (hL : Apart L₁ L₂)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase L₂ Φ) :
    ∀ Φ, tensorAt linearBase L₁ L₂ A B Φ → negAt linearBase L (negAt linearBase L (A.pretensor B)) Φ :=
  tensorAt_subset_closure baseUniverse_linearBase
    (sitesEliminable_linear fun ℓ h => h.elim (h₁ ℓ) (h₂ ℓ)) h₁ h₂ hL hA hB

/-- **The indexed tensor is associative in the linear universe** (ES2022 Prop 5.17(2), in this
reconstruction), for behaviours at `L₁`, `L₂`, `L₃` with `L₁, L₂` and `L₂, L₃` apart. -/
theorem tensorAt_assoc_linear (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃)
    (hA : IsBehaviourAt linearBase L₁ A) (hB : IsBehaviourAt linearBase L₂ B)
    (hC : IsBehaviourAt linearBase L₃ C) :
    tensorAt linearBase L₁ (sitesUnion L₂ L₃) A (tensorAt linearBase L₂ L₃ B C) =
      tensorAt linearBase (sitesUnion L₁ L₂) L₃ (tensorAt linearBase L₁ L₂ A B) C :=
  tensorAt_assoc' baseUniverse_linearBase h₁₂ h₂₃ hA hB hC
    (sitesEliminable_linear fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h))
    (sitesEliminable_linear fun _ => Or.inr)

/-- **So is the indexed par**, for any pre-behaviours of `𝒰_{L₁}`, `𝒰_{L₂}`, `𝒰_{L₃}`. -/
theorem parAt_assoc_linear (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase L₂ Φ)
    (hC : ∀ Φ, C Φ → stableLocations.UniverseAt selectStable linearBase L₃ Φ) :
    parAt linearBase L₁ (sitesUnion L₂ L₃) A (parAt linearBase L₂ L₃ B C) =
      parAt linearBase (sitesUnion L₁ L₂) L₃ (parAt linearBase L₁ L₂ A B) C :=
  parAt_assoc' baseUniverse_linearBase h₁₂ h₂₃ hA hB hC
    (sitesEliminable_linear fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h))
    (sitesEliminable_linear fun _ => Or.inr)

/-- **The indexed tensor is the tensor closed in all sites, restricted**, in the linear
universe (`globalTensorAt`). -/
theorem tensorAt_eq_globalTensorAt_linear (hL : Apart L₁ L₂)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable linearBase L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable linearBase L₂ Φ) :
    tensorAt linearBase L₁ L₂ A B = globalTensorAt linearBase L₁ L₂ A B :=
  tensorAt_eq_globalTensorAt baseUniverse_linearBase (sitesEliminable_linear fun _ _ => trivial)
    hL hA hB

/-- **The bundled tensor is associative** on indexed behaviours of the linear universe at pairwise
apart sites. -/
theorem IndexedBehaviour.tensor_assoc_linear (A B C : IndexedBehaviour linearBase)
    (h₁₂ : Apart A.sites B.sites) (h₂₃ : Apart B.sites C.sites) (h₁₃ : Apart A.sites C.sites) :
    A.tensor (B.tensor C h₂₃) (fun ℓ h₁ h => h.elim (h₁₂ ℓ h₁) (h₁₃ ℓ h₁)) =
      (A.tensor B h₁₂).tensor C (fun ℓ h h₃ => h.elim (fun h₁ => h₁₃ ℓ h₁ h₃)
        fun h₂ => h₂₃ ℓ h₂ h₃) :=
  IndexedBehaviour.tensor_assoc baseUniverse_linearBase foreignSitesEliminable_linear A B C h₁₂ h₂₃
    h₁₃

/-- **So is the bundled par.** -/
theorem IndexedBehaviour.par_assoc_linear (A B C : IndexedBehaviour linearBase)
    (h₁₂ : Apart A.sites B.sites) (h₂₃ : Apart B.sites C.sites) (h₁₃ : Apart A.sites C.sites) :
    A.par (B.par C h₂₃) (fun ℓ h₁ h => h.elim (h₁₂ ℓ h₁) (h₁₃ ℓ h₁)) =
      (A.par B h₁₂).par C (fun ℓ h h₃ => h.elim (fun h₁ => h₁₃ ℓ h₁ h₃)
        fun h₂ => h₂₃ ℓ h₂ h₃) :=
  IndexedBehaviour.par_assoc baseUniverse_linearBase foreignSitesEliminable_linear A B C h₁₂ h₂₃ h₁₃

end LinearElimination

end TranscendentalSyntax.MLL
