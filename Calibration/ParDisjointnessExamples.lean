import Calibration.RelocationNaturalityExamples
import TranscendentalSyntax.ContextualFreshening

/-!
# The global par against disjointness

A calibration for #58's C3 decision (#297's review, section 1): whether ES2022 Def 5.18's par is
the library's `PreBehaviour.parIn`, with every orthogonal in one universe, or #297's `localParAt`.
In the stable sites, over a normalising base `U`, with `A = {∅}^⊥` at `L₁ = {(0, l)}` and
`B = {b′}^⊥` at `L₂ = {c₁, c₂, c₃}`, each relative to its own located universe, where
`b′ = [−c₁(X), +c₃(X)]`, and the member `b = [+c₁(X), +c₂(X), X]` of `B`:

- **MIX fails for the global par in the normalising universe** (`mix_fails_classes`,
  `mix_fails_entries`), counting classes, and on sets of entries for every `hMGU`, every
  orthogonal taken in `𝒰_L` for `L = L₁ ∪ L₂`. `∅ ⊎ b` lies in `A ⊗ B` (`mem_tensorIn`). The crossed
  test `a′ = [−c₂(X), −c₃(X)]`, at `B`'s sites, is a test of `A` (`crossed_test`), so `a′ ⊎ b′` lies
  in `A^⊥ ⊗ B^⊥`, and against it `∅ ⊎ b` presents the triangle of `a′`, `b′` and `b`
  (`tri_closedWalk`), which has infinitely many classes (`tri_not_finiteClasses`) and, as `b`'s `X`
  is free, infinitely many entries (`tri_not_finiteEntries`). The general step is `parIn_crossed`.
  This decides what #297 left open: MIX with every orthogonal in `𝒰_L` fails counting classes
  alone, without the linear universe's condition of at most one partner.
- **Every pair normalises** (`b_finiteClasses`, `b'_finiteClasses`, `a'_finiteClasses`,
  `b'b_finiteClasses`, `a'b'_finiteClasses`, `a'b_finiteClasses`): the divergence needs all three.
  So the step of ES2022 Thm 6.7's MIX case that excludes a "crossed infinite interaction", because
  each constellation strongly normalises, fails here, for members of behaviours relative to a
  normalising universe, where Lemma 6.6 holds.
- **The global and the local par differ** on these behaviours at disjoint sites
  (`localParAt_not_parIn`): `∅ ⊎ b` lies in `localParAt`, not in `parIn`. The global par lies in the
  local one for any base and any pre-behaviours (`parIn_subset_localParAt`).
- **Disjoint behaviours with orthogonals that are not** (`A_B_disjoint`,
  `orthogonals_not_disjoint`): `A` and `B` have no link across, but `a′ ∈ A^⊥` and `b′ ∈ B^⊥`,
  both taken in `𝒰_L`, are linked by `c₃`. Def 5.18 applies Def 5.16's tensor, which asks for
  disjoint behaviours, to `A^⊥` and `B^⊥`.
- **Tests at apart sites do not separate members** (`junk_mem`, `junk_not_disjoint`). Over all
  constellations, for `⊥^fin` counting classes, `{[−(0, l)(X)]}^⊥` holds `[+k(X)]` and
  `{[−(0, ε)(X)]}^⊥` holds `[−k(X)]`, at a site `k` that neither test uses, and the two are linked.

**What is not claimed.** Disjointness here is `PreBehaviour.Disjoint`, no link across, which is
strictly stronger than ES2022 Def 5.14's condition on shared variables (Def 3.15, not formalised).
That a link between the rays `+k(X)` and `−k(X)`, which carry a variable, puts a variable in
Def 3.15's shared set is a reading, not a theorem. The located universes are #290's, a reading of
ES2022 §6's localised formulas. `mix_fails_classes` and `mix_fails_entries` refute the library's
globally relativised par, not ES2022 Thm 6.7. Def 5.18 purports to define `A ⅋ B` for disjoint
`A` and `B`, but, read with Def 5.16's tensor as partial, its right-hand side `(A^⊥ ⊗ B^⊥)^⊥` is not
justified by those hypotheses, as they do not give `A^⊥` and `B^⊥` disjoint; here, in one located
universe, they are not (`orthogonals_not_disjoint`). That is a well-definedness gap in the printed
definitions, not a statement that Def 5.18 leaves this par undefined, and a reading with a total
tensor would be a different source reading. `A` and `B` are behaviours relative to located
universes, not shown to be the interpretations of formulas from a Def 6.1 basis, so nothing here
refutes Thm 6.7 for such interpretations. `junk_not_disjoint` is about two behaviours, not about
Def 6.1's bases of interpretation. Scope: the library's ray-injective execution, which ES2022
Def 2.16 does not ask for; counting classes, and on sets of entries under `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ParDisjointnessExamples

open SourceStellar RelocationNaturalityExamples

/-! ## Stars of rays at sites -/

/-- A ray: `±ℓ(X)` at a site, or the uncoloured variable `X`. -/
abbrev Spec := Option (Bool × StableSite)

/-- The term of a ray. -/
def rayOf : Spec → Term signature
  | none => X
  | some p => stableRay p.1 p.2

/-- The star of a list of rays. -/
def starOf (l : List Spec) : RawStar signature := ⟨l.length, fun i => rayOf (l.get i)⟩

/-- The constellation of a list of stars. -/
def con (ls : List (List Spec)) : RawConstellation signature :=
  RawConstellation.ofList (ls.map starOf)

/-- The ray at star `i`, position `p`. -/
def spec (ls : List (List Spec)) (i p : Nat) : Option Spec := ls[i]?.bind (·[p]?)

/-- **A ray of `con ls`** is the one its position names. -/
theorem con_ray {ls : List (List Spec)} {i : Nat} (r : IndexedRay (con ls) i) :
    ∃ x, spec ls i r.index.val = some x ∧ r.value = rayOf x := by
  obtain ⟨count, star, found, index⟩ := r
  simp only [con, RawConstellation.ofList, List.getElem?_map] at found
  cases h : ls[i]? with
  | none => rw [h] at found; cases found
  | some l =>
      rw [h] at found
      have e := Option.some.inj found
      simp only [starOf] at e
      injection e with h1 h2
      subst h1
      cases h2
      exact ⟨l.get index, by simp [spec, h], rfl⟩


/-- **Each named position is a ray.** -/
theorem exists_ray {ls : List (List Spec)} {j q : Nat} {y : Spec} (h : spec ls j q = some y) :
    ∃ s : IndexedRay (con ls) j, s.index.val = q ∧ s.value = rayOf y := by
  cases hl : ls[j]? with
  | none => simp [spec, hl] at h
  | some l =>
      have hq : l[q]? = some y := by simpa [spec, hl] using h
      obtain ⟨hq', rfl⟩ := List.getElem?_eq_some_iff.mp hq
      exact ⟨⟨l.length, fun i => rayOf (l.get i),
        by simp [con, RawConstellation.ofList, hl, starOf], ⟨q, hq'⟩⟩, rfl, rfl⟩

/-- A named position lies within the list. -/
theorem spec_bound {ls : List (List Spec)} {i p : Nat} {x : Spec} (h : spec ls i p = some x) :
    i < ls.length ∧ ∃ l ∈ ls, p < l.length := by
  cases hl : ls[i]? with
  | none => simp [spec, hl] at h
  | some l =>
      have hq : l[p]? = some x := by simpa [spec, hl] using h
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
      exact ⟨hi, _, List.getElem_mem hi, (List.getElem?_eq_some_iff.mp hq).1⟩

/-- Whether two rays are dual: opposite signs at one site. -/
def linkedSpec : Spec → Spec → Bool
  | some (b, ℓ), some (b', ℓ') => b == !b' && decide (ℓ = ℓ')
  | _, _ => false

/-- **Two rays are dual exactly when they are at one site with opposite signs.** -/
theorem dual_rayOf_iff {x y : Spec} :
    Dual selectStable (rayOf x) (rayOf y) ↔ linkedSpec x y = true := by
  rcases x with _ | ⟨b, ℓ⟩ <;> rcases y with _ | ⟨b', ℓ'⟩
  · exact ⟨fun h => h.1.elim, fun h => by cases h⟩
  · exact ⟨fun h => h.1.elim, fun h => by cases h⟩
  · exact ⟨fun h => h.2.1.elim, fun h => by cases h⟩
  · show Dual selectStable (stableRay b ℓ) (stableRay b' ℓ') ↔ _
    rw [dual_stableRay_iff]
    simp only [linkedSpec, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun ⟨_, _, h₁, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨⟨ℓ, rfl⟩, ⟨ℓ', rfl⟩, h₁, h₂⟩⟩

/-- Whether the ray at `(i, p)` is dual to the ray at `(j, q)`. -/
def linked (ls : List (List Spec)) (i p j q : Nat) : Bool :=
  match spec ls i p, spec ls j q with
  | some x, some y => linkedSpec x y
  | _, _ => false

/-- **Dual rays are linked positions.** -/
theorem dual_linked {ls : List (List Spec)} {i j : Nat} {r : IndexedRay (con ls) i}
    {s : IndexedRay (con ls) j} (h : Dual selectStable r.value s.value) :
    linked ls i r.index.val j s.index.val = true := by
  obtain ⟨x, hx, ex⟩ := con_ray r
  obtain ⟨y, hy, ey⟩ := con_ray s
  rw [ex, ey, dual_rayOf_iff] at h
  simp only [linked, hx, hy]
  exact h

/-- At most three stars of at most three rays. -/
def Small (ls : List (List Spec)) : Prop := ls.length ≤ 3 ∧ ∀ l ∈ ls, l.length ≤ 3

instance instDecidableSmall (ls : List (List Spec)) : Decidable (Small ls) := by
  unfold Small; infer_instance

/-- Linked positions are below `3`. -/
theorem linked_bound {ls : List (List Spec)} (hs : Small ls) {i p j q : Nat}
    (h : linked ls i p j q = true) : i < 3 ∧ p < 3 ∧ j < 3 ∧ q < 3 := by
  unfold linked at h
  split at h
  · rename_i x y hx hy
    obtain ⟨hi, l, hl, hp⟩ := spec_bound hx
    obtain ⟨hj, l', hl', hq⟩ := spec_bound hy
    have := hs.2 l hl
    have := hs.2 l' hl'
    have := hs.1
    omega
  · cases h

/-- The stars of `con ls` are below its length. -/
theorem supportBelow (ls : List (List Spec)) : (con ls).SupportBelow ls.length := fun i hi => by
  have := RawConstellation.ofList_isSome_iff.mp hi
  simpa using this

/-- Bounded quantification over the positions below `3`. -/
def all3 (f : Nat → Bool) : Bool := (List.range 3).all f

/-- The check, as a statement. -/
theorem all3_iff {f : Nat → Bool} : all3 f = true ↔ ∀ i < 3, f i = true := by
  simp [all3, List.all_eq_true, List.mem_range]

/-- The check that a ray has at most one partner. -/
def amoCheck (ls : List (List Spec)) : Bool :=
  all3 fun i => all3 fun p => all3 fun j => all3 fun q => all3 fun j' => all3 fun q' =>
    !(linked ls i p j q && linked ls i p j' q') || (j == j' && q == q')

/-- The check, as a statement. -/
theorem of_amoCheck {ls : List (List Spec)} (h : amoCheck ls = true) :
    ∀ i < 3, ∀ p < 3, ∀ j < 3, ∀ q < 3, ∀ j' < 3, ∀ q' < 3,
      linked ls i p j q = true → linked ls i p j' q' = true → j = j' ∧ q = q' := by
  intro i hi p hp j hj q hq j' hj' q' hq' h₁ h₂
  have := all3_iff.mp (all3_iff.mp (all3_iff.mp (all3_iff.mp (all3_iff.mp (all3_iff.mp h i hi)
    p hp) j hj) q hq) j' hj') q' hq'
  simp [h₁, h₂] at this
  exact this

/-- **At most one partner**, from a check on the positions. -/
theorem atMostOnePartner {ls : List (List Spec)} (hs : Small ls) (hc : amoCheck ls = true) :
    (con ls).AtMostOnePartner selectStable := by
  have h := of_amoCheck hc
  intro i j j' r s s' hd hd'
  have l₁ := dual_linked hd
  have l₂ := dual_linked hd'
  obtain ⟨hi, hp, hj, hq⟩ := linked_bound hs l₁
  obtain ⟨-, -, hj', hq'⟩ := linked_bound hs l₂
  exact h i hi _ hp j hj _ hq j' hj' _ hq' l₁ l₂

/-- The sites of a list of stars. -/
def sites (ls : List (List Spec)) : List StableSite := ls.flatten.filterMap (·.map Prod.snd)

/-- **`con ls` is located at its sites.** -/
theorem locatedAt {ls : List (List Spec)} {L : StableSite → Prop} (h : ∀ ℓ ∈ sites ls, L ℓ) :
    stableLocations.LocatedAt L selectStable (con ls) := by
  intro i r hr
  obtain ⟨x, hx, ex⟩ := con_ray r
  rcases x with _ | ⟨b, ℓ⟩
  · rw [ex] at hr
    exact hr.elim
  · refine ⟨ℓ, h ℓ ?_, ex ▸ stableRay_at b ℓ⟩
    cases hl : ls[i]? with
    | none => simp [spec, hl] at hx
    | some l =>
        have hq : l[r.index.val]? = some (some (b, ℓ)) := by simpa [spec, hl] using hx
        simp only [sites, List.mem_filterMap, List.mem_flatten]
        exact ⟨some (b, ℓ), ⟨l, List.mem_of_getElem? hl, List.mem_of_getElem? hq⟩, rfl⟩


/-- The check that no two rays are linked. -/
def unlinkedCheck (ls : List (List Spec)) : Bool :=
  all3 fun i => all3 fun p => all3 fun j => all3 fun q => !linked ls i p j q

/-- The check, as a statement. -/
theorem not_linked {ls : List (List Spec)} (hs : Small ls) (hc : unlinkedCheck ls = true)
    {i p j q : Nat} (l : linked ls i p j q = true) : False := by
  obtain ⟨hi, hp, hj, hq⟩ := linked_bound hs l
  have := all3_iff.mp (all3_iff.mp (all3_iff.mp (all3_iff.mp hc i hi) p hp) j hj) q hq
  simp [l] at this

/-- **No link, no cycle.** -/
theorem acyclic_of_unlinked {ls : List (List Spec)} (hs : Small ls)
    (hc : unlinkedCheck ls = true) : DependencyAcyclic (con ls) selectStable := fun t _ _ _ =>
  not_linked hs hc (dual_linked t.link.dual)

/-- The check that the only link joins position `p₀` of star `0` and position `q₀` of star `1`. -/
def oneLinkCheck (ls : List (List Spec)) (p₀ q₀ : Nat) : Bool :=
  all3 fun i => all3 fun p => all3 fun j => all3 fun q => !linked ls i p j q ||
    (i == 0 && p == p₀ && j == 1 && q == q₀) || (i == 1 && p == q₀ && j == 0 && q == p₀)

/-- **One link between two stars, no cycle**: a walk that does not go back stops after one
traversal. -/
theorem acyclic_of_oneLink {ls : List (List Spec)} (hs : Small ls) (p₀ q₀ : Nat)
    (hc : oneLinkCheck ls p₀ q₀ = true) : DependencyAcyclic (con ls) selectStable := by
  have h : ∀ i < 3, ∀ p < 3, ∀ j < 3, ∀ q < 3, linked ls i p j q = true →
      (i = 0 ∧ p = p₀ ∧ j = 1 ∧ q = q₀) ∨ (i = 1 ∧ p = q₀ ∧ j = 0 ∧ q = p₀) := by
    intro i hi p hp j hj q hq l
    have := all3_iff.mp (all3_iff.mp (all3_iff.mp (all3_iff.mp hc i hi) p hp) j hj) q hq
    simp [l] at this
    omega
  have dart : ∀ t : DependencyDart (con ls) selectStable,
      (t.tail = 0 ∧ t.tailPosition = p₀ ∧ t.head = 1 ∧ t.headPosition = q₀) ∨
        (t.tail = 1 ∧ t.tailPosition = q₀ ∧ t.head = 0 ∧ t.headPosition = p₀) := by
    rintro ⟨link, rev⟩
    have l := dual_linked link.dual
    obtain ⟨hi, hp, hj, hq⟩ := linked_bound hs l
    have e := h _ hi _ hp _ hj _ hq l
    cases rev <;>
      simp only [DependencyDart.tail, DependencyDart.head, DependencyDart.tailPosition,
        DependencyDart.headPosition, Bool.false_eq_true, ↓reduceIte] <;> omega
  intro t l hw hcyc
  cases hw with
  | single => rcases dart t with h | h <;> omega
  | @cons _ u _ chain forward rest =>
      apply forward
      rcases dart t with ht | ht <;> rcases dart u with hu | hu <;>
        exact ⟨chain, by omega, by omega, by omega⟩


/-- Whether the ray at `(i, p)`, if it has a site, has a partner. -/
def hasPartner (ls : List (List Spec)) (i p : Nat) : Bool :=
  match spec ls i p with
  | some (some _) => (List.range 3).any fun j => (List.range 3).any fun q => linked ls i p j q
  | _ => true

/-- **Unique partners**, from checks on the positions. -/
theorem uniquePartners {ls : List (List Spec)} (hs : Small ls)
    (hex : (all3 fun i => all3 fun p => hasPartner ls i p) = true) (hc : amoCheck ls = true) :
    (con ls).UniquePartners selectStable := by
  have h := of_amoCheck hc
  intro i r hr
  obtain ⟨x, hx, ex⟩ := con_ray r
  rcases x with _ | ⟨b, ℓ⟩
  · rw [ex] at hr
    exact hr.elim
  obtain ⟨hi, l, hl, hp⟩ := spec_bound hx
  have hp3 := hs.2 l hl
  have hP := all3_iff.mp (all3_iff.mp hex i (by have := hs.1; omega)) r.index.val (by omega)
  simp only [hasPartner, hx, List.any_eq_true, List.mem_range] at hP
  obtain ⟨j, hj, q, hq, hlk⟩ := hP
  have hlk' := hlk
  unfold linked at hlk'
  rw [hx] at hlk'
  split at hlk'
  · rename_i x' y hx' hy
    cases hx'
    obtain ⟨s, hsq, es⟩ := exists_ray hy
    refine ⟨j, s, by rw [ex, es]; exact dual_rayOf_iff.mpr hlk', fun j' s' hd' => ?_⟩
    have l₂ := dual_linked hd'
    obtain ⟨-, -, hj', hq'⟩ := linked_bound hs l₂
    rw [hsq]
    obtain ⟨e₁, e₂⟩ := h i (by have := hs.1; omega) _ (by omega) j hj q hq j' hj' _ hq' hlk l₂
    exact ⟨e₁.symm, e₂.symm⟩
  · cases hlk'

/-- Two stars: `con [x] ⊎ con [y]` presents `con [x, y]`. -/
noncomputable def pairEquiv (x y : List Spec) :
    ((con [x]).disjointUnion (con [y])).PresentationEquiv (con [x, y]) :=
  (RawConstellation.ofListAppend [starOf x] [starOf y]).symm

/-! ## The sites and the stars -/

/-- The sites `(0, ε)`, `(0, r)` and the position `(0, ε)`, at which `B` and its tests live. -/
def c₁ : StableSite := a
/-- See `c₁`. -/
def c₂ : StableSite := .address (0, [.right])
/-- See `c₁`. -/
def c₃ : StableSite := .position (0, [])

/-- `A`'s site `(0, l)`. -/
abbrev L₁ : StableSite → Prop := fun ℓ => ℓ = g

/-- `B`'s sites. -/
abbrev L₂ : StableSite → Prop := fun ℓ => ℓ = c₁ ∨ ℓ = c₂ ∨ ℓ = c₃

/-- Both. -/
abbrev L : StableSite → Prop := fun ℓ => L₁ ℓ ∨ L₂ ℓ

/-- `A`'s and `B`'s sites are apart. -/
theorem apart : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ := by
  rintro ℓ rfl (h | h | h) <;> exact absurd h (by decide)

/-- **The member** `b = [+c₁(X), +c₂(X), X]` of `B`, with a free uncoloured ray. -/
def sb : List Spec := [some (true, c₁), some (true, c₂), none]

/-- **The test** `b′ = [−c₁(X), +c₃(X)]` of `B`. -/
def sb' : List Spec := [some (false, c₁), some (true, c₃)]

/-- **The crossed test** `a′ = [−c₂(X), −c₃(X)]`, at `B`'s sites. -/
def sa' : List Spec := [some (false, c₂), some (false, c₃)]

/-- `b`, `b′` and `a′`, each one star. -/
abbrev b : RawConstellation signature := con [sb]
/-- See `b`. -/
abbrev b' : RawConstellation signature := con [sb']
/-- See `b`. -/
abbrev a' : RawConstellation signature := con [sa']

/-- The three stars together: `a′`, `b′` and `b`, linked in a triangle. -/
abbrev tri : RawConstellation signature := con [sa', sb', sb]


/-! ## Which of them normalise -/

/-- **Finitely many classes from acyclicity**, with at most one partner (#292). -/
theorem finiteClasses_of {ls : List (List Spec)}
    (hone : (con ls).AtMostOnePartner selectStable) (ha : DependencyAcyclic (con ls) selectStable) :
    (con ls).FiniteClasses selectStable :=
  (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic (supportBelow ls) hone
    (Locations.LocatedAt.renamingLinked (locatedAt (L := fun _ => True) fun _ _ => trivial))).mpr ha

/-- **One star with no link has finitely many classes.** -/
theorem single_finiteClasses {x : List Spec} (hs : Small [x])
    (h : unlinkedCheck [x] = true) : (con [x]).FiniteClasses selectStable :=
  finiteClasses_of (fun _ _ _ hd _ => (not_linked hs h (dual_linked hd)).elim)
    (acyclic_of_unlinked hs h)

/-- **`b`, `b′` and `a′` each normalise**: none links to itself. -/
theorem b_finiteClasses : b.FiniteClasses selectStable :=
  single_finiteClasses (by decide) (by decide)

/-- See `b_finiteClasses`. -/
theorem b'_finiteClasses : b'.FiniteClasses selectStable :=
  single_finiteClasses (by decide) (by decide)

/-- See `b_finiteClasses`. -/
theorem a'_finiteClasses : a'.FiniteClasses selectStable :=
  single_finiteClasses (by decide) (by decide)

/-- **`b′ ⊎ b` normalises**: one link, by `c₁`. -/
theorem b'b_finiteClasses : (con [sb', sb]).FiniteClasses selectStable :=
  finiteClasses_of (atMostOnePartner (by decide) (by decide))
    (acyclic_of_oneLink (by decide) 0 0 (by decide))

/-- **`a′ ⊎ b′` normalises**: one link, by `c₃`. -/
theorem a'b'_finiteClasses : (con [sa', sb']).FiniteClasses selectStable :=
  finiteClasses_of (atMostOnePartner (by decide) (by decide))
    (acyclic_of_oneLink (by decide) 1 1 (by decide))

/-- **`a′ ⊎ b` normalises**: one link, by `c₂`. -/
theorem a'b_finiteClasses : (con [sa', sb]).FiniteClasses selectStable :=
  finiteClasses_of (atMostOnePartner (by decide) (by decide))
    (acyclic_of_oneLink (by decide) 0 1 (by decide))


/-- **The triangle**: `b`'s `+c₁` to `b′`'s `−c₁`, `b′`'s `+c₃` to `a′`'s `−c₃`, and `a′`'s `−c₂`
back to `b`'s `+c₂`. -/
theorem tri_closedWalk : ∃ t l : DependencyDart tri selectStable, DependencyWalk t l ∧
    l.head = t.tail ∧ t.tail = 2 := by
  obtain ⟨r₁, hr₁, er₁⟩ := exists_ray (ls := [sa', sb', sb]) (j := 2) (q := 0) rfl
  obtain ⟨s₁, hs₁, es₁⟩ := exists_ray (ls := [sa', sb', sb]) (j := 1) (q := 0) rfl
  obtain ⟨r₂, hr₂, er₂⟩ := exists_ray (ls := [sa', sb', sb]) (j := 1) (q := 1) rfl
  obtain ⟨s₂, hs₂, es₂⟩ := exists_ray (ls := [sa', sb', sb]) (j := 0) (q := 1) rfl
  obtain ⟨r₃, hr₃, er₃⟩ := exists_ray (ls := [sa', sb', sb]) (j := 0) (q := 0) rfl
  obtain ⟨s₃, hs₃, es₃⟩ := exists_ray (ls := [sa', sb', sb]) (j := 2) (q := 1) rfl
  let t₁ : DependencyDart tri selectStable :=
    ⟨⟨2, 1, r₁, s₁, by rw [er₁, es₁]; exact dual_rayOf_iff.mpr (by decide)⟩, false⟩
  let t₂ : DependencyDart tri selectStable :=
    ⟨⟨1, 0, r₂, s₂, by rw [er₂, es₂]; exact dual_rayOf_iff.mpr (by decide)⟩, false⟩
  let t₃ : DependencyDart tri selectStable :=
    ⟨⟨0, 2, r₃, s₃, by rw [er₃, es₃]; exact dual_rayOf_iff.mpr (by decide)⟩, false⟩
  refine ⟨t₁, t₃, .cons (u := t₂) rfl ?_ (.cons (u := t₃) rfl ?_ (.single t₃)), rfl, rfl⟩
  · intro h
    exact (by decide : (0 : Nat) ≠ 2) h.2.2.1
  · intro h
    exact (by decide : (2 : Nat) ≠ 1) h.2.2.1

/-- **The triangle has infinitely many classes.** -/
theorem tri_not_finiteClasses : ¬ tri.FiniteClasses selectStable := fun hf => by
  obtain ⟨t, l, hw, hcl, -⟩ := tri_closedWalk
  have ha := (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic
    (supportBelow _) (atMostOnePartner (by decide) (by decide))
    (Locations.LocatedAt.renamingLinked (locatedAt (L := L) (by decide)))).mp hf
  exact ha t l hw hcl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **And infinitely many entries**: `b`'s uncoloured `X` is free, so the covers' entries have
ever more rays. -/
theorem tri_not_finiteEntries : ¬ NormalisingEntries hMGU selectStable tri := by
  obtain ⟨t, l, hw, hcl, ht⟩ := tri_closedWalk
  refine RawConstellation.not_finiteEntries_of_closedWalk hMGU (supportBelow _)
    (uniquePartners (by decide) (by decide) (by decide))
    (Locations.LocatedAt.renamingLinked (locatedAt (L := L) (by decide))) hw hcl ⟨2, ?_, ?_⟩
  · rw [ht]
    exact RawConstellation.self_mem_component (supportBelow _) rfl
  · obtain ⟨r, -, er⟩ := exists_ray (ls := [sa', sb', sb]) (j := 2) (q := 2) rfl
    exact ⟨r, by rw [er]; exact id⟩


/-! ## The global par, in general -/

section Generic

variable {U : PreBehaviour signature} (hU : PreBehaviour.BaseUniverse selectStable U)
  {L₁ L₂ L : StableSite → Prop} (hL : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) (h₁ : ∀ ℓ, L₁ ℓ → L ℓ)
  (h₂ : ∀ ℓ, L₂ ℓ → L ℓ) {A B : PreBehaviour signature}
include hU hL h₁ h₂

/-- **A test at `B`'s sites is a test of `A`** in `𝒰_L`, for `A` of `𝒰_{L₁}`: they have no link
across. -/
theorem crossed_test (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    {a' : RawConstellation signature} (ha' : stableLocations.UniverseAt selectStable U L₂ a') :
    PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) A a' :=
  ⟨Locations.UniverseAt.mono h₂ ha', fun a ha => Locations.UniverseAt.mono
    (fun ℓ h => h.elim (h₁ ℓ) (h₂ ℓ)) (Locations.UniverseAt.disjointUnion hU hL (hA a ha) ha')⟩

/-- **A member of the global par meets every crossed pair of tests.** If `Θ` lies in `A ⅋ B` with
every orthogonal in `𝒰_L` (`PreBehaviour.parIn`), `b′` is a test of `B` in `𝒰_L`, and `a′` lies in
`𝒰_{L₂}`, at `B`'s sites, with `a′ ⊎ b′` in `𝒰_L`, then `(a′ ⊎ b′) ⊎ Θ` lies in `𝒰_L`: `a′` is a
test of `A`, so `a′ ⊎ b′` lies in `A^⊥ ⊗ B^⊥`. -/
theorem parIn_crossed (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    {a' b' Θ : RawConstellation signature}
    (hb' : PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) B b')
    (ha' : stableLocations.UniverseAt selectStable U L₂ a')
    (hab' : stableLocations.UniverseAt selectStable U L (a'.disjointUnion b'))
    (hΘ : PreBehaviour.parIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) A B Θ) :
    stableLocations.UniverseAt selectStable U L ((a'.disjointUnion b').disjointUnion Θ) :=
  hΘ.2 _ ((Locations.isPole_universeAt hU L).mem_biorthogonalIn
    ⟨a', b', crossed_test hU hL h₁ h₂ hA ha', hb', rfl⟩ hab')

end Generic

/-- **The global par lies in the local par**, for any base and any pre-behaviours: an orthogonal
taken in `𝒰_{L₁}` lies in the one taken in `𝒰_L`, so the local tensor of the orthogonals lies in
the global one, whose orthogonal is the global par. -/
theorem parIn_subset_localParAt {U : PreBehaviour signature} {L₁ L₂ L : StableSite → Prop}
    {A B : PreBehaviour signature} (h₁ : ∀ ℓ, L₁ ℓ → L ℓ) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ)
    (Θ : RawConstellation signature)
    (hΘ : PreBehaviour.parIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) A B Θ) :
    localParAt U L₁ L₂ L A B Θ := by
  have sub : ∀ {L' : StableSite → Prop} {X : PreBehaviour signature}, (∀ ℓ, L' ℓ → L ℓ) →
      ∀ Φ, PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L')
          (stableLocations.OrthogonalAt selectStable U L') X Φ →
        PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
          (stableLocations.OrthogonalAt selectStable U L) X Φ := fun h Φ hΦ =>
    ⟨Locations.UniverseAt.mono h hΦ.1, fun x hx => Locations.UniverseAt.mono h (hΦ.2 x hx)⟩
  refine PreBehaviour.orthogonalIn_antitone (h := fun χ hχ => ?_) Θ hΘ
  refine PreBehaviour.orthogonalIn_antitone (h := PreBehaviour.orthogonalIn_antitone (h := ?_)) χ hχ
  rintro _ ⟨x, y, hx, hy, rfl⟩
  exact ⟨x, y, sub h₁ x hx, sub h₂ y hy, rfl⟩


/-! ## The global par in a normalising universe -/

section Concrete

variable {U : PreBehaviour signature} (hU : PreBehaviour.BaseUniverse selectStable U)
  (hcl : ∀ Φ, Φ.FiniteClasses selectStable → U Φ)

/-- **`A = {∅}^⊥`** at `L₁ = {(0, l)}`, relative to `𝒰_{L₁}`. -/
def A (U : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L₁)
    (stableLocations.OrthogonalAt selectStable U L₁) fun Ψ => Ψ = emptyConstellation signature

/-- **`B = {b′}^⊥`** at `L₂ = {c₁, c₂, c₃}`, relative to `𝒰_{L₂}`. -/
def B (U : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L₂)
    (stableLocations.OrthogonalAt selectStable U L₂) fun Ψ => Ψ = b'

include hU hcl

omit hU in
/-- **`b′` and `a′` lie in `𝒰_{L₂}`.** -/
theorem b'_mem : stableLocations.UniverseAt selectStable U L₂ b' :=
  ⟨hcl _ b'_finiteClasses, locatedAt (by decide)⟩

omit hU in
/-- See `b'_mem`. -/
theorem a'_mem : stableLocations.UniverseAt selectStable U L₂ a' :=
  ⟨hcl _ a'_finiteClasses, locatedAt (by decide)⟩

omit hcl in
/-- **`A` and `B` are behaviours** relative to their located universes. -/
theorem A_isBehaviourIn :
    PreBehaviour.IsBehaviourIn (stableLocations.UniverseAt selectStable U L₁)
      (stableLocations.OrthogonalAt selectStable U L₁) (A U) :=
  ⟨_, fun Ψ (e : Ψ = emptyConstellation signature) =>
    e ▸ (Locations.isPole_universeAt hU L₁).hasEmptyTest.1, rfl⟩

omit hU in
/-- See `A_isBehaviourIn`. -/
theorem B_isBehaviourIn :
    PreBehaviour.IsBehaviourIn (stableLocations.UniverseAt selectStable U L₂)
      (stableLocations.OrthogonalAt selectStable U L₂) (B U) :=
  ⟨_, fun Ψ (e : Ψ = b') => e ▸ b'_mem hcl, rfl⟩

omit hcl in
/-- **`∅ ∈ A`.** -/
theorem A_empty : A U (emptyConstellation signature) :=
  have hP := Locations.isPole_universeAt hU L₁
  ⟨hP.hasEmptyTest.1, fun Ψ (e : Ψ = emptyConstellation signature) =>
    e ▸ hP.hasEmptyTest.2 _ hP.hasEmptyTest.1⟩

/-- **`b ∈ B`**: `b′ ⊎ b` has one link, by `c₁`. -/
theorem b_B : B U b :=
  ⟨⟨hcl _ b_finiteClasses, locatedAt (by decide)⟩, fun Ψ (e : Ψ = b') => e ▸
    ⟨(hU.congr (pairEquiv sb' sb)).mpr (hcl _ b'b_finiteClasses),
      Locations.LocatedAt.disjointUnion (locatedAt (by decide)) (locatedAt (by decide))⟩⟩

/-- **`b′` is a test of `B` in `𝒰_L`.** -/
theorem b'_test :
    PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) (B U) b' :=
  ⟨Locations.UniverseAt.mono (fun _ => Or.inr) (b'_mem hcl),
    fun _ hx => Locations.UniverseAt.mono (fun _ => Or.inr)
      (((Locations.isPole_universeAt hU L₂).congr (RawConstellation.disjointUnion_comm _ _)).mp
        (hx.2 _ rfl))⟩

/-- **`a′ ⊎ b′` lies in `𝒰_L`**: one link, by `c₃`. -/
theorem a'b'_mem : stableLocations.UniverseAt selectStable U L (a'.disjointUnion b') :=
  ⟨(hU.congr (pairEquiv sa' sb')).mpr (hcl _ a'b'_finiteClasses),
    Locations.LocatedAt.disjointUnion (locatedAt (by decide)) (locatedAt (by decide))⟩

/-- **`∅ ⊎ b` lies in `A ⊗ B`**, computed in `𝒰_L`. -/
theorem mem_tensorIn :
    PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) (A U) (B U)
      ((emptyConstellation signature).disjointUnion b) :=
  Locations.pretensor_subset_tensorIn_universeAt hU apart (fun _ => Or.inl) (fun _ => Or.inr)
    (fun _ h => PreBehaviour.lemma6_6_in (A_isBehaviourIn hU) h)
    (fun _ h => PreBehaviour.lemma6_6_in (B_isBehaviourIn hcl) h) _
    ⟨_, _, A_empty hU, b_B hU hcl, rfl⟩

/-- **`∅ ⊎ b` is not in the global `A ⅋ B`** when the triangle diverges in `U`: against the
crossed pair `a′ ⊎ b′` of `A^⊥ ⊗ B^⊥`, the union presents the triangle. -/
theorem not_parIn (hdiv : ¬ U tri) :
    ¬ PreBehaviour.parIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) (A U) (B U)
      ((emptyConstellation signature).disjointUnion b) := fun hpar => by
  have h := parIn_crossed hU apart (fun _ => Or.inl) (fun _ => Or.inr)
    (fun _ h => PreBehaviour.lemma6_6_in (A_isBehaviourIn hU) h) (b'_test hU hcl)
    (a'_mem hcl) (a'b'_mem hU hcl) hpar
  exact hdiv ((hU.congr (((pairEquiv sa' sb').disjointUnion
    (RawConstellation.disjointUnion_empty_left b)).trans
      (RawConstellation.ofListAppend [starOf sa', starOf sb'] [starOf sb]).symm)).mp h.1)

/-- **MIX fails for the global par** when the triangle diverges in `U`: `∅ ⊎ b` lies in `A ⊗ B`
and not in `A ⅋ B`, every orthogonal taken in `𝒰_L`. -/
theorem mix_fails (hdiv : ¬ U tri) :
    ¬ ∀ Θ, PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U L)
        (stableLocations.OrthogonalAt selectStable U L) (A U) (B U) Θ →
      PreBehaviour.parIn (stableLocations.UniverseAt selectStable U L)
        (stableLocations.OrthogonalAt selectStable U L) (A U) (B U) Θ := fun hmix =>
  not_parIn hU hcl hdiv (hmix _ (mem_tensorIn hU hcl))

/-- **The global and the local par differ** on these behaviours at disjoint sites: `∅ ⊎ b` lies in
the local par (`tensorIn_subset_localParAt`), not in the global one. -/
theorem localParAt_not_parIn (hdiv : ¬ U tri) :
    localParAt U L₁ L₂ L (A U) (B U) ((emptyConstellation signature).disjointUnion b) ∧
      ¬ PreBehaviour.parIn (stableLocations.UniverseAt selectStable U L)
        (stableLocations.OrthogonalAt selectStable U L) (A U) (B U)
        ((emptyConstellation signature).disjointUnion b) :=
  ⟨tensorIn_subset_localParAt hU apart (fun _ => Or.inl) (fun _ => Or.inr) _ (mem_tensorIn hU hcl),
    not_parIn hU hcl hdiv⟩

omit hU hcl in
/-- **`A` and `B` are disjoint**, as no-link-across (`PreBehaviour.Disjoint`): their sites are
apart. -/
theorem A_B_disjoint : PreBehaviour.Disjoint selectStable (A U) (B U) := fun _ _ hx hy =>
  Locations.LocatedAt.noLinkAcross apart hx.1.2 hy.1.2

/-- **Their orthogonals in `𝒰_L` are not**: the crossed test `a′` of `A` and the test `b′` of `B`
are linked by `c₃`. -/
theorem orthogonals_not_disjoint :
    ¬ PreBehaviour.Disjoint selectStable
      (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
        (stableLocations.OrthogonalAt selectStable U L) (A U))
      (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
        (stableLocations.OrthogonalAt selectStable U L) (B U)) := fun h => by
  obtain ⟨r, -, er⟩ := exists_ray (ls := [sa']) (j := 0) (q := 1) rfl
  obtain ⟨s, -, es⟩ := exists_ray (ls := [sb']) (j := 0) (q := 1) rfl
  exact (h a' b' (crossed_test hU apart (fun _ => Or.inl) (fun _ => Or.inr)
    (fun _ h => PreBehaviour.lemma6_6_in (A_isBehaviourIn hU) h) (a'_mem hcl))
    (b'_test hU hcl) r s).1 (by rw [er, es]; exact dual_rayOf_iff.mpr (by decide))

end Concrete

/-! ## Counting classes and on sets of entries -/

/-- **MIX fails for the global par, counting classes.** -/
theorem mix_fails_classes :
    ¬ ∀ Θ, PreBehaviour.tensorIn (stableLocations.NormalisingClassesAt selectStable L)
        (stableLocations.OrthogonalFinClassesAt selectStable L)
        (A (NormalisingClasses selectStable)) (B (NormalisingClasses selectStable)) Θ →
      PreBehaviour.parIn (stableLocations.NormalisingClassesAt selectStable L)
        (stableLocations.OrthogonalFinClassesAt selectStable L)
        (A (NormalisingClasses selectStable)) (B (NormalisingClasses selectStable)) Θ :=
  mix_fails (baseUniverse_normalisingClasses selectStable) (fun _ h => h) tri_not_finiteClasses

/-- **And on sets of entries**, for every `hMGU`. -/
theorem mix_fails_entries
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ¬ ∀ Θ, PreBehaviour.tensorIn (stableLocations.NormalisingEntriesAt hMGU selectStable L)
        (stableLocations.OrthogonalFinAt hMGU selectStable L)
        (A (NormalisingEntries hMGU selectStable)) (B (NormalisingEntries hMGU selectStable)) Θ →
      PreBehaviour.parIn (stableLocations.NormalisingEntriesAt hMGU selectStable L)
        (stableLocations.OrthogonalFinAt hMGU selectStable L)
        (A (NormalisingEntries hMGU selectStable)) (B (NormalisingEntries hMGU selectStable)) Θ :=
  mix_fails (baseUniverse_normalisingEntries hMGU selectStable)
    (fun _ h => finiteEntries_of_finiteClasses hMGU h) (tri_not_finiteEntries hMGU)

/-! ## In the unrestricted universe, tests at apart sites do not separate members -/

/-- A site that neither test uses. -/
def k : StableSite := .position (0, [.left])

/-- **`{[−(0, l)(X)]}^⊥`** for `⊥^fin` counting classes, over all constellations. -/
def A₀ : PreBehaviour signature :=
  PreBehaviour.orthogonal (OrthogonalFinClasses selectStable) fun Ψ => Ψ = con [[some (false, g)]]

/-- **`{[−(0, ε)(X)]}^⊥`**, likewise. -/
def B₀ : PreBehaviour signature :=
  PreBehaviour.orthogonal (OrthogonalFinClasses selectStable) fun Ψ => Ψ = con [[some (false, c₁)]]

/-- **`[+k(X)] ∈ A₀` and `[−k(X)] ∈ B₀`**: no ray of either test is at `k`, so each union has
no link. -/
theorem junk_mem : A₀ (con [[some (true, k)]]) ∧ B₀ (con [[some (false, k)]]) :=
  ⟨fun _ (e : _ = _) => e ▸ RawConstellation.FiniteClasses.of_presentationEquiv (pairEquiv _ _).symm
      (finiteClasses_of (atMostOnePartner (by decide) (by decide))
        (acyclic_of_unlinked (by decide) (by decide))),
    fun _ (e : _ = _) => e ▸
      RawConstellation.FiniteClasses.of_presentationEquiv (pairEquiv _ _).symm
      (finiteClasses_of (atMostOnePartner (by decide) (by decide))
        (acyclic_of_unlinked (by decide) (by decide)))⟩

/-- **So `A₀` and `B₀` are not disjoint** as no-link-across, though their tests are at apart sites:
`[+k(X)]` and `[−k(X)]` are linked. -/
theorem junk_not_disjoint : ¬ PreBehaviour.Disjoint selectStable A₀ B₀ := fun h => by
  obtain ⟨r, -, er⟩ := exists_ray (ls := [[some (true, k)]]) (j := 0) (q := 0) rfl
  obtain ⟨s, -, es⟩ := exists_ray (ls := [[some (false, k)]]) (j := 0) (q := 0) rfl
  exact (h _ _ junk_mem.1 junk_mem.2 r s).1 (by rw [er, es]; exact dual_rayOf_iff.mpr (by decide))

end TranscendentalSyntax.MLL.ParDisjointnessExamples
