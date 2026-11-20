import TranscendentalSyntax.LocatedComposition
import TranscendentalSyntax.LocatedPolarityFlip

/-!
# The multi-leaf transport: a one-star premise through a compound cut wiring

#58's C3 programme, the multi-leaf transport #320's review (section 2) asks for, generalising
#317's `transport_atomic` from one atom to a compound cut formula. A reconstruction (#58's
evidence label 6), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask
for, under `hMGU`, at #294's stable sites, counting classes, up to equivalence of presentations
(multiplicities included). `K_A` is #312's `cutWiring`, a leafwise elaboration motivated by ES2022
Def 4.17, not a proved translation of it.

**The theorem** (`transport_leafPremise`, `transport_leafPremise_flip`). For a formula `A` with
`n` leaf routes `π₀, …, πₙ₋₁` (`Formula.leafRoutes`, distinct: `Formula.leafRoutes_nodup`), indices
`k ≠ m`, `K_A = cutWiring A k m` (one star `[−(k, πᵢ)(X), −(m, πᵢ)(X)]` per leaf) and the
**one-star premise** `Q = [+(m, π₀)(X), …, +(m, πₙ₋₁)(X)]` (`leafPremise`):
`Ex(K_A ⊎ Q) ≃ [−(k, π₀)(X), …, −(k, πₙ₋₁)(X)] = ρ(flip Q)` for every relocation `ρ` sending each
`(m, πᵢ)` to `(k, πᵢ)`. The precise hypotheses: `Δ` empty; one variable in every ray; `Q` one star
whose rays are exactly one positive selected ray at each leaf of `A^⊥`, in the order of the leaf
routes (any order is the same up to presentation); no other link through the interface, as
`K_A ⊎ Q` has no other ray. With `Δ` empty the flip at the interface is the flip of all of `Q`.

**The proof** (`wired_execution`), for `n` leaves at any `2n` distinct sites
(`TransportSites`): `K_A ⊎ Q` is presented as one list, the cut stars then the premise (`wired`).
For the leaf colours of `A^⊥` (`leafColours`) each ray there has exactly one partner, the cut star
of leaf `i` against the premise's ray `i` (`wired_uniquePartners`); these colours and all the site
colours select the same links (`wired_sameLinks`); every link has a cut star at one end, which has
one such ray, so there is no cycle (`wired_acyclic`). So `K_A ⊎ Q` is one tree component, a star
centred on `Q`, and its entry is the star of its free rays (#209's
`rayInjectiveExecution_oneVariable_eq`): a port is free exactly when it is a cut star's ray at
`A` (`wired_freePort_iff`), in the order of the leaves (`wiredOrder`), so the entry is
`[−(k, π₀)(X), …]` (`wired_entry`).

**Scope.** `leafPremise A m` is one star with one ray per leaf. For `n > 2` that is not the
binary-star vehicle of a cut-free derivation (#315's `LocatedProofLike`), and for `n = 1` it is a
unary star, so this is a special-shaped computation, not cut transport for all compound proof-net
translations; the typed example has `n = 2`, where the star is binary.

**Conjectured, not proved.** A premise with several stars, each holding some of the leaves, and
`Δ` rays, would transport componentwise, `Δ` rays kept with their signs (as in `transport_atomic`),
under side conditions still to be stated and proved: each interface leaf used exactly once, the
extra and context sites disjoint from the interface, no links between the premise's stars through
the interface, and an order of free ports. With mixed polarities or internally linked `Q`, one
component per star is not automatic.

**What is not claimed.** No membership: whether `Ex(K_A ⊎ Q)` lies in `⟦A⟧^⊥` is the transported
condition of `LinearCutTransport`, checked on an instance in `TypedCompoundCutExamples`. Not
`Ex(flip R) ≃ flip(Ex R)` in general: the transport is the flip of `Q`, not the flip of an
execution. Not ES2022 Lemma 4.18 or Thm 4.19 at the stable sites.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## The wiring and the premise -/

/-- **The sites of a multi-leaf transport**: `n` leaves, `a i` the leaf `i` of `A` and `b i` the
leaf `i` of `A^⊥`, the `2n` sites pairwise distinct. -/
structure TransportSites (n : Nat) (a b : Nat → StableSite) : Prop where
  a_inj : ∀ {i j : Nat}, i < n → j < n → a i = a j → i = j
  b_inj : ∀ {i j : Nat}, i < n → j < n → b i = b j → i = j
  ab : ∀ {i j : Nat}, i < n → j < n → a i ≠ b j

section Wiring

variable (n : Nat) (a b : Nat → StableSite)

/-- **The cut stars** `[−a i(X), −b i(X)]`, `i < n`. -/
def wireStars : List (RawStar signature) := (List.range n).map fun i => cutStar (a i) (b i)

/-- **The one-star premise** `[+b 0(X), …, +b (n−1)(X)]`: one positive ray at each leaf of `A^⊥`. -/
def premiseStar : RawStar signature := ⟨n, fun i => stableRay true (b i.val)⟩

/-- **Its transport** `[−a 0(X), …, −a (n−1)(X)]`: the premise flipped and moved to `A`'s leaves. -/
def transportStar : RawStar signature := ⟨n, fun i => stableRay false (a i.val)⟩

/-- **The wiring and the premise as one list**: the cut star of leaf `i` at `i`, the premise at
`n`. -/
def wired : RawConstellation signature :=
  RawConstellation.ofList (wireStars n a b ++ [premiseStar n b])

/-- **The colours of `A^⊥`'s leaves.** -/
def leafColours : Bool → Nat → Prop := fun _ f => ∃ i, i < n ∧ f = (b i).colour

variable {n a b}

theorem wired_of_lt {j : Nat} (hj : j < n) : wired n a b j = some (cutStar (a j) (b j)) := by
  unfold wired RawConstellation.ofList wireStars
  rw [List.getElem?_append_left (by simpa using hj)]
  simp [hj]

theorem wired_n : wired n a b n = some (premiseStar n b) := by
  unfold wired RawConstellation.ofList wireStars
  rw [List.getElem?_append_right (by simp)]
  simp

theorem wired_isSome_iff {j : Nat} : (wired n a b j).isSome ↔ j ≤ n := by
  unfold wired
  rw [RawConstellation.ofList_isSome_iff]
  simp [wireStars]
  omega

/-- **Every ray of the wiring**: a cut star's `−a j` or `−b j`, or the premise's `+b i`. -/
theorem wired_ray {j : Nat} (r : IndexedRay (wired n a b) j) :
    (j < n ∧ r.index.val < 2 ∧
        r.value = if r.index.val = 0 then stableRay false (a j) else stableRay false (b j)) ∨
      (j = n ∧ r.index.val < n ∧ r.value = stableRay true (b r.index.val)) := by
  have hj : j ≤ n := wired_isSome_iff.mp r.isSome
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · have hf := wired_of_lt (a := a) (b := b) hj
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hf))
    refine .inl ⟨hj, by have := r.index.isLt; omega, ?_⟩
    exact IndexedRay.value_of_binaryStar r hf
  · have hf := wired_n (a := a) (b := b) (n := j)
    obtain ⟨cnt, st, fd, k⟩ := r
    rw [hf] at fd
    have h' := Option.some.inj fd
    unfold premiseStar at h'
    cases h'
    exact .inr ⟨rfl, k.isLt, rfl⟩

/-- The ray of a cut star at a position. -/
def wireRay {j : Nat} (hj : j < n) (m : Nat) (hm : m < 2) : IndexedRay (wired n a b) j :=
  { count := 2, star := (cutStar (a j) (b j)).2, found := wired_of_lt hj, index := ⟨m, hm⟩ }

/-- The ray of the premise at a position. -/
def premiseRay {i : Nat} (hi : i < n) : IndexedRay (wired n a b) n :=
  { count := n, star := (premiseStar n b).2, found := wired_n, index := ⟨i, hi⟩ }

theorem wireRay_value {j : Nat} (hj : j < n) (m : Nat) (hm : m < 2) :
    (wireRay (a := a) (b := b) hj m hm).value =
      if m = 0 then stableRay false (a j) else stableRay false (b j) := by
  show (if m = 0 then _ else _) = _
  rfl

theorem premiseRay_value {i : Nat} (hi : i < n) :
    (premiseRay (a := a) (b := b) hi).value = stableRay true (b i) := rfl

/-! ## Links of the wiring -/

private theorem hasSelected_stableRay {A : Bool → Nat → Prop} {p : Bool} {ℓ : StableSite} :
    HasSelectedColour A (stableRay p ℓ) ↔ A p ℓ.colour :=
  ⟨fun h => h.elim id fun ⟨_, h⟩ => h.elim, Or.inl⟩

private theorem colour_eq_iff {ℓ ℓ' : StableSite} : ℓ.colour = ℓ'.colour ↔ ℓ = ℓ' :=
  ⟨StableSite.colour_injective, fun h => h ▸ rfl⟩

/-- **The links of the wiring**: the cut star of leaf `j`'s ray at `A^⊥` and the premise's ray at
`j`. -/
def WireLink (n : Nat) (j m j' m' : Nat) : Prop :=
  (j < n ∧ m = 1 ∧ j' = n ∧ m' = j) ∨ (j = n ∧ m < n ∧ j' = m ∧ m' = 1)

variable (h : TransportSites n a b)
include h

/-- **Two rays of the wiring are dual, for any selection, only at a link.** -/
theorem wired_link_of_dual {C : Bool → Nat → Prop} {j j' : Nat} {r : IndexedRay (wired n a b) j}
    {s : IndexedRay (wired n a b) j'} (hd : Dual C r.value s.value) :
    WireLink n j r.index.val j' s.index.val := by
  rcases wired_ray r with ⟨hj, hm, hv⟩ | ⟨rfl, hm, hv⟩ <;>
    rcases wired_ray s with ⟨hj', hm', hv'⟩ | ⟨rfl, hm', hv'⟩ <;> rw [hv, hv'] at hd
  · split at hd <;> split at hd <;> simp [dual_stableRay_iff] at hd
  · split at hd
    · obtain ⟨-, -, -, e⟩ := dual_stableRay_iff.mp hd
      exact absurd e (h.ab hj hm')
    · obtain ⟨-, -, -, e⟩ := dual_stableRay_iff.mp hd
      have := h.b_inj hj hm' e
      exact .inl ⟨hj, by omega, rfl, this.symm⟩
  · split at hd
    · obtain ⟨-, -, -, e⟩ := dual_stableRay_iff.mp hd
      exact absurd e.symm (h.ab hj' hm)
    · obtain ⟨-, -, -, e⟩ := dual_stableRay_iff.mp hd
      have := h.b_inj hm hj' e
      exact .inr ⟨rfl, hm, this.symm, by omega⟩
  · simp [dual_stableRay_iff] at hd

/-- **A link of the wiring is dual for any selection holding the leaf colours of `A^⊥`.** -/
theorem wired_dual_of_link {C : Bool → Nat → Prop} (hC : ∀ p i, i < n → C p (b i).colour)
    {j j' : Nat} {r : IndexedRay (wired n a b) j} {s : IndexedRay (wired n a b) j'}
    (hl : WireLink n j r.index.val j' s.index.val) : Dual C r.value s.value := by
  rcases hl with ⟨hj, hm, rfl, hm'⟩ | ⟨rfl, hm, rfl, hm'⟩
  · rcases wired_ray r with ⟨-, -, hv⟩ | ⟨e, -, -⟩
    · rcases wired_ray s with ⟨e', -, -⟩ | ⟨-, -, hv'⟩
      · omega
      · rw [hv, hv', hm, hm']
        exact dual_stableRay_iff.mpr ⟨hC _ _ hj, hC _ _ hj, rfl, rfl⟩
    · omega
  · rcases wired_ray r with ⟨e, -, -⟩ | ⟨-, -, hv⟩
    · omega
    · rcases wired_ray s with ⟨-, -, hv'⟩ | ⟨e', -, -⟩
      · rw [hv, hv', hm']
        exact dual_stableRay_iff.mpr ⟨hC _ _ hm, hC _ _ hm, rfl, rfl⟩
      · omega

omit h in
theorem leafColours_mem {p : Bool} {i : Nat} (hi : i < n) : leafColours n b p (b i).colour :=
  ⟨i, hi, rfl⟩

omit h in
theorem selectStable_mem {p : Bool} {ℓ : StableSite} : selectStable p ℓ.colour := ⟨ℓ, rfl⟩

/-- **The site colours and the leaf colours of `A^⊥` select the same links.** -/
theorem wired_sameLinks : (wired n a b).SameLinks selectStable (leafColours n b) := fun _ _ =>
  ⟨fun hd => wired_dual_of_link h (fun _ _ hi => leafColours_mem hi) (wired_link_of_dual h hd),
    fun hd => wired_dual_of_link h (fun _ _ _ => selectStable_mem) (wired_link_of_dual h hd)⟩

/-- A ray with a leaf colour of `A^⊥` is a cut star's second ray or a premise ray. -/
theorem wired_selected {j : Nat} {r : IndexedRay (wired n a b) j}
    (hr : HasSelectedColour (leafColours n b) r.value) :
    (j < n ∧ r.index.val = 1) ∨ (j = n ∧ r.index.val < n) := by
  rcases wired_ray r with ⟨hj, hm, hv⟩ | ⟨rfl, hm, -⟩
  · rw [hv] at hr
    split at hr
    · obtain ⟨i, hi, e⟩ := hasSelected_stableRay.mp hr
      exact absurd (colour_eq_iff.mp e) (h.ab hj hi)
    · exact .inl ⟨hj, by omega⟩
  · exact .inr ⟨rfl, hm⟩

/-- **Every ray with a leaf colour of `A^⊥` has exactly one partner.** -/
theorem wired_uniquePartners : (wired n a b).UniquePartners (leafColours n b) := by
  intro j r hr
  have hC : ∀ p i, i < n → leafColours n b p (b i).colour := fun _ _ hi => leafColours_mem hi
  rcases wired_selected h hr with ⟨hj, hm⟩ | ⟨rfl, hm⟩
  · refine ⟨n, premiseRay hj, wired_dual_of_link h hC (.inl ⟨hj, hm, rfl, rfl⟩), ?_⟩
    intro j' s' hd
    rcases wired_link_of_dual h hd with ⟨-, -, e, e'⟩ | ⟨e, -, -, -⟩
    · exact ⟨e, e'⟩
    · omega
  · refine ⟨r.index.val, wireRay hm 1 (by decide), wired_dual_of_link h hC (.inr ⟨rfl, hm, rfl, rfl⟩), ?_⟩
    intro j' s' hd
    rcases wired_link_of_dual h hd with ⟨e, -, -, -⟩ | ⟨-, -, e, e'⟩
    · omega
    · exact ⟨e, e'⟩

/-- **Linked rays have one colour-erased term.** -/
theorem wired_equalLinked : (wired n a b).EqualLinked (leafColours n b) := by
  intro j j' s s' hd
  rcases wired_link_of_dual h hd with ⟨hj, hm, rfl, hm'⟩ | ⟨rfl, hm, rfl, hm'⟩
  · rcases wired_ray s with ⟨-, -, hv⟩ | ⟨e, -, -⟩
    · rcases wired_ray s' with ⟨e', -, -⟩ | ⟨-, -, hv'⟩
      · omega
      · rw [hv, hv', hm, hm']
        rfl
    · omega
  · rcases wired_ray s with ⟨e, -, -⟩ | ⟨-, -, hv⟩
    · omega
    · rcases wired_ray s' with ⟨-, -, hv'⟩ | ⟨e', -, -⟩
      · rw [hv, hv', hm']
        rfl
      · omega

omit h in
private theorem stableRay_oneVariable (p : Bool) (ℓ : StableSite) :
    (stableRay p ℓ).HasVar 0 ∧ ∀ z, (stableRay p ℓ).HasVar z → z = 0 := by
  have hpos : 0 < (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity := by
    rw [show (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity =
      signature.arity ℓ.colour from rfl, arity_of_colourable ℓ.colour_colourable]
    exact Nat.one_pos
  exact ⟨⟨⟨0, hpos⟩, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

omit h in
/-- **Every ray has the one variable `X`.** -/
theorem wired_oneVariable : (wired n a b).OneVariable := by
  intro j r
  rcases wired_ray r with ⟨-, -, hv⟩ | ⟨-, -, hv⟩ <;> rw [hv]
  · split <;> exact stableRay_oneVariable _ _
  · exact stableRay_oneVariable _ _

omit h in
theorem wired_objective : (wired n a b).Objective := by
  intro j r
  rcases wired_ray r with ⟨-, -, hv⟩ | ⟨-, -, hv⟩ <;> rw [hv]
  · split <;> exact objectiveRay_colouredBy plainTerm_X
  · exact objectiveRay_colouredBy plainTerm_X

omit h in
theorem wired_supportBelow : (wired n a b).SupportBelow (n + 1) := fun j hj => by
  have := wired_isSome_iff.mp hj
  omega

/-- **A cut star has one ray with a leaf colour of `A^⊥`.** -/
theorem wired_atMostOneSelected {j : Nat} (hj : j < n) :
    (wired n a b).AtMostOneSelected (leafColours n b) j := by
  intro r s hr hs
  rcases wired_selected h hr with ⟨-, e⟩ | ⟨e, -⟩ <;>
    rcases wired_selected h hs with ⟨-, e'⟩ | ⟨e'', -⟩
  · omega
  all_goals omega

/-- **The wiring's links for the leaf colours form no cycle**: each joins a cut star, which has
one such ray. -/
theorem wired_acyclic : DependencyAcyclic (wired n a b) (leafColours n b) :=
  RawConstellation.UniquePartners.dependencyAcyclic (wired_uniquePartners h) fun e => by
    rcases wired_link_of_dual h e.dual with ⟨hj, -, -, -⟩ | ⟨-, hm, hj', -⟩
    · exact .inl (wired_atMostOneSelected h hj)
    · exact .inr (wired_atMostOneSelected h (by omega))

/-! ## The one component -/

omit h in
theorem wired_n_isSome : (wired n a b n).isSome := by rw [wired_n]; rfl

/-- **The premise is linked to the cut star of each leaf.** -/
theorem wired_linked {j : Nat} (hj : j < n) : (wired n a b).Linked (leafColours n b) n j :=
  ⟨premiseRay hj, wireRay hj 1 (by decide),
    wired_dual_of_link h (fun _ _ hi => leafColours_mem hi) (.inr ⟨rfl, hj, rfl, rfl⟩)⟩

/-- **The premise reaches every star.** -/
theorem wired_reach {j : Nat} (hj : j ≤ n) : (wired n a b).LinkReach (leafColours n b) n j := by
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · exact RawConstellation.LinkReach.refl.tail (wired_linked h hj)
  · exact .refl

theorem wired_mem {j : Nat} (hj : j ≤ n) : j ∈ (wired n a b).component (leafColours n b) (n + 1) n :=
  (wired n a b).mem_component.mpr ⟨by omega, wired_isSome_iff.mpr hj, wired_reach h hj⟩

/-- The diagram of the wiring's one component, from the premise. -/
noncomputable abbrev wiredDiagram :
    DiagramOver (quotientOfRaw (wired n a b)) (leafColours n b) :=
  presentedDiagramOver ((wired n a b).componentDiagram (n + 1) n wired_supportBelow
    (wired_uniquePartners h) wired_n_isSome)

/-- The vertex of the star at `j`. -/
noncomputable abbrev wiredVertex {j : Nat} (hj : j ≤ n) :
    Fin ((wired n a b).component (leafColours n b) (n + 1) n).length :=
  (wired n a b).componentVertex (n + 1) n (wired_mem h hj)

theorem wiredVertex_label {j : Nat} (hj : j ≤ n) :
    (wiredDiagram h).diagram.presentation.map.vertex (wiredVertex h hj) = j :=
  RawConstellation.componentVertex_label (wired_mem h hj)

/-- The star of a vertex of the component. -/
theorem wired_label_le (v : Fin ((wired n a b).component (leafColours n b) (n + 1) n).length) :
    (wiredDiagram h).diagram.presentation.map.vertex v ≤ n := by
  have hm := List.getElem_mem (l := (wired n a b).component (leafColours n b) (n + 1) n) v.isLt
  obtain ⟨-, hs, -⟩ := (wired n a b).mem_component.mp hm
  exact wired_isSome_iff.mp hs

/-- **A port of the component is free exactly when it is the first ray of a cut star**, `−a j`. -/
theorem wired_freePort_iff (p : RayPort (wiredDiagram h).graph) :
    FreePort (wiredDiagram h) p ↔
      (wiredDiagram h).diagram.presentation.map.vertex p.vertex < n ∧ p.position = 0 := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (wiredDiagram h).rawRayAtAvailablePort p hp.1
    have hsel := (RawConstellation.componentDiagram_freePort_iff wired_supportBelow
      (wired_uniquePartners h) wired_n_isSome p r hr).mp hp
    rcases wired_ray r with ⟨hj, hm, hv⟩ | ⟨-, hm, hv⟩
    · erw [hv] at hsel
      split at hsel
      · exact ⟨hj, by omega⟩
      · exact absurd (hasSelected_stableRay.mpr (leafColours_mem hj)) hsel
    · erw [hv] at hsel
      exact absurd (hasSelected_stableRay.mpr (leafColours_mem hm)) hsel
  · rintro ⟨hj, hpos⟩
    refine (RawConstellation.componentDiagram_freePort_iff wired_supportBelow
      (wired_uniquePartners h) wired_n_isSome p (wireRay hj 0 (by decide)) hpos.symm).mpr ?_
    intro hs
    obtain ⟨i, hi, e⟩ := (hasSelected_stableRay (p := false)
      (ℓ := a ((wiredDiagram h).diagram.presentation.map.vertex p.vertex))).mp hs
    exact h.ab hj hi (colour_eq_iff.mp e)

omit h in
private theorem rayPort_ext {g : FiniteMultigraph} {p p' : RayPort g} (hv : p.vertex = p'.vertex)
    (hp : p.position = p'.position) : p = p' := by
  cases p
  cases p'
  cases hv
  cases hp
  rfl

/-- The free port of the cut star of leaf `i`. -/
noncomputable def wiredPort {i : Nat} (hi : i < n) :
    {p : RayPort (wiredDiagram h).graph // FreePort (wiredDiagram h) p} :=
  ⟨⟨wiredVertex h (Nat.le_of_lt hi), 0⟩,
    (wired_freePort_iff h _).mpr ⟨by rw [wiredVertex_label h (Nat.le_of_lt hi)]; exact hi, rfl⟩⟩

/-- **The free ports, in the order of the leaves.** -/
noncomputable def wiredOrder :
    IndexBijection (Fin n) {p : RayPort (wiredDiagram h).graph // FreePort (wiredDiagram h) p} where
  forward i := wiredPort h i.isLt
  backward p := ⟨(wiredDiagram h).diagram.presentation.map.vertex p.val.vertex,
    ((wired_freePort_iff h p.val).mp p.property).1⟩
  leftInv i := Fin.ext (wiredVertex_label h (Nat.le_of_lt i.isLt))
  rightInv p := by
    obtain ⟨hj, hpos⟩ := (wired_freePort_iff h p.val).mp p.property
    refine Subtype.ext (rayPort_ext ?_ hpos.symm)
    exact RawConstellation.component_vertex_inj
      ((wiredVertex_label h (Nat.le_of_lt hj)))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The class of the component. -/
noncomputable abbrev wiredClass :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (wired n a b)) (leafColours n b) :=
  (wired n a b).componentClass wired_supportBelow (wired_uniquePartners h)
    (RawConstellation.EqualLinked.renamingLinked (wired_equalLinked h)) ⟨n, wired_n_isSome⟩

/-- **The entry of the component is the transport star** `[−a 0(X), …, −a (n−1)(X)]`: its free
rays, in the order of the leaves (#209). -/
theorem wired_entry :
    rayInjectiveExecution hMGU (wiredClass h) = Quotient.mk _ (transportStar n a) := by
  refine rayInjectiveExecution_oneVariable_eq hMGU (wiredDiagram h) rfl wired_oneVariable
    (wired_equalLinked h) (transportStar n a).2 (wiredOrder h) fun i => ?_
  exact (wiredDiagram h).freeRayValue_eq (wiredPort h i.isLt)
    ((wireRay i.isLt 0 (by decide)).castOcc (wiredVertex_label h (Nat.le_of_lt i.isLt)).symm) rfl

/-- **The wiring executes to the transport star**, for the leaf colours, then for all the site
colours (`rayInjectiveExecutionRaw_reselect`). -/
theorem wired_execution :
    (rayInjectiveExecutionRaw hMGU (wired n a b) selectStable).PresentationEquivalent
      (RawConstellation.ofList [transportStar n a]) := by
  have hc := rayInjectiveExecutionRaw_presentationEquivalent_components hMGU
    wired_supportBelow (wired_uniquePartners h)
    (RawConstellation.EqualLinked.renamingLinked (wired_equalLinked h))
    (fun o => (wired_acyclic h).treeComponent (n + 1) o.val)
    (fun _ : Unit => (⟨n, wired_n_isSome⟩ : (wired n a b).Occurrence))
    (fun o => ⟨(), wired_reach h (wired_isSome_iff.mp o.property)⟩)
    (fun _ _ _ => rfl) (code := fun _ => 0) (fun _ _ _ => rfl)
    (star := fun _ => transportStar n a) (fun _ => (wired_entry h hMGU).symm)
  rw [ofFamily_unit] at hc
  obtain ⟨e⟩ := hc
  exact ⟨(rayInjectiveExecutionRaw_reselect hMGU (wired_sameLinks h)).trans e⟩

end Wiring

/-! ## The transport through `K_A` -/

section CutWiring

/-- **The leaf routes of a formula are distinct.** -/
theorem Formula.leafRoutes_nodup : ∀ A : Formula, A.leafRoutes.Nodup
  | .atom _ => by simp [Formula.leafRoutes]
  | .negAtom _ => by simp [Formula.leafRoutes]
  | .tensor a b | .par a b => by
      simp only [Formula.leafRoutes]
      refine List.nodup_append.mpr
        ⟨List.Pairwise.map _ (fun _ _ hne e => hne (List.cons.inj e).2)
          (Formula.leafRoutes_nodup a),
        List.Pairwise.map _ (fun _ _ hne e => hne (List.cons.inj e).2)
          (Formula.leafRoutes_nodup b), ?_⟩
      intro x hx y hy e
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
      cases e
  
/-- The site of the leaf `i` of the formula at the index `k`. -/
def leafSite (A : Formula) (k i : Nat) : StableSite := .address (k, A.leafRoutes.getD i [])

/-- **The sites of `K_A` between the indices `k ≠ m` are those of a transport.** -/
theorem transportSites_leaves (A : Formula) {k m : Nat} (hkm : k ≠ m) :
    TransportSites A.leafRoutes.length (leafSite A k) (leafSite A m) := by
  have inj : ∀ {k i j : Nat}, i < A.leafRoutes.length → j < A.leafRoutes.length →
      leafSite A k i = leafSite A k j → i = j := by
    intro k i j hi hj e
    have e' := congrArg Prod.snd (StableSite.address.inj e)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] at e'
    exact (Formula.leafRoutes_nodup A).eq_of_getElem?_eq hi
      (by rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, e'])
  exact ⟨inj, inj, fun _ _ e => hkm (congrArg Prod.fst (StableSite.address.inj e))⟩

/-- **`K_A` is the cut stars of the leaves.** -/
theorem cutWiring_eq (A : Formula) (k m : Nat) :
    cutWiring A k m = RawConstellation.ofList
      (wireStars A.leafRoutes.length (leafSite A k) (leafSite A m)) := by
  unfold cutWiring wireStars
  congr 1
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range, leafSite, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa using h₂), Option.getD_some]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The one-star premise of `A^⊥`'s leaves at the index `m`**: `[+(m, π₀)(X), …]`, one positive
ray at each leaf, in the order of `Formula.leafRoutes`. -/
abbrev leafPremise (A : Formula) (m : Nat) : RawConstellation signature :=
  RawConstellation.ofList [premiseStar A.leafRoutes.length (leafSite A m)]

/-- **The flip of the one-star premise, moved from `m` to `k`**, is `[−(k, π₀)(X), …]`, for any
relocation sending each leaf of `A^⊥` at `m` to the leaf of `A` at `k`. -/
theorem relocate_flip_leafPremise (A : Formula) {k m : Nat} (ρ : SiteRelocation)
    (hρ : ∀ i, i < A.leafRoutes.length → ρ.map (leafSite A m i) = leafSite A k i) :
    ρ.relocate (flip (leafPremise A m)) =
      RawConstellation.ofList [transportStar A.leafRoutes.length (leafSite A k)] := by
  unfold MLL.flip flipAt
  rw [RawConstellation.mapRays_ofList]
  show (RawConstellation.ofList _).mapRays _ = _
  rw [RawConstellation.mapRays_ofList]
  simp only [List.map_cons, List.map_nil, RawStar.mapRays, premiseStar, transportStar]
  congr
  funext i
  rw [flipRay_stableRay_of_mem (M := fun _ => True) trivial, SiteRelocation.ray_stableRay,
    hρ i.val i.isLt]
  rfl

/-- **The multi-leaf transport, `Δ` empty** (#320's review, section 2): for a compound or atomic
`A` with `n` leaves, `K_A = cutWiring A k m` (`k ≠ m`) and the one-star premise
`Q = [+(m, π₀)(X), …, +(m, πₙ₋₁)(X)]`, one positive ray at each leaf of `A^⊥` and nothing else,
`Ex(K_A ⊎ Q)` is `Q` flipped and moved from `A^⊥`'s leaves to `A`'s, `[−(k, π₀)(X), …]`, up to
equivalence of presentations, multiplicities included. `K_A ⊎ Q` is one tree component (a star
centred on `Q`, `wired_acyclic`), whose entry is its free rays, the cut stars' rays at `A`
(`wired_entry`, #209). -/
theorem transport_leafPremise (A : Formula) {k m : Nat} (hkm : k ≠ m) :
    (rayInjectiveExecutionRaw hMGU ((cutWiring A k m).disjointUnion (leafPremise A m))
      selectStable).PresentationEquivalent
      (RawConstellation.ofList [transportStar A.leafRoutes.length (leafSite A k)]) := by
  rw [cutWiring_eq]
  obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (RawConstellation.ofListAppend _ _).symm
  obtain ⟨e₂⟩ := wired_execution (transportSites_leaves A hkm) hMGU
  exact ⟨e₁.trans e₂⟩

/-- **The same, as a flip and a relocation**: `Ex(K_A ⊎ Q) ≃ ρ(flip Q)`. With `Δ` empty the flip at
the interface is the flip of all of `Q`'s rays. -/
theorem transport_leafPremise_flip (A : Formula) {k m : Nat} (hkm : k ≠ m) (ρ : SiteRelocation)
    (hρ : ∀ i, i < A.leafRoutes.length → ρ.map (leafSite A m i) = leafSite A k i) :
    (rayInjectiveExecutionRaw hMGU ((cutWiring A k m).disjointUnion (leafPremise A m))
      selectStable).PresentationEquivalent (ρ.relocate (flip (leafPremise A m))) := by
  rw [relocate_flip_leafPremise A ρ hρ]
  exact transport_leafPremise hMGU A hkm

end CutWiring

end TranscendentalSyntax.MLL
