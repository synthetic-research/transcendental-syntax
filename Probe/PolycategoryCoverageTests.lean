import Probe.PolycategoryAdmissibleTests

/-!
# Probe (research only, #58 C3): admissibility is not cut out by tests (P9 d′, step 3, (b))

Track P. Every result is [Lean].

**At `⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥`** (leaves `0l, 0r, 1, 2` with signs `+, +, −, −`; `2(k⊗ + 1) = n`), in
the universe `𝒰ᵒ_L` of its leaves `L`:
- `Φ_b = [+0l(x), −1(y), −2(z)] ⊎ [+0r(w)]` (`coverB`) is an admissible arrow
  (`coverB_isAdmissibleArrow`);
- `Φ_miss = [+0l(x), −1(y), −2(z)]` (`coverMiss`) is a member (`coverMiss_mem`) and no admissible
  arrow, as it has no ray at `0r` (`coverMiss_not_isAdmissibleArrow`);
- every constellation orthogonal to `Φ_b` is orthogonal to `Φ_miss` (`orthogonal_coverMiss`).

So no family of tests that every admissible arrow passes has only admissible arrows as the members
that pass it (`not_exists_tests`), and the admissible arrows are not closed under the biorthogonal
they generate (`admissible_biorthogonal_ne`: it contains `Φ_miss`). Compare
`PolycategoryAdmissibleTests`: the members that pass the sign test are all admissible arrows, and
they are closed under the biorthogonal they generate.

**Why** (`orthogonal_dropStar`, for every generic side at any sites, with any signs). A generic side
`G` has a variable of its own at each leaf. A constellation `T` orthogonal to it is a test side (at
most one ray of the tests' sign at each leaf, which unifies with none of `T`'s other rays there),
one substitution for each star solves the links, and exactly one class says that the stars make a
tree. A star of `G` with one ray is an end of the tree: the others reach each other without it
(`linkReach_dropStar`), so they still make one class (`singleClass_dropStar`). So the same holds
over every placement with a generic member that has a star with one ray and another star
(`not_exists_tests_of_oneRay`); which placements have one is not studied here.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open ProbeFormulaAssociativity (placed_testSide placed_holdsSite)
open ProbeDerivations (admissibleAt_of_generic iterPar_subset_placed)
open LocalisedStellar.BlockFacts (Bracketing)
open ProbeFrozenCut (HasSiteRay)

/-! ## Dropping a star with one ray -/

section Drop

variable {σ : Signature} {S : Bool → Nat → Prop} {R : RawConstellation σ} {o : Nat}

/-- **`R` without its star `o`.** -/
noncomputable def dropStar (R : RawConstellation σ) (o : Nat) : RawConstellation σ :=
  part (· ≠ o) R

theorem rayRef_dropStar {k p : Nat} {x : Term σ} :
    (dropStar R o).rayRef k p = some x ↔ k ≠ o ∧ R.rayRef k p = some x := by
  unfold dropStar
  rw [part_rayRef]
  by_cases hk : k = o
  · simp [hk]
  · simp [hk]

theorem dropStar_isSome {k : Nat} : (dropStar R o k).isSome ↔ k ≠ o ∧ (R k).isSome :=
  part_isSome

theorem linkedRefs_dropStar {a b : Nat × Nat} (h : (dropStar R o).LinkedRefs S a b) :
    R.LinkedRefs S a b := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  exact ⟨x, y, (rayRef_dropStar.mp hx).2, (rayRef_dropStar.mp hy).2, hd⟩

/-- **A star with one ray is an end of the paths of links**: the other stars reach each other
without it. -/
theorem linkReach_dropStar (hone : R.AtMostOnePartner S)
    (ho : ∀ p x, R.rayRef o p = some x → p = 0) {i j : Nat} (h : R.LinkReach S i j) (hi : i ≠ o) :
    (j ≠ o → (dropStar R o).LinkReach S i j) ∧
      (j = o → ∀ k, R.Linked S k o → (dropStar R o).LinkReach S i k) := by
  induction h with
  | refl => exact ⟨fun _ => .refl, fun e => absurd e hi⟩
  | @tail j j' hj hl ih =>
      -- the two ends of a link of `o` are the one ray of `o`
      have partner : ∀ {k k' : Nat}, R.Linked S k o → R.Linked S k' o → k = k' :=
        fun {k k'} ⟨r, q, hd⟩ ⟨r', q', hd'⟩ => by
          have e : q.index.val = q'.index.val := by
            rw [ho _ _ q.rayRef_eq, ho _ _ q'.rayRef_eq]
          have h₁ : R.LinkedRefs S (o, q.index.val) (k, r.index.val) :=
            ⟨_, _, q.rayRef_eq, r.rayRef_eq, hd.symm⟩
          have h₂ : R.LinkedRefs S (o, q.index.val) (k', r'.index.val) :=
            ⟨_, _, by rw [e]; exact q'.rayRef_eq, r'.rayRef_eq, hd'.symm⟩
          exact congrArg Prod.fst (RawConstellation.atMostOnePartner_iff_linked.mp hone _ _ _ h₁ h₂)
      by_cases hjo : j = o
      · subst hjo
        refine ⟨fun hj' => ih.2 rfl j' ?_, fun _ => ih.2 rfl⟩
        obtain ⟨r, q, hd⟩ := hl
        exact ⟨q, r, hd.symm⟩
      · refine ⟨fun hj' => .tail (ih.1 hjo) ?_, fun e k hk => ?_⟩
        · obtain ⟨r, q, hd⟩ := hl
          exact RawConstellation.linked_of_rayRef (a := (j, r.index.val)) (b := (j', q.index.val))
            (rayRef_dropStar.mpr ⟨hjo, r.rayRef_eq⟩) (rayRef_dropStar.mpr ⟨hj', q.rayRef_eq⟩) hd
        · subst e
          rw [partner hk hl]
          exact ih.1 hjo

/-- **Dropping a star with one ray keeps exactly one class**, when a substitution for each star
solves the links and another star is left: the stars make a tree, and the star is an end of it. -/
theorem singleClass_dropStar {N : Nat} (hN : R.SupportBelow N) (hone : R.AtMostOnePartner S)
    {κ : Nat → Nat → Term σ} (hκ : R.LinksSolvedBySubstitutions S κ) (hs : R.SingleClass S)
    (ho : ∀ p x, R.rayRef o p = some x → p = 0) (hne : ∃ k, k ≠ o ∧ (R k).isSome) :
    (dropStar R o).AtMostOnePartner S ∧ (dropStar R o).SingleClass S := by
  have hone' : (dropStar R o).AtMostOnePartner S :=
    RawConstellation.atMostOnePartner_iff_linked.mpr fun a b c hb hc =>
      RawConstellation.atMostOnePartner_iff_linked.mp hone a b c (linkedRefs_dropStar hb)
        (linkedRefs_dropStar hc)
  have hac : DependencyAcyclic R S :=
    hone.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions hN hκ hs
  have hreach := ((hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ hac).mp hs).2
  obtain ⟨k, hk, hk'⟩ := hne
  refine ⟨hone', singleClass_of_solvedTreeBySubstitutions (N := N) (κ := κ)
    (fun n hn => hN n (dropStar_isSome.mp hn).2) hone' ?_
    ⟨⟨k, dropStar_isSome.mpr ⟨hk, hk'⟩⟩⟩ (fun a b => ?_) (fun {i j} r q hd => ?_)⟩
  · exact DependencyAcyclic.of_sameRefs (fun a b v w hv hw hd =>
      ⟨v, w, (rayRef_dropStar.mp hv).2, (rayRef_dropStar.mp hw).2, hd⟩) hac
  · have ha := dropStar_isSome.mp a.property
    have hb := dropStar_isSome.mp b.property
    exact (linkReach_dropStar hone ho (hreach ⟨a.val, ha.2⟩ ⟨b.val, hb.2⟩) ha.1).1 hb.1
  · obtain ⟨r₀, -, e₀⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_dropStar.mp r.rayRef_eq).2
    obtain ⟨q₀, -, e₁⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_dropStar.mp q.rayRef_eq).2
    rw [← e₀, ← e₁] at hd ⊢
    exact hκ r₀ q₀ hd

end Drop

/-! ## A star of a generic side with one ray is seen by no test -/

section Generic

variable {L : StableSite → Prop} {s : StableSite → Bool} {G T : RawConstellation signature}
  {b : Nat}

theorem dropStar_disjointUnion (G T : RawConstellation signature) (b : Nat) :
    (dropStar G b).disjointUnion T = dropStar (G.disjointUnion T) (2 * b) := by
  funext n
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [show n = 2 * (n / 2) by omega]
    by_cases h : n / 2 = b
    · rw [RawConstellation.disjointUnion_even, dropStar, dropStar, part_of_not (by simpa using h),
        part_of_not (by simp [h])]
    · rw [RawConstellation.disjointUnion_even, dropStar, dropStar, part_of (by simpa using h),
        part_of (by omega), RawConstellation.disjointUnion_even]
  · rw [show n = 2 * (n / 2) + 1 by omega, RawConstellation.disjointUnion_odd, dropStar,
      part_of (by omega), RawConstellation.disjointUnion_odd]

theorem dropStar_vehicleSide (hG : VehicleSide G L s) : VehicleSide (dropStar G b) L s where
  isSiteRay := fun hx => hG.isSiteRay (rayRef_dropStar.mp hx).2
  uniq := fun hx hx' => hG.uniq (rayRef_dropStar.mp hx).2 (rayRef_dropStar.mp hx').2

/-- **No test sees that a star with one ray is missing from a generic side**: a constellation
orthogonal to a generic side is orthogonal to it without the star, if another star is left. -/
theorem orthogonal_dropStar (hG : GenericSide G L s)
    (hb : ∀ p x, G.rayRef b p = some x → p = 0) (hne : ∃ k, k ≠ b ∧ (G k).isSome)
    (hO : Orthogonal L T G) : Orthogonal L T (dropStar G b) := by
  have hO' : Orthogonal L G T := hO.symm
  have hl : Located L T := fun k p x hx => hO'.1.2 (2 * k + 1) p x (rayRef_odd hx)
  have hT : TestSide T L s := testSide_of_atMostOnePartner hG.vehicleSide
    (fun ℓ hℓ => by
      obtain ⟨k, p, v, h⟩ := hG.cover ℓ hℓ
      exact ⟨k, p, _, h, unifiable_var v⟩) hl hO'.1.1.2.1
  obtain ⟨κ, hκ⟩ := hG.jointlySolvable hT
  obtain ⟨N, hN⟩ := hO'.1.1.1
  have hb' : ∀ p x, (G.disjointUnion T).rayRef (2 * b) p = some x → p = 0 := fun p x hx => by
    rw [RawConstellation.rayRef_disjointUnion] at hx
    simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * b / 2 = b by omega] at hx
    exact hb p x hx
  obtain ⟨k, hk, hk'⟩ := hne
  obtain ⟨hone, hs⟩ := singleClass_dropStar hN hO'.1.1.2.1
    (frame_linksSolvedBySubstitutions hG.vehicleSide hT κ (JointlySolvable.solves hκ)) hO'.2 hb'
    ⟨2 * k, by omega, by rw [RawConstellation.disjointUnion_even]; exact hk'⟩
  refine Orthogonal.symm ?_
  unfold Orthogonal
  rw [dropStar_disjointUnion]
  exact ⟨⟨⟨⟨N, fun n hn => hN n (dropStar_isSome.mp hn).2⟩, hone, hs.finiteClasses⟩,
    fun k p x hx => hO'.1.2 k p x (rayRef_dropStar.mp hx).2⟩, hs⟩

end Generic

/-! ## Admissible arrows are not the orthogonal of tests they all pass -/

section Untestable

variable {Θ : Placement} {G : RawConstellation signature} {b : Nat}

/-- **A generic member without a star with one ray is a member**, if another star is left. -/
theorem placed_dropStar (hm : placed Θ G) (hG : GenericSide G (placedSites Θ) (placedSign Θ))
    (hb : ∀ p x, G.rayRef b p = some x → p = 0) (hne : ∃ k, k ≠ b ∧ (G k).isSome) :
    placed Θ (dropStar G b) := by
  obtain ⟨N, hN⟩ := hm.1.1.1
  exact ⟨(dropStar_vehicleSide hG.vehicleSide).universe (N := N)
    fun n hn => hN n (dropStar_isSome.mp hn).2,
    fun T hT => orthogonal_dropStar hG hb hne (hm.2 T hT)⟩

/-- **It is not an admissible arrow**: the leaf of the star is not covered. -/
theorem not_isAdmissibleArrow_dropStar (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (hm : placed Θ G)
    (hG : GenericSide G (placedSites Θ) (placedSign Θ)) (hb : (G b).isSome) :
    ¬ IsAdmissibleArrow Θ (dropStar G b) := by
  intro h
  obtain ⟨ℓ, q, t, hq⟩ := placed_holdsSite hΘ hne hm hb
  obtain ⟨C, hC, hℓ⟩ := (hm.1.2.rayRef_siteRay hq).2
  obtain ⟨k, p, t', hr⟩ := ((ProbeFrozenCut.admissibleAt_iff_leafSign.mp (h.admissible C hC))
    ℓ hℓ (leafSign C.1 C.2 ℓ)).mpr rfl
  rw [← placedSign_eq_leafSign hΘ hC hℓ] at hr
  obtain ⟨hk, hr'⟩ := rayRef_dropStar.mp hr
  exact hk (congrArg Prod.fst (hG.vehicleSide.uniq hr' hq))

/-- **The admissible arrows are not the orthogonal of tests that they all pass**, over a placement
with a generic member that has a star with one ray and another star. -/
theorem not_exists_tests_of_oneRay (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (hm : placed Θ G)
    (hG : GenericSide G (placedSites Θ) (placedSign Θ)) (hb : (G b).isSome)
    (hb₁ : ∀ p x, G.rayRef b p = some x → p = 0) (hb₂ : ∃ k, k ≠ b ∧ (G k).isSome) :
    ¬ ∃ F : PreBehaviour signature,
      (∀ Φ, IsAdmissibleArrow Θ Φ → ∀ T, F T → Orthogonal (placedSites Θ) T Φ) ∧
        ∀ Φ, placed Θ Φ → (∀ T, F T → Orthogonal (placedSites Θ) T Φ) → IsAdmissibleArrow Θ Φ := by
  rintro ⟨F, hF, hF'⟩
  have hadm : IsAdmissibleArrow Θ G := ⟨⟨hΘ, hm⟩, fun C hC => admissibleAt_of_generic hΘ hG hC⟩
  exact not_isAdmissibleArrow_dropStar hΘ hne hm hG hb (hF' _ (placed_dropStar hm hG hb₁ hb₂)
    fun T hT => orthogonal_dropStar hG hb₁ hb₂ (hF G hadm T hT))

end Untestable

/-! ## The tensor sequent -/

section Tensor

variable {i j : Nat} {T : RawConstellation signature}

/-- The star `[+0l(x), −1(y), −2(z)]`, with distinct variables. -/
def threeStar : RawStar signature := ⟨3, fun q => match q with
  | ⟨0, _⟩ => siteRay true (.address u₀) (.var 0)
  | ⟨1, _⟩ => siteRay false (.address v₁) (.var 1)
  | ⟨_ + 2, _⟩ => siteRay false (.address v₂) (.var 3)⟩

/-- **The covering arrow** `Φ_b = [+0l(x), −1(y), −2(z)] ⊎ [+0r(w)]`, with distinct variables in
each star. -/
def coverB : RawConstellation signature :=
  RawConstellation.ofList [threeStar, unaryStar (siteRay true (.address u₁) X)]

/-- **The member that misses a leaf**, `Φ_miss = [+0l(x), −1(y), −2(z)]`. -/
def coverMiss : RawConstellation signature := RawConstellation.ofList [threeStar]

/-- The generic member of which `Φ_b` is a presentation: the join of the three formulas' generic
members at the stars of `0l`, `1` and `2`. -/
def coverG : RawConstellation signature :=
  joinedUnion ((oneRay true (.address u₀) X).disjointUnion (oneRay true (.address u₁) X)) 0
    (joinedUnion (oneRay false (.address v₁) X) 0 (oneRay false (.address v₂) X) 0) 0

theorem coverG_zero : coverG 0 = some threeStar := by
  show some (_ : RawStar signature) = some _
  congr 1
  unfold joinStars threeStar
  congr 1
  funext q
  match q with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

theorem coverG_two : coverG 2 = some (unaryStar (siteRay true (.address u₁) X)) := rfl

theorem coverG_isSome {k : Nat} : (coverG k).isSome ↔ k ∈ [0, 2] := by
  constructor
  · intro h
    have one : ∀ {b : Bool} {u : SequentVertex} {n : Nat},
        ((oneRay b (.address u) X) n).isSome → n = 0 := fun h => by
      have := RawConstellation.ofList_isSome_iff.mp h
      simp at this
      exact this
    rcases isSome_joinedUnion h with ⟨rfl, -⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · simp
    · rcases Nat.mod_two_eq_zero_or_one (k / 2) with e | e
      · rw [show k / 2 = 2 * (k / 2 / 2) by omega, RawConstellation.disjointUnion_even] at h₃
        have := one h₃
        omega
      · rw [show k / 2 = 2 * (k / 2 / 2) + 1 by omega, RawConstellation.disjointUnion_odd] at h₃
        have := one h₃
        have : k = 2 := by omega
        simp [this]
    · rcases isSome_joinedUnion h₃ with ⟨e, -⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩
      · omega
      · have := one e₃
        omega
      · have := one e₃
        omega
  · intro h
    rcases List.mem_cons.mp h with rfl | h
    · rw [coverG_zero]; rfl
    · rw [List.mem_singleton.mp h]; rfl

/-- `Φ_b` is presented by the generic member. -/
theorem coverG_equivalent : coverG.PresentationEquivalent coverB := by
  refine presents_ofList [(0, threeStar), (2, unaryStar (siteRay true (.address u₁) X))]
    (by decide) (fun k => coverG_isSome) (fun e he => ?_)
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨_, coverG_zero, ⟨RawStar.VariantMap.ofEq rfl⟩⟩
  · rw [List.mem_singleton.mp he]
    exact ⟨_, coverG_two, ⟨RawStar.VariantMap.ofEq rfl⟩⟩

/-- `Φ_miss` is presented by the generic member without its star at `0r`. -/
theorem dropStar_equivalent : (dropStar coverG 2).PresentationEquivalent coverMiss := by
  refine presents_ofList [(0, threeStar)] (by decide) (fun k => ?_) (fun e he => ?_)
  · rw [dropStar_isSome, coverG_isSome]
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rw [List.mem_singleton.mp he]
    refine ⟨_, ?_, ⟨RawStar.VariantMap.ofEq rfl⟩⟩
    rw [dropStar, part_of (by decide)]
    exact coverG_zero

/-- **The generic member is one.** -/
theorem coverG_generic (i j : Nat) : placed (Θt i j) coverG ∧
    GenericSide coverG (placedSites (Θt i j)) (placedSign (Θt i j)) := by
  let b : Bracketing := .node (.leaf (.tensor (.atom i) (.atom j)) (0, []))
    (.node (.leaf (.negAtom i) (1, [])) (.leaf (.negAtom j) (2, [])))
  have hap : PlacedApart b.placement :=
    rootPlacement_apart [.tensor (.atom i) (.atom j), .negAtom i, .negAtom j] 0
  have I := b.interface hap (b.leafSigns_placedSign hap)
  have atom : ∀ (n : Nat) (w : SequentVertex), FormulaWitness (.atom n) w
      (oneRay true (.address w) X) (oneRay true (.address w) X) := fun n w =>
    ⟨rfl, X, plainTerm_X, generators_mem _ (.inl rfl), rfl⟩
  have neg_ : ∀ (n : Nat) (w : SequentVertex), FormulaWitness (.negAtom n) w
      (oneRay false (.address w) X) (oneRay false (.address w) X) := fun n w =>
    ⟨rfl, X, plainTerm_X, oneRay_test plainTerm_X (unifiable_var _ _), rfl⟩
  have hw : b.witness coverG coverG :=
    ⟨_, _, _, _, 0, 0, ⟨_, _, _, _, atom i _, atom j _, rfl, rfl⟩,
      ⟨_, _, _, _, 0, 0, neg_ i _, neg_ j _, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨hm, hg⟩ := I.generic hw
  rw [b.sites_eq_placedSites] at hg
  exact ⟨iterPar_subset_placed b hap hm, hg⟩

theorem coverG_oneRay : ∀ p x, coverG.rayRef 2 p = some x → p = 0 := fun p x hx => by
  unfold RawConstellation.rayRef at hx
  rw [coverG_two] at hx
  by_cases h : p < 1
  · omega
  · simp [unaryStar, h] at hx

theorem coverG_other : ∃ k, k ≠ 2 ∧ (coverG k).isSome :=
  ⟨0, by decide, by rw [coverG_zero]; rfl⟩

theorem coverG_isAdmissibleArrow (i j : Nat) : IsAdmissibleArrow (Θt i j) coverG :=
  have hap := rootPlacement_apart [.tensor (.atom i) (.atom j), .negAtom i, .negAtom j] 0
  ⟨⟨hap, (coverG_generic i j).1⟩, fun _ hC => admissibleAt_of_generic hap (coverG_generic i j).2 hC⟩

/-- **`Φ_b` is an admissible arrow** of `⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥`. -/
theorem coverB_isAdmissibleArrow (i j : Nat) : IsAdmissibleArrow (Θt i j) coverB :=
  (isAdmissibleArrow_sameErased (SameErased.of_equivalent coverG_equivalent)).mp
    (coverG_isAdmissibleArrow i j)

/-- **`Φ_miss` is a member** there. -/
theorem coverMiss_mem (i j : Nat) : placed (Θt i j) coverMiss :=
  (placed_sameErased_iff (SameErased.of_equivalent dropStar_equivalent) _).mp
    (placed_dropStar (coverG_generic i j).1 (coverG_generic i j).2 coverG_oneRay coverG_other)

/-- **`Φ_miss` is not an admissible arrow**: it has no ray at `0r`. -/
theorem coverMiss_not_isAdmissibleArrow (i j : Nat) : ¬ IsAdmissibleArrow (Θt i j) coverMiss := by
  intro h
  refine not_isAdmissibleArrow_dropStar (coverG_isAdmissibleArrow i j).arrow.apart
    (List.cons_ne_nil _ _) (coverG_generic i j).1 (coverG_generic i j).2 (b := 2) rfl ?_
  exact (isAdmissibleArrow_sameErased (SameErased.of_equivalent dropStar_equivalent)).mpr h

/-- **Every constellation orthogonal to `Φ_b` is orthogonal to `Φ_miss`**: no test sees that the
leaf `0r` is not covered. -/
theorem orthogonal_coverMiss (i j : Nat) (h : Orthogonal (placedSites (Θt i j)) T coverB) :
    Orthogonal (placedSites (Θt i j)) T coverMiss := by
  rw [← orthogonal_sameErased_iff (SameErased.of_equivalent coverG_equivalent)] at h
  rw [← orthogonal_sameErased_iff (SameErased.of_equivalent dropStar_equivalent)]
  exact orthogonal_dropStar (coverG_generic i j).2 coverG_oneRay coverG_other h

/-- **No family of tests that all the admissible arrows pass has them as its members**: at
`⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥` there is no family `F` such that every admissible arrow is orthogonal to
every test of `F`, and every member orthogonal to every test of `F` is an admissible arrow. -/
theorem not_exists_tests (i j : Nat) : ¬ ∃ F : PreBehaviour signature,
    (∀ Φ, IsAdmissibleArrow (Θt i j) Φ → ∀ T, F T → Orthogonal (placedSites (Θt i j)) T Φ) ∧
      ∀ Φ, placed (Θt i j) Φ → (∀ T, F T → Orthogonal (placedSites (Θt i j)) T Φ) →
        IsAdmissibleArrow (Θt i j) Φ :=
  not_exists_tests_of_oneRay (coverG_isAdmissibleArrow i j).arrow.apart (List.cons_ne_nil _ _)
    (coverG_generic i j).1 (coverG_generic i j).2 (b := 2) rfl coverG_oneRay coverG_other

/-- **The admissible arrows are not closed under the biorthogonal they generate** in the universe of
the placement: `Φ_miss` is in it. -/
theorem admissible_biorthogonal_ne (i j : Nat) :
    neg (placedSites (Θt i j)) (neg (placedSites (Θt i j)) (IsAdmissibleArrow (Θt i j))) ≠
      IsAdmissibleArrow (Θt i j) := fun e => by
  refine coverMiss_not_isAdmissibleArrow i j (e ▸ ?_)
  exact ⟨(coverMiss_mem i j).1, fun T hT => (orthogonal_coverMiss i j
    (hT.2 _ (coverB_isAdmissibleArrow i j)).symm)⟩

end Tensor

end TranscendentalSyntax.MLL.ProbeMultiplicative
