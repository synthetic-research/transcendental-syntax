import Probe.RelocParPartitions

/-!
# Probe (L1–L3): the left side, and the sign normal forms of both bracketings

Research probe for #58 (C3), track B, follow-up tasks L1–L3. The results of
`Probe.RelocParTransfer` for `P₂₃` are restated for the left inner par
`P₁₂ = rootLeftPar C₁ C₂`, the par of `⟦C₁⟧` at `(0, [])` and `⟦C₂⟧` at `(1, [])`, by the same two
routes, now stated once in general and instantiated.

- **The interface route, for any two formulas at apart addresses** (`interface_pair`,
  `interface_pairDual`, `testSide_pair`, `tests_holdsSite_pair`, `tests_starPartition_orth_pair`,
  `member_facts_pair`): `Interface.par` and `Interface.tensor` are generic in their operands, so
  the par of `⟦C⟧_v` and `⟦C'⟧_{v'}` has the interface of the joins of their witnesses, and its
  members are the tests of the tensor of the duals.
- **The relocation route, for any relocated formula** (`member_test_tree_ofImage`,
  `signNormalForm_ofImage`, `no_wrongSign_pair_ofImage`, `unifiable_rightSign_pair_ofImage`): a
  pre-behaviour `X` that is the image of `⟦C⟧_w` under `ρ`, whose tests at `L` are the image of the
  tests of `C` at `w`, with `L` the image of `C`'s sites and a sign map `σ` with
  `σ (ρ ℓ) = leafSign C w ℓ`, inherits the tree of a member–test union, the sign normal form, the
  absence of wrong-sign pairs and the unification of right-sign pairs.

**L1** (`interface_rootLeftPar`, `testSide_rootLeftPar`, `tests_holdsSite_rootLeftPar`,
`tests_starPartition_orth_rootLeftPar`, `member_facts_rootLeftPar`, `signNormalForm_rootLeftPar`,
`no_wrongSign_pair_rootLeftPar`, `unifiable_rightSign_pair_rootLeftPar`,
`member_test_tree_rootLeftPar`), with `leftReloc` at `(3, [l])` for the relocated ones, the signs
`rootLeftParSign C₁ C₂ = placedSign (rootPlacement [C₁, C₂] 0)` (`rootLeftParSign_relocate`), and
the sequent's signs agreeing with them on `P₁₂`'s sites (`placedSign_eq_rootLeftParSign`).

**L2** (`tests_starPartition_orth_rootLeft`, `tests_starPartition_orth_rootLeft_swap`): for a test
`u` of `P₁₂` and a test `t₃` of `C₃` at `(2, [])`, the star partitions of `u ⊎ t₃` and of `t₃ ⊎ u`
are orthogonal to every witness of `(C₁ ⅋ C₂) ⅋ C₃` at the root placement.

**L3** (`signNormalForm_rootRight`, `signNormalForm_rootLeft`, with `no_wrongSign_pair_rootRight`,
`no_wrongSign_pair_rootLeft`, `unifiable_rightSign_pair_rootRight`,
`unifiable_rightSign_pair_rootLeft`): the sign normal forms of both bracketings, for the sequent's
signs `placedSign (rootPlacement [C₁, C₂, C₃] 0)`, which are the relocated leaf signs of
`C₁ ⅋ (C₂ ⅋ C₃)` and `(C₁ ⅋ C₂) ⅋ C₃` at `(3, [])` (`sequentSign_relocate_right`,
`sequentSign_relocate_left`).

`TestSide` keeps its exact strength throughout: at most one ray of the designated sign at each
site, unifying with none of the side's own opposite-sign rays there; inert wrong-sign rays are not
excluded by it.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.RelocPar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom Orth Wit)
open SitePartition.RelocPar (FuseFamily UnionFamily OnSites onSites_wit union_orth_fuseFamily
  rootSites_apart rootRightSites)

/-! ## The interface route, for two formulas at apart addresses -/

section Pair

variable {σ : StableSite → Bool} {C C' : Formula} {v v' : SequentVertex}

/-- **The interface of the par of `⟦C⟧_v` and `⟦C'⟧_{v'}`**, at apart sites, for any sign map with
the leaf signs of both (`Interface.par`). -/
theorem interface_pair (hap : Apart (formulaSites C v) (formulaSites C' v'))
    (h : HasLeafSigns σ C v) (h' : HasLeafSigns σ C' v') :
    Interface (par (formulaSites C v) (formulaSites C' v') (interp C v) (interp C' v'))
      (sitesUnion (formulaSites C v) (formulaSites C' v')) σ
      (ParWitness (FormulaWitness C v) (FormulaWitness C' v')) :=
  Interface.par (interface_interp_of_hasLeafSigns C v h) (interface_interp_of_hasLeafSigns C' v' h')
    hap (SitePartition.formulaSites_nonempty C v) (SitePartition.formulaSites_nonempty C' v')

/-- **Its members are the tests of the tensor of the tests of `C` and `C'`**, which has the
interface of the unions of the duals' witnesses, for the negated signs (`Interface.tensor`). -/
theorem interface_pairDual (hap : Apart (formulaSites C v) (formulaSites C' v'))
    (h : HasLeafSigns σ C v) (h' : HasLeafSigns σ C' v') :
    Interface (tensor (formulaSites C v) (formulaSites C' v') (tests C v) (tests C' v'))
      (sitesUnion (formulaSites C v) (formulaSites C' v')) (fun ℓ => !σ ℓ)
      (TensorWitness (FormulaWitness C.dual v) (FormulaWitness C'.dual v')) := by
  have I := Interface.tensor
    (interface_interp_of_hasLeafSigns C.dual v (hasLeafSigns_dual_not C v h))
    (interface_interp_of_hasLeafSigns C'.dual v' (hasLeafSigns_dual_not C' v' h'))
    (by rw [formulaSites_dual, formulaSites_dual]; exact hap)
  rw [formulaSites_dual, formulaSites_dual, interp_dual, interp_dual] at I
  exact I

theorem pairSites_nonempty (C C' : Formula) (v v' : SequentVertex) :
    ∃ ℓ, sitesUnion (formulaSites C v) (formulaSites C' v') ℓ :=
  let ⟨ℓ, h⟩ := SitePartition.formulaSites_nonempty C v
  ⟨ℓ, .inl h⟩

/-- **A fusion of `W(C)` at `v` and `W(C')` at `v'` is the star partition of a generic witness of
the par**: the join of generic twins realising the two witness partitions. -/
theorem exists_parWitness_starPartition_pair (h : HasLeafSigns σ C v) (h' : HasLeafSigns σ C' v')
    {W : Part} (hW : FuseFamily (Wit C v) (Wit C' v') W) :
    ∃ G, ParWitness (FormulaWitness C v) (FormulaWitness C' v') G G ∧ starPartition G σ = W := by
  obtain ⟨W₁, W₂, x, y, w₁, w₂, hx, hy, rfl⟩ := hW
  obtain ⟨G₁, g₁, e₁⟩ := exists_formulaWitness_starPartition C _ h w₁
  obtain ⟨G₂, g₂, e₂⟩ := exists_formulaWitness_starPartition C' _ h' w₂
  have hx' : starPartition G₁ σ x x := by rw [e₁]; exact hx
  have hy' : starPartition G₂ σ y y := by rw [e₂]; exact hy
  obtain ⟨k₁, hk₁, -⟩ := hx'
  obtain ⟨k₂, hk₂, -⟩ := hy'
  have v₁ := ((interface_interp_of_hasLeafSigns C _ h).generic g₁).2.vehicleSide
  have v₂ := ((interface_interp_of_hasLeafSigns C' _ h').generic g₂).2.vehicleSide
  have o₁ : (G₁ k₁).isSome := by
    obtain ⟨p, t, h⟩ := hk₁; exact RawConstellation.isSome_of_rayRef h
  have o₂ : (G₂ k₂).isSome := by
    obtain ⟨p, t, h⟩ := hk₂; exact RawConstellation.isSome_of_rayRef h
  refine ⟨joinedUnion G₁ k₁ G₂ k₂, ⟨G₁, G₁, G₂, G₂, k₁, k₂, g₁, g₂, o₁, o₂, rfl, rfl⟩, ?_⟩
  rw [starPartition_joinedUnion v₁ v₂ hk₁ hk₂, e₁, e₂]

/-- **A union of `W(C^⊥)` at `v` and `W(C'^⊥)` at `v'` is the star partition of a generic witness
of the tensor of the duals.** -/
theorem exists_tensorWitness_starPartition_pair (h : HasLeafSigns σ C.dual v)
    (h' : HasLeafSigns σ C'.dual v') {W : Part}
    (hW : UnionFamily (Wit C.dual v) (Wit C'.dual v') W) :
    ∃ G, TensorWitness (FormulaWitness C.dual v) (FormulaWitness C'.dual v') G G ∧
      starPartition G σ = W := by
  obtain ⟨W₁, W₂, w₁, w₂, rfl⟩ := hW
  obtain ⟨G₁, g₁, e₁⟩ := exists_formulaWitness_starPartition C.dual _ h w₁
  obtain ⟨G₂, g₂, e₂⟩ := exists_formulaWitness_starPartition C'.dual _ h' w₂
  exact ⟨G₁.disjointUnion G₂, ⟨G₁, G₁, G₂, G₂, g₁, g₂, rfl, rfl⟩, by
    rw [starPartition_disjointUnion, e₁, e₂]⟩

/-- **The tests of the par are test sides**, at `TestSide`'s exact strength. -/
theorem testSide_pair (hap : Apart (formulaSites C v) (formulaSites C' v'))
    (h : HasLeafSigns σ C v) (h' : HasLeafSigns σ C' v') {T : RawConstellation signature}
    (hT : neg (sitesUnion (formulaSites C v) (formulaSites C' v'))
      (par (formulaSites C v) (formulaSites C' v') (interp C v) (interp C' v')) T) :
    TestSide T (sitesUnion (formulaSites C v) (formulaSites C' v')) σ :=
  ((interface_pair hap h h').test_facts hT).1

/-- **Every star of a test of the par holds a ray of the test sign.** -/
theorem tests_holdsSite_pair (hap : Apart (formulaSites C v) (formulaSites C' v'))
    (h : HasLeafSigns σ C v) (h' : HasLeafSigns σ C' v') {T : RawConstellation signature}
    (hT : neg (sitesUnion (formulaSites C v) (formulaSites C' v'))
      (par (formulaSites C v) (formulaSites C' v') (interp C v) (interp C' v')) T) {k : Nat}
    (hk : (T k).isSome) : ∃ ℓ, HoldsSite T (fun ℓ => !σ ℓ) k ℓ :=
  interface_tests_holdsSite (interface_pair hap h h') (pairSites_nonempty C C' v v') hT hk

/-- **The star partitions of the tests of the par are orthogonal to the fusions of the witness
partitions of `C` at `v` and `C'` at `v'`**, for `N` bounding the keys of the sites. -/
theorem tests_starPartition_orth_pair (hap : Apart (formulaSites C v) (formulaSites C' v'))
    (h : HasLeafSigns σ C v) (h' : HasLeafSigns σ C' v') {N : Nat}
    (hN : ∀ ℓ, sitesUnion (formulaSites C v) (formulaSites C' v') ℓ → ℓ.key < N)
    {T : RawConstellation signature}
    (hT : neg (sitesUnion (formulaSites C v) (formulaSites C' v'))
      (par (formulaSites C v) (formulaSites C' v') (interp C v) (interp C' v')) T) :
    Orth N (FuseFamily (Wit C v) (Wit C' v')) (starPartition T (fun ℓ => !σ ℓ)) :=
  interface_tests_starPartition_orth (interface_pair hap h h') (pairSites_nonempty C C' v v')
    (exists_parWitness_starPartition_pair h h') hN hT

/-- **The members of the par, as tests of the dual**: test sides for the negated signs, with their
star partitions for the member signs orthogonal to the unions of the duals' witness partitions,
and every star holding a member-sign ray. -/
theorem member_facts_pair (hap : Apart (formulaSites C v) (formulaSites C' v'))
    (h : HasLeafSigns σ C v) (h' : HasLeafSigns σ C' v') {N : Nat}
    (hN : ∀ ℓ, sitesUnion (formulaSites C v) (formulaSites C' v') ℓ → ℓ.key < N)
    {M : RawConstellation signature}
    (hM : par (formulaSites C v) (formulaSites C' v') (interp C v) (interp C' v') M) :
    TestSide M (sitesUnion (formulaSites C v) (formulaSites C' v')) (fun ℓ => !σ ℓ) ∧
      Orth N (UnionFamily (Wit C.dual v) (Wit C'.dual v')) (starPartition M σ) ∧
        ∀ k, (M k).isSome → ∃ ℓ, HoldsSite M σ k ℓ := by
  have I := interface_pairDual hap h h'
  have nn : (fun ℓ => !(fun ℓ => !σ ℓ) ℓ) = σ := funext fun ℓ => Bool.not_not (σ ℓ)
  have ho := interface_tests_starPartition_orth I (pairSites_nonempty C C' v v')
    (exists_tensorWitness_starPartition_pair (hasLeafSigns_dual_not C _ h)
      (hasLeafSigns_dual_not C' _ h')) hN hM
  rw [nn] at ho
  refine ⟨(I.test_facts hM).1, ho, fun k hk => ?_⟩
  have := interface_tests_holdsSite I (pairSites_nonempty C C' v v') hM hk
  rwa [nn] at this

end Pair

/-! ## The relocation route, for a relocated formula -/

section OfImage

variable {ρ : SiteRelocation} {C : Formula} {w : SequentVertex} {L : StableSite → Prop}
  {X : PreBehaviour signature} {σ : StableSite → Bool}

/-- **`member_test_tree` for a relocated formula**: a member and a test of `X`, the image of
`⟦C⟧_w`, make an acyclic union in which every star reaches every star. -/
theorem member_test_tree_ofImage (hX : X = PreBehaviour.image ρ.relocate (interp C w))
    (hT : neg L X = PreBehaviour.image ρ.relocate (tests C w)) {M T : RawConstellation signature}
    (hM : X M) (hT' : neg L X T) :
    DependencyAcyclic (M.disjointUnion T) selectStable ∧
      ∀ o o' : (M.disjointUnion T).Occurrence,
        (M.disjointUnion T).LinkReach selectStable o.val o'.val := by
  rw [hX] at hM
  rw [hT] at hT'
  exact member_test_tree_image C w hM hT'

/-- **The sign normal form for a relocated formula**: where `σ` is positive, the members of `X`
carry no negative ray; where it is negative, its tests carry none. -/
theorem signNormalForm_ofImage (hX : X = PreBehaviour.image ρ.relocate (interp C w))
    (hT : neg L X = PreBehaviour.image ρ.relocate (tests C w))
    (himg : ρ.imageSites (formulaSites C w) = L) (hσ : ∀ ℓ, σ (ρ.map ℓ) = leafSign C w ℓ) :
    (∀ ℓ, L ℓ → σ ℓ = true → NoNegativeRayAt X ℓ) ∧
      (∀ ℓ, L ℓ → σ ℓ = false → NoNegativeRayAt (neg L X) ℓ) := by
  subst himg
  refine ⟨fun ℓ hℓ hs => ?_, fun ℓ hℓ hs => ?_⟩
  · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := hℓ
    rw [hσ] at hs
    have hneg : isNegativeLeaf C w ℓ₀ = false := by
      simpa only [leafSign, Bool.not_eq_eq_eq_not, Bool.not_true] using hs
    rw [hX]
    exact (signNormalForm_image C w hℓ₀).1 hneg
  · obtain ⟨ℓ₀, hℓ₀, rfl⟩ := hℓ
    rw [hσ] at hs
    have hneg : isNegativeLeaf C w ℓ₀ = true := by
      simpa only [leafSign, Bool.not_eq_eq_eq_not, Bool.not_false] using hs
    rw [hT]
    exact (signNormalForm_image C w hℓ₀).2 hneg

/-- **No wrong-sign pair for a relocated formula**: a test's ray of the member sign and a
member's ray of the test sign never meet at one site. -/
theorem no_wrongSign_pair_ofImage (hX : X = PreBehaviour.image ρ.relocate (interp C w))
    (hT : neg L X = PreBehaviour.image ρ.relocate (tests C w))
    (himg : ρ.imageSites (formulaSites C w) = L) (hσ : ∀ ℓ, σ (ρ.map ℓ) = leafSign C w ℓ)
    {T M : RawConstellation signature} (hT' : neg L X T) (hM : X M) {ℓ : StableSite}
    (hℓ : L ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (σ ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (!σ ℓ) ℓ s)) : False := by
  obtain ⟨h₁, h₂⟩ := signNormalForm_ofImage hX hT himg hσ
  cases e : σ ℓ
  · rw [e] at ht
    exact h₂ ℓ hℓ e T hT' k p t ht
  · rw [e] at hs
    exact h₁ ℓ hℓ e M hM k' p' s hs

/-- **Right-sign pairs unify for a relocated formula**: a test's ray of the test sign and a
member's ray of the member sign at one site unify (`unifiable_rightSign_pair`, relocated). -/
theorem unifiable_rightSign_pair_ofImage (hX : X = PreBehaviour.image ρ.relocate (interp C w))
    (hT : neg L X = PreBehaviour.image ρ.relocate (tests C w))
    (himg : ρ.imageSites (formulaSites C w) = L) (hσ : ∀ ℓ, σ (ρ.map ℓ) = leafSign C w ℓ)
    {T M : RawConstellation signature} (hT' : neg L X T) (hM : X M) {ℓ : StableSite}
    (hℓ : L ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!σ ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (σ ℓ) ℓ s)) : Unifiable t s := by
  subst himg
  rw [hT] at hT'
  rw [hX] at hM
  obtain ⟨T₀, hT₀, rfl⟩ := hT'
  obtain ⟨M₀, hM₀, rfl⟩ := hM
  obtain ⟨ℓ₀, hℓ₀, rfl⟩ := hℓ
  rw [hσ] at ht hs
  exact unifiable_rightSign_pair C w hT₀ hM₀ hℓ₀ ((rayRef_relocate_iff hT₀.1.2).mp ht)
    ((rayRef_relocate_iff (interp_sub _ _ _ hM₀).2).mp hs)

end OfImage

/-! ## L1: the left inner par `P₁₂` -/

section LeftPar

variable {σ : StableSite → Bool} {C₁ C₂ : Formula}

/-- **The sites of `P₁₂`**: those of `C₁` at `(0, [])` and `C₂` at `(1, [])`. -/
abbrev rootLeftParSites (C₁ C₂ : Formula) : StableSite → Prop :=
  sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))

/-- **The witness partitions of `P₁₂`**: the fusions of `W(C₁)` and `W(C₂)` at their roots. -/
abbrev rootLeftParWit (C₁ C₂ : Formula) : Part → Prop :=
  FuseFamily (Wit C₁ (0, [])) (Wit C₂ (1, []))

/-- **Its dual witness partitions**: the unions of `W(C₁^⊥)` and `W(C₂^⊥)` at the roots. -/
abbrev rootLeftParWitDual (C₁ C₂ : Formula) : Part → Prop :=
  UnionFamily (Wit C₁.dual (0, [])) (Wit C₂.dual (1, []))

/-- **The member signs of `P₁₂`**: the placement's signs (`placedSign`). -/
abbrev rootLeftParSign (C₁ C₂ : Formula) : StableSite → Bool :=
  placedSign (rootPlacement [C₁, C₂] 0)

theorem rootLeftPar_apart (C₁ C₂ : Formula) :
    Apart (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) :=
  roots_apart C₁ C₂ (by decide)

theorem hasLeafSigns_rootLeftParSign_left (C₁ C₂ : Formula) :
    HasLeafSigns (rootLeftParSign C₁ C₂) C₁ (0, []) :=
  hasLeafSigns_placedSign (Γ := [C₁, C₂]) (k := 0) (c := (C₁, (0, []))) (by simp [rootPlacement])

theorem hasLeafSigns_rootLeftParSign_right (C₁ C₂ : Formula) :
    HasLeafSigns (rootLeftParSign C₁ C₂) C₂ (1, []) :=
  hasLeafSigns_placedSign (Γ := [C₁, C₂]) (k := 0) (c := (C₂, (1, []))) (by simp [rootPlacement])

/-- **The sequent's signs at the sites of `P₁₂` are `P₁₂`'s.** -/
theorem placedSign_eq_rootLeftParSign (C₁ C₂ C₃ : Formula) {ℓ : StableSite}
    (hℓ : rootLeftParSites C₁ C₂ ℓ) :
    placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = rootLeftParSign C₁ C₂ ℓ := by
  rcases hℓ with h | h
  · rw [placedSign_eq_leafSign (rootPlacement_apart [C₁, C₂, C₃] 0) (c := (C₁, (0, [])))
      (by simp [rootPlacement]) h]
    exact (placedSign_eq_leafSign (rootPlacement_apart [C₁, C₂] 0) (c := (C₁, (0, [])))
      (by simp [rootPlacement]) h).symm
  · rw [placedSign_eq_leafSign (rootPlacement_apart [C₁, C₂, C₃] 0) (c := (C₂, (1, [])))
      (by simp [rootPlacement]) h]
    exact (placedSign_eq_leafSign (rootPlacement_apart [C₁, C₂] 0) (c := (C₂, (1, [])))
      (by simp [rootPlacement]) h).symm

/-- **The signs of `P₁₂` are the relocated leaf signs of `C₁ ⅋ C₂` at `(3, [l])`**, at every
site. -/
theorem rootLeftParSign_relocate (C₁ C₂ : Formula) (ℓ : StableSite) :
    rootLeftParSign C₁ C₂ (leftReloc.map ℓ) = leafSign (.par C₁ C₂) (3, [.left]) ℓ := by
  show (leafSign C₁ (0, []) _ && (leafSign C₂ (1, []) _ && true)) = _
  simp only [leafSign, isNegativeLeaf, Bool.and_true, Bool.not_or]
  rw [isNegativeLeaf_relocate C₁ leftReloc_first, isNegativeLeaf_relocate C₂ leftReloc_second]
  rfl

/-- **The sites of `C₁ ⅋ C₂` at `(3, [l])`, relocated, are those of `P₁₂`.** -/
theorem imageSites_rootLeftPar (C₁ C₂ : Formula) :
    leftReloc.imageSites (formulaSites (.par C₁ C₂) (3, [.left])) = rootLeftParSites C₁ C₂ :=
  imageSites_formulaSites_par C₁ C₂ leftReloc_first leftReloc_second

theorem keys_bounded_rootLeftPar (C₁ C₂ : Formula) :
    ∃ N, ∀ ℓ, rootLeftParSites C₁ C₂ ℓ → ℓ.key < N := by
  obtain ⟨N₁, h₁⟩ := SitePartition.keys_bounded C₁ (0, [])
  obtain ⟨N₂, h₂⟩ := SitePartition.keys_bounded C₂ (1, [])
  exact ⟨N₁ + N₂, fun ℓ h => h.elim (fun h => by have := h₁ ℓ h; omega)
    (fun h => by have := h₂ ℓ h; omega)⟩

/-- **L1, the interface of `P₁₂`**, for any sign map with the leaf signs at both roots. -/
theorem interface_rootLeftPar (h₁ : HasLeafSigns σ C₁ (0, [])) (h₂ : HasLeafSigns σ C₂ (1, [])) :
    Interface (rootLeftPar C₁ C₂) (rootLeftParSites C₁ C₂) σ
      (ParWitness (FormulaWitness C₁ (0, [])) (FormulaWitness C₂ (1, []))) :=
  interface_pair (rootLeftPar_apart C₁ C₂) h₁ h₂

/-- **L1, the members of `P₁₂` are the tests of a tensor with an interface.** -/
theorem interface_rootLeftParDual (h₁ : HasLeafSigns σ C₁ (0, []))
    (h₂ : HasLeafSigns σ C₂ (1, [])) :
    Interface (tensor (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (tests C₁ (0, []))
        (tests C₂ (1, []))) (rootLeftParSites C₁ C₂) (fun ℓ => !σ ℓ)
      (TensorWitness (FormulaWitness C₁.dual (0, [])) (FormulaWitness C₂.dual (1, []))) :=
  interface_pairDual (rootLeftPar_apart C₁ C₂) h₁ h₂

/-- **L1, the tests of `P₁₂` are test sides.** -/
theorem testSide_rootLeftPar (h₁ : HasLeafSigns σ C₁ (0, [])) (h₂ : HasLeafSigns σ C₂ (1, []))
    {T : RawConstellation signature} (hT : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) T) :
    TestSide T (rootLeftParSites C₁ C₂) σ :=
  testSide_pair (rootLeftPar_apart C₁ C₂) h₁ h₂ hT

/-- **L1, every star of a test of `P₁₂` holds a ray of the test sign.** -/
theorem tests_holdsSite_rootLeftPar (h₁ : HasLeafSigns σ C₁ (0, []))
    (h₂ : HasLeafSigns σ C₂ (1, [])) {T : RawConstellation signature}
    (hT : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) T) {k : Nat} (hk : (T k).isSome) :
    ∃ ℓ, HoldsSite T (fun ℓ => !σ ℓ) k ℓ :=
  tests_holdsSite_pair (rootLeftPar_apart C₁ C₂) h₁ h₂ hT hk

/-- **L1, `tests_starPartition_orth` for `P₁₂`**: the star partition of every test of `P₁₂` is
orthogonal to every fusion of a witness of `C₁` at `(0, [])` with one of `C₂` at `(1, [])`. -/
theorem tests_starPartition_orth_rootLeftPar (h₁ : HasLeafSigns σ C₁ (0, []))
    (h₂ : HasLeafSigns σ C₂ (1, [])) {N : Nat} (hN : ∀ ℓ, rootLeftParSites C₁ C₂ ℓ → ℓ.key < N)
    {T : RawConstellation signature} (hT : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) T) :
    Orth N (rootLeftParWit C₁ C₂) (starPartition T (fun ℓ => !σ ℓ)) :=
  tests_starPartition_orth_pair (rootLeftPar_apart C₁ C₂) h₁ h₂ hN hT

/-- **L1, the members of `P₁₂`, as tests of the dual.** -/
theorem member_facts_rootLeftPar (h₁ : HasLeafSigns σ C₁ (0, []))
    (h₂ : HasLeafSigns σ C₂ (1, [])) {N : Nat} (hN : ∀ ℓ, rootLeftParSites C₁ C₂ ℓ → ℓ.key < N)
    {M : RawConstellation signature} (hM : rootLeftPar C₁ C₂ M) :
    TestSide M (rootLeftParSites C₁ C₂) (fun ℓ => !σ ℓ) ∧
      Orth N (rootLeftParWitDual C₁ C₂) (starPartition M σ) ∧
        ∀ k, (M k).isSome → ∃ ℓ, HoldsSite M σ k ℓ :=
  member_facts_pair (rootLeftPar_apart C₁ C₂) h₁ h₂ hN hM

/-- **L1, `member_test_tree` for `P₁₂`.** -/
theorem member_test_tree_rootLeftPar (C₁ C₂ : Formula) {Ψ u : RawConstellation signature}
    (hΨ : rootLeftPar C₁ C₂ Ψ) (hu : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) u) :
    DependencyAcyclic (Ψ.disjointUnion u) selectStable ∧
      ∀ o o' : (Ψ.disjointUnion u).Occurrence,
        (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val :=
  member_test_tree_ofImage (rootLeftPar_eq_image C₁ C₂) (rootLeftParTests_eq_image C₁ C₂) hΨ hu

/-- **L1, the sign normal form of `P₁₂`**: where its sign is positive its members carry no
negative ray; where it is negative its tests carry none. -/
theorem signNormalForm_rootLeftPar (C₁ C₂ : Formula) :
    (∀ ℓ, rootLeftParSites C₁ C₂ ℓ → rootLeftParSign C₁ C₂ ℓ = true →
        NoNegativeRayAt (rootLeftPar C₁ C₂) ℓ) ∧
      (∀ ℓ, rootLeftParSites C₁ C₂ ℓ → rootLeftParSign C₁ C₂ ℓ = false →
        NoNegativeRayAt (neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂)) ℓ) :=
  signNormalForm_ofImage (rootLeftPar_eq_image C₁ C₂) (rootLeftParTests_eq_image C₁ C₂)
    (imageSites_rootLeftPar C₁ C₂) (rootLeftParSign_relocate C₁ C₂)

/-- **L1, no wrong-sign pair for `P₁₂`.** -/
theorem no_wrongSign_pair_rootLeftPar (C₁ C₂ : Formula) {T M : RawConstellation signature}
    (hT : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) T) (hM : rootLeftPar C₁ C₂ M)
    {ℓ : StableSite} (hℓ : rootLeftParSites C₁ C₂ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (rootLeftParSign C₁ C₂ ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (!rootLeftParSign C₁ C₂ ℓ) ℓ s)) : False :=
  no_wrongSign_pair_ofImage (rootLeftPar_eq_image C₁ C₂) (rootLeftParTests_eq_image C₁ C₂)
    (imageSites_rootLeftPar C₁ C₂) (rootLeftParSign_relocate C₁ C₂) hT hM hℓ ht hs

/-- **L1, right-sign pairs unify for `P₁₂`.** -/
theorem unifiable_rightSign_pair_rootLeftPar (C₁ C₂ : Formula) {T M : RawConstellation signature}
    (hT : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) T) (hM : rootLeftPar C₁ C₂ M)
    {ℓ : StableSite} (hℓ : rootLeftParSites C₁ C₂ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!rootLeftParSign C₁ C₂ ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (rootLeftParSign C₁ C₂ ℓ) ℓ s)) : Unifiable t s :=
  unifiable_rightSign_pair_ofImage (rootLeftPar_eq_image C₁ C₂) (rootLeftParTests_eq_image C₁ C₂)
    (imageSites_rootLeftPar C₁ C₂) (rootLeftParSign_relocate C₁ C₂) hT hM hℓ ht hs

end LeftPar

/-! ## L2: `u ⊎ t₃` against the witnesses of `(C₁ ⅋ C₂) ⅋ C₃` -/

section LeftIterated

variable {σ : StableSite → Bool} {C₁ C₂ C₃ : Formula}

theorem rootLeftParSites_apart (C₁ C₂ C₃ : Formula) :
    Apart (rootLeftParSites C₁ C₂) (formulaSites C₃ (2, [])) := fun ℓ h =>
  h.elim (rootSites_apart C₁ C₃ (by decide) ℓ) (rootSites_apart C₂ C₃ (by decide) ℓ)

/-- **L2**: for a test `u` of `P₁₂` and a test `t₃` of `C₃` at `(2, [])`, the star partition of
`u ⊎ t₃` is orthogonal to every witness partition of `(C₁ ⅋ C₂) ⅋ C₃` at the root placement:
`P(u)` is orthogonal to the fusions of `W(C₁)` and `W(C₂)` (`tests_starPartition_orth_rootLeftPar`),
`P(t₃) ∈ W(C₃)^⊥` (`tests_starPartition_orth`), and B1 glues them (`union_orth_fuseFamily`), `P₁₂`'s
side first. -/
theorem tests_starPartition_orth_rootLeft (h₁ : HasLeafSigns σ C₁ (0, []))
    (h₂ : HasLeafSigns σ C₂ (1, [])) (h₃ : HasLeafSigns σ C₃ (2, [])) {N : Nat}
    (hN : ∀ ℓ, rootLeftSites C₁ C₂ C₃ ℓ → ℓ.key < N) {u t₃ : RawConstellation signature}
    (hu : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) u) (ht₃ : tests C₃ (2, []) t₃) :
    Orth N (rootLeftWit C₁ C₂ C₃) (starPartition (u.disjointUnion t₃) (fun ℓ => !σ ℓ)) := by
  rw [starPartition_disjointUnion]
  have pu := testSide_rootLeftPar h₁ h₂ hu
  have p₃ := ((interface_interp_of_hasLeafSigns C₃ _ h₃).test_facts ht₃).1
  exact union_orth_fuseFamily (rootLeftParSites_apart C₁ C₂ C₃)
    ((onSites_wit C₁ _).fuseFamily (onSites_wit C₂ _) (rootLeftPar_apart C₁ C₂)) (onSites_wit C₃ _)
    hN (isPart_starPartition ⟨pu.uniq⟩) (isPart_starPartition ⟨p₃.uniq⟩)
    (fun _ h => pu.loc.mem_of_starPartition h) (fun _ h => p₃.loc.mem_of_starPartition h)
    (tests_starPartition_orth_rootLeftPar h₁ h₂ (fun ℓ h => hN ℓ (.inl h)) hu)
    (tests_starPartition_orth h₃ (fun ℓ h => hN ℓ (.inr h)) ht₃)

/-- **L2, the other order**: the same for `t₃ ⊎ u`, whose star partition is the same union. -/
theorem tests_starPartition_orth_rootLeft_swap (h₁ : HasLeafSigns σ C₁ (0, []))
    (h₂ : HasLeafSigns σ C₂ (1, [])) (h₃ : HasLeafSigns σ C₃ (2, [])) {N : Nat}
    (hN : ∀ ℓ, rootLeftSites C₁ C₂ C₃ ℓ → ℓ.key < N) {u t₃ : RawConstellation signature}
    (hu : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) u) (ht₃ : tests C₃ (2, []) t₃) :
    Orth N (rootLeftWit C₁ C₂ C₃) (starPartition (t₃.disjointUnion u) (fun ℓ => !σ ℓ)) := by
  have h := tests_starPartition_orth_rootLeft h₁ h₂ h₃ hN hu ht₃
  rw [starPartition_disjointUnion] at h ⊢
  rwa [SitePartition.union_comm]

end LeftIterated

/-! ## L3: the sign normal forms of both bracketings -/

section Bracketings

variable (C₁ C₂ C₃ : Formula)

/-- **The sequent's signs are the relocated leaf signs of `C₁ ⅋ (C₂ ⅋ C₃)` at `(3, [])`**, at
every site. -/
theorem sequentSign_relocate_right (ℓ : StableSite) :
    placedSign (rootPlacement [C₁, C₂, C₃] 0) (rightReloc.map ℓ) =
      leafSign (.par C₁ (.par C₂ C₃)) (3, []) ℓ := by
  show (leafSign C₁ (0, []) _ && (leafSign C₂ (1, []) _ && (leafSign C₃ (2, []) _ && true))) = _
  simp only [leafSign, isNegativeLeaf, Bool.and_true, Bool.not_or]
  rw [isNegativeLeaf_relocate C₁ rightReloc_first, isNegativeLeaf_relocate C₂ rightReloc_second,
    isNegativeLeaf_relocate C₃ rightReloc_third]

/-- **The sequent's signs are the relocated leaf signs of `(C₁ ⅋ C₂) ⅋ C₃` at `(3, [])`.** -/
theorem sequentSign_relocate_left (ℓ : StableSite) :
    placedSign (rootPlacement [C₁, C₂, C₃] 0) (leftReloc.map ℓ) =
      leafSign (.par (.par C₁ C₂) C₃) (3, []) ℓ := by
  show (leafSign C₁ (0, []) _ && (leafSign C₂ (1, []) _ && (leafSign C₃ (2, []) _ && true))) = _
  simp only [leafSign, isNegativeLeaf, Bool.and_true, Bool.not_or, Bool.and_assoc]
  rw [isNegativeLeaf_relocate C₁ leftReloc_first, isNegativeLeaf_relocate C₂ leftReloc_second,
    isNegativeLeaf_relocate C₃ leftReloc_third]

/-- **L3, the sign normal form of the right bracketing**, for the sequent's signs: where the sign
is positive its members carry no negative ray; where it is negative its tests carry none. -/
theorem signNormalForm_rootRight :
    (∀ ℓ, rootRightSites C₁ C₂ C₃ ℓ → placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = true →
        NoNegativeRayAt (rootRight C₁ C₂ C₃) ℓ) ∧
      (∀ ℓ, rootRightSites C₁ C₂ C₃ ℓ → placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = false →
        NoNegativeRayAt (neg (rootRightSites C₁ C₂ C₃) (rootRight C₁ C₂ C₃)) ℓ) :=
  signNormalForm_ofImage (rootRight_eq_image C₁ C₂ C₃) (rootRightTests_eq_image C₁ C₂ C₃)
    (imageSites_rootRight C₁ C₂ C₃) (sequentSign_relocate_right C₁ C₂ C₃)

/-- **L3, the sign normal form of the left bracketing**, for the sequent's signs. -/
theorem signNormalForm_rootLeft :
    (∀ ℓ, rootLeftSites C₁ C₂ C₃ ℓ → placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = true →
        NoNegativeRayAt (rootLeft C₁ C₂ C₃) ℓ) ∧
      (∀ ℓ, rootLeftSites C₁ C₂ C₃ ℓ → placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = false →
        NoNegativeRayAt (neg (rootLeftSites C₁ C₂ C₃) (rootLeft C₁ C₂ C₃)) ℓ) :=
  signNormalForm_ofImage (rootLeft_eq_image C₁ C₂ C₃) (rootLeftTests_eq_image C₁ C₂ C₃)
    (imageSites_rootLeft C₁ C₂ C₃) (sequentSign_relocate_left C₁ C₂ C₃)

/-- **No wrong-sign pair for the right bracketing.** -/
theorem no_wrongSign_pair_rootRight {T M : RawConstellation signature}
    (hT : neg (rootRightSites C₁ C₂ C₃) (rootRight C₁ C₂ C₃) T) (hM : rootRight C₁ C₂ C₃ M)
    {ℓ : StableSite} (hℓ : rootRightSites C₁ C₂ C₃ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (!placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ) ℓ s)) :
    False :=
  no_wrongSign_pair_ofImage (rootRight_eq_image C₁ C₂ C₃) (rootRightTests_eq_image C₁ C₂ C₃)
    (imageSites_rootRight C₁ C₂ C₃) (sequentSign_relocate_right C₁ C₂ C₃) hT hM hℓ ht hs

/-- **No wrong-sign pair for the left bracketing.** -/
theorem no_wrongSign_pair_rootLeft {T M : RawConstellation signature}
    (hT : neg (rootLeftSites C₁ C₂ C₃) (rootLeft C₁ C₂ C₃) T) (hM : rootLeft C₁ C₂ C₃ M)
    {ℓ : StableSite} (hℓ : rootLeftSites C₁ C₂ C₃ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (!placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ) ℓ s)) :
    False :=
  no_wrongSign_pair_ofImage (rootLeft_eq_image C₁ C₂ C₃) (rootLeftTests_eq_image C₁ C₂ C₃)
    (imageSites_rootLeft C₁ C₂ C₃) (sequentSign_relocate_left C₁ C₂ C₃) hT hM hℓ ht hs

/-- **Right-sign pairs unify for the right bracketing.** -/
theorem unifiable_rightSign_pair_rootRight {T M : RawConstellation signature}
    (hT : neg (rootRightSites C₁ C₂ C₃) (rootRight C₁ C₂ C₃) T) (hM : rootRight C₁ C₂ C₃ M)
    {ℓ : StableSite} (hℓ : rootRightSites C₁ C₂ C₃ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ) ℓ s)) :
    Unifiable t s :=
  unifiable_rightSign_pair_ofImage (rootRight_eq_image C₁ C₂ C₃)
    (rootRightTests_eq_image C₁ C₂ C₃) (imageSites_rootRight C₁ C₂ C₃)
    (sequentSign_relocate_right C₁ C₂ C₃) hT hM hℓ ht hs

/-- **Right-sign pairs unify for the left bracketing.** -/
theorem unifiable_rightSign_pair_rootLeft {T M : RawConstellation signature}
    (hT : neg (rootLeftSites C₁ C₂ C₃) (rootLeft C₁ C₂ C₃) T) (hM : rootLeft C₁ C₂ C₃ M)
    {ℓ : StableSite} (hℓ : rootLeftSites C₁ C₂ C₃ ℓ) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (siteRay (placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ) ℓ s)) :
    Unifiable t s :=
  unifiable_rightSign_pair_ofImage (rootLeft_eq_image C₁ C₂ C₃) (rootLeftTests_eq_image C₁ C₂ C₃)
    (imageSites_rootLeft C₁ C₂ C₃) (sequentSign_relocate_left C₁ C₂ C₃) hT hM hℓ ht hs

end Bracketings

end TranscendentalSyntax.MLL.LocalisedStellar.RelocPar
