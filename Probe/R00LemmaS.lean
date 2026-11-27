import Experiments.LocalisedStellar.MemberCount

/-!
# Research probe (#58, C3): Lemma S, the shape of the members between negative ⅋-products

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

**Lemma S** (agent K, final report §4.1; agent F, §1, for the general form). In R00, the localised
stellar model under H1–H4, with the members of a placement (`placed`) at apart addresses:
- *General form* (`placed_literal_star_holds_other`). In a member of `(C, w), Θ` with `C` a
  literal and `Θ` not empty, every star that holds the leaf of `C` also holds a site of `Θ`. So
  in a member of `⊢ X, A` (an arrow `X^⊥ → A`), the star of the input leaf holds a leaf of `A`.
- *Between negative ⅋-products* (`lemmaS`). Let `N` and every formula of `Θ` be `⅋`s of negative
  literals (`IsNegPar`, any bracketing), and `Φ` an admissible arrow over `(N^⊥, a), Θ`. Then
  every star of `Φ` holds exactly one leaf of `N^⊥` (`placed_negPar_input_unique`,
  `placed_input_exists`); every leaf of the placement is held by exactly one star; each leaf
  carries exactly one site ray of the members' sign and none of the other sign; and `Φ` has
  exactly as many stars as `N` has leaves.
- *Stronger than stated by hand, in one point.* That every star holds an input leaf
  (`placed_input_exists`) needs only the outputs to be negative `⅋`-products: the input formula
  may be any formula, and the arrow any member.

**The proof** (K §4.1, F §1). The star partition of a member is a tree with every member `W` of
the dual witness family (`placed_starPartition_orth`). For the placements here `W` has one block
holding the leaves of `N^⊥`, since the witness partitions of a `⅋` of literals fuse
(`wit_negPar_block`), and singleton blocks at the other leaves, since those of a `⊗` of literals
are unions (`wit_dual_negPar_eq`). No star holds two input leaves: that would be a double link,
a cycle of the incidence multigraph (`Tree.not_double`, from main's `forest_mono` and
`not_forest_of_leafless`). Every star holds an input leaf: otherwise its sites would form a set
closed under both partitions (`Connected.closed`), a component of its own. The count is main's
`admissible_starCount`; coverage and the signs are main's admissibility.

`member_count` alone does not give the first point (K §4.1): it excludes the single star
`{p₁, p₂, q}` but not the partition `{p₁, p₂}, {q}`.

**Scope.** R00 as on main c00059e (`Experiments/LocalisedStellar`): no `hMGU` is used, and the
general form and the two input statements hold for every member, admissible or not. The leaves
are `formulaSites`; "holds" is `HoldsSite` for the members' signs `placedSign`.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom Wit DualWitFamily union single
  fuse wit_basic forest_mono not_forest_of_leafless dualWitFamily_basic exists_dualWitFamily
  placed_keys_bounded formulaSites_nonempty)

namespace ProbeR00

/-! ## Negative ⅋-products and their witness partitions -/

section NegPar

/-- **A negative `⅋`-product**: a `⅋` of negative literals `Xᵢ^⊥`, with any bracketing. -/
inductive IsNegPar : Formula → Prop
  | negAtom (i : Nat) : IsNegPar (.negAtom i)
  | par {A B : Formula} : IsNegPar A → IsNegPar B → IsNegPar (.par A B)

/-- **The witness partitions of a negative `⅋`-product are one block**: at a `⅋` the two blocks
fuse. -/
theorem wit_negPar_block : ∀ {N : Formula}, IsNegPar N → ∀ {w : SequentVertex} {W : Part},
    Wit N w W → ∀ {x y : StableSite}, formulaSites N w x → formulaSites N w y → W x y
  | _, .negAtom _, w, W, hW, x, y, hx, hy => by
      have hW' : W = single (.address w) := hW
      subst hW'
      exact ⟨hx, hy⟩
  | _, .par hA hB, w, _, ⟨W₁, W₂, x₀, y₀, h₁, h₂, hx₀, hy₀, e⟩, x, y, hx, hy => by
      subst e
      have b₁ := (wit_basic h₁).2.1 x₀ hx₀
      have b₂ := (wit_basic h₂).2.1 y₀ hy₀
      obtain hx | hx := hx <;> obtain hy | hy := hy
      · exact .inl (wit_negPar_block hA h₁ hx hy)
      · exact .inr (.inr (.inl ⟨wit_negPar_block hA h₁ hx b₁, wit_negPar_block hB h₂ hy b₂⟩))
      · exact .inr (.inr (.inr ⟨wit_negPar_block hB h₂ hx b₂, wit_negPar_block hA h₁ hy b₁⟩))
      · exact .inr (.inl (wit_negPar_block hB h₂ hx hy))

/-- **The witness partitions of the dual of a negative `⅋`-product are singletons**: the dual is a
`⊗` of atoms, and at a `⊗` the partitions are united. -/
theorem wit_dual_negPar_eq : ∀ {N : Formula}, IsNegPar N → ∀ {w : SequentVertex} {W : Part},
    Wit N.dual w W → ∀ {x y : StableSite}, W x y → x = y
  | _, .negAtom _, w, W, hW, _, _, hxy => by
      have hW' : W = single (.address w) := hW
      subst hW'
      exact hxy.1.trans hxy.2.symm
  | _, .par hA hB, _, _, ⟨_, _, h₁, h₂, e⟩, _, _, hxy => by
      subst e
      exact hxy.elim (wit_dual_negPar_eq hA h₁) (wit_dual_negPar_eq hB h₂)

/-- **The dual witness family of a placement of negative `⅋`-products has singleton blocks.** -/
theorem dualWitFamily_negPar_eq : ∀ {Θ : Placement}, (∀ c ∈ Θ, IsNegPar c.1) → ∀ {W : Part},
    DualWitFamily Θ W → ∀ {x y : StableSite}, W x y → x = y
  | [], _, W, hW, _, _, hxy => by
      have hW' : W = SitePartition.empty := hW
      subst hW'
      exact hxy.elim
  | (_, _) :: _, hΘ, _, ⟨_, _, h₁, h₂, e⟩, _, _, hxy => by
      subst e
      exact hxy.elim (wit_dual_negPar_eq (hΘ _ List.mem_cons_self) h₁)
        (dualWitFamily_negPar_eq (fun c hc => hΘ c (List.mem_cons_of_mem _ hc)) h₂)

/-- **A negative `⅋`-product has no tensor.** -/
theorem tensorCount_negPar : ∀ {N : Formula}, IsNegPar N → tensorCount N = 0
  | _, .negAtom _ => rfl
  | _, .par hA hB => by
      simp only [tensorCount, tensorCount_negPar hA, tensorCount_negPar hB]

/-- **The tensors of its dual are one fewer than its leaves.** -/
theorem tensorCount_dual_negPar : ∀ {N : Formula}, IsNegPar N →
    tensorCount N.dual + 1 = leafCount N
  | _, .negAtom _ => rfl
  | _, .par hA hB => by
      have eA := tensorCount_dual_negPar hA
      have eB := tensorCount_dual_negPar hB
      simp only [Formula.dual, tensorCount, leafCount]
      omega

theorem placedTensors_negPar : ∀ {Θ : Placement}, (∀ c ∈ Θ, IsNegPar c.1) → placedTensors Θ = 0
  | [], _ => rfl
  | (C, w) :: Θ, hΘ => by
      have e₁ : tensorCount C = 0 := tensorCount_negPar (hΘ (C, w) List.mem_cons_self)
      have e₂ := placedTensors_negPar (Θ := Θ) fun c hc => hΘ c (List.mem_cons_of_mem _ hc)
      simp only [placedTensors, List.map_cons, List.sum_cons] at e₂ ⊢
      omega

end NegPar

/-! ## Two facts on trees of partitions -/

section Trees

variable {N : Nat} {P Q : Part}

/-- **No double link**: in a tree of two partitions, two distinct sites never lie in one block of
both. The two blocks and the two sites would close a cycle (`not_forest_of_leafless`, on the
partitions cut down to the two sites, `forest_mono`). -/
theorem Tree.not_double (hP : IsPart P) (hQ : IsPart Q) (ht : Tree N P Q) {x y : StableSite}
    (hx : x.key < N) (hy : y.key < N) (hxy : x ≠ y) (hp : P x y) (hq : Q x y) : False := by
  let R : Part := fun u v => (u = x ∨ u = y) ∧ (v = x ∨ v = y)
  have hR : IsPart R := ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, _⟩ ⟨_, c⟩ => ⟨a, c⟩⟩
  have sP : ∀ u v, R u v → P u v := by
    rintro u v ⟨rfl | rfl, rfl | rfl⟩
    · exact hP.left hp
    · exact hp
    · exact hP.symm hp
    · exact hP.right hp
  have sQ : ∀ u v, R u v → Q u v := by
    rintro u v ⟨rfl | rfl, rfl | rfl⟩
    · exact hQ.left hq
    · exact hq
    · exact hQ.symm hq
    · exact hQ.right hq
  have hdom : ∀ u, Dom R R u → u = x ∨ u = y := fun u hu => hu.elim (·.1) (·.1)
  refine not_forest_of_leafless hR hR (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
    (fun u hu => ?_) (x₀ := x) (.inl ⟨.inl rfl, .inl rfl⟩) (forest_mono hP hQ sP sQ ht.forest)
  · rcases hdom u hu with rfl | rfl
    · exact hx
    · exact hy
  · rcases hdom u hu with rfl | rfl
    · exact ⟨⟨.inl rfl, .inl rfl⟩, ⟨.inl rfl, .inl rfl⟩⟩
    · exact ⟨⟨.inr rfl, .inr rfl⟩, ⟨.inr rfl, .inr rfl⟩⟩
  · rcases hu.1 with rfl | rfl
    · exact ⟨y, ⟨.inl rfl, .inr rfl⟩, fun e => hxy e.symm⟩
    · exact ⟨x, ⟨.inr rfl, .inl rfl⟩, hxy⟩
  · rcases hu.1 with rfl | rfl
    · exact ⟨y, ⟨.inl rfl, .inr rfl⟩, fun e => hxy e.symm⟩
    · exact ⟨x, ⟨.inr rfl, .inl rfl⟩, hxy⟩

/-- **A set of sites closed under both partitions holds the whole domain once it meets it**, when
the incidence multigraph is connected: it is a union of components. -/
theorem Connected.closed (hc : Connected P Q) {U : StableSite → Prop}
    (hPU : ∀ u v, U u → P u v → U v) (hQU : ∀ u v, U u → Q u v → U v) {u₀ : StableSite}
    (hu₀ : U u₀) (hd₀ : Dom P Q u₀) {x : StableSite} (hx : Dom P Q x) : U x := by
  have key : ∀ a b, BlockPath P Q a b → U a → U b := by
    intro a b h
    induction h with
    | left h => exact fun ha => hPU _ _ ha h
    | right h => exact fun ha => hQU _ _ ha h
    | trans _ _ ih₁ ih₂ => exact fun ha => ih₂ (ih₁ ha)
  exact key _ _ (hc u₀ x hd₀ hx) hu₀

end Trees

/-! ## The tree of a member -/

section Members

variable {Θ : Placement} {Φ : RawConstellation signature}

/-- **A site held by a star of a member is a site of the placement.** -/
theorem placed_holdsSite_mem (h : placed Θ Φ) {k : Nat} {ℓ : StableSite}
    (hk : HoldsSite Φ (placedSign Θ) k ℓ) : placedSites Θ ℓ :=
  (h.1.2 : Located (placedSites Θ) Φ).mem_of_starPartition (starPartition_self hk)

/-- **A star that holds a site is a star.** -/
theorem holdsSite_isSome {s : StableSite → Bool} {k : Nat} {ℓ : StableSite}
    (hk : HoldsSite Φ s k ℓ) : (Φ k).isSome := by
  obtain ⟨p, t, hp⟩ := hk
  unfold RawConstellation.rayRef at hp
  split at hp
  · rename_i s hs; rw [hs]; rfl
  · cases hp

/-- **The facts of the tree of a member with a member `W` of the dual witness family**: both are
partitions, `W` is a partition of the placement's sites, and the incidence multigraph is a tree. -/
theorem placed_tree (hΘ : PlacedApart Θ) (hne : Θ ≠ []) (h : placed Θ Φ) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {W : Part} (hW : DualWitFamily Θ W) :
    IsPart W ∧ (∀ ℓ, W ℓ ℓ ↔ placedSites Θ ℓ) ∧ IsPart (starPartition Φ (placedSign Θ)) ∧
      Tree N W (starPartition Φ (placedSign Θ)) := by
  obtain ⟨pW, dW, cW⟩ := dualWitFamily_basic hΘ hW
  exact ⟨pW, fun ℓ => ⟨dW ℓ, cW ℓ⟩, isPart_starPartition (placed_atMostOneRayPerSite hΘ h),
    placed_starPartition_orth hΘ hne hN h W hW⟩

end Members

/-! ## The general form: the star of a literal's leaf holds another site -/

section General

variable {C : Formula} {w : SequentVertex} {Θ : Placement} {Φ : RawConstellation signature}

/-- **The leaf of a literal**, and the witness partitions of its dual: one block, `{w}`. -/
theorem literal_facts (hC : C.IsAtomic = true) :
    (∀ ℓ, formulaSites C w ℓ ↔ ℓ = .address w) ∧
      ∀ {W : Part}, Wit C.dual w W → W = single (.address w) := by
  cases C with
  | atom i => exact ⟨fun _ => Iff.rfl, fun h => h⟩
  | negAtom i => exact ⟨fun _ => Iff.rfl, fun h => h⟩
  | tensor a b => cases hC
  | par a b => cases hC

/-- **Lemma S, general form** (agent F, final report §1). In a member of `(C, w), Θ`, with `C` a
literal and `Θ` not empty, at apart addresses, every star that holds the leaf of `C` also holds a
site of `Θ`. Otherwise `{w}` would be a component of its own of the tree of the star partition
with the dual witness family. -/
theorem placed_literal_star_holds_other (hC : C.IsAtomic = true) (hΘ : PlacedApart ((C, w) :: Θ))
    (hne : Θ ≠ []) (h : placed ((C, w) :: Θ) Φ) {k : Nat}
    (hk : HoldsSite Φ (placedSign ((C, w) :: Θ)) k (.address w)) :
    ∃ ℓ, placedSites Θ ℓ ∧ HoldsSite Φ (placedSign ((C, w) :: Θ)) k ℓ := by
  obtain ⟨hsites, hwit⟩ := literal_facts (w := w) hC
  obtain ⟨N, hN⟩ := placed_keys_bounded ((C, w) :: Θ)
  obtain ⟨W, hW⟩ := exists_dualWitFamily ((C, w) :: Θ)
  obtain ⟨pW, dW, pP, ht⟩ := placed_tree hΘ (List.cons_ne_nil _ _) h hN hW
  have hu := placed_atMostOneRayPerSite hΘ h
  have hapart : ∀ ℓ, formulaSites C w ℓ → placedSites Θ ℓ → False :=
    fun ℓ h₁ h₂ => formulaSites_apart_placed hΘ.head ℓ h₁ h₂
  have hw : formulaSites C w (.address w) := (hsites _).mpr rfl
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ ℓ, placedSites Θ ℓ → ¬ HoldsSite Φ (placedSign ((C, w) :: Θ)) k ℓ :=
    fun ℓ h₁ h₂ => hno ⟨ℓ, h₁, h₂⟩
  obtain ⟨W₁, W₂, h₁, h₂, rfl⟩ := hW
  have e₁ := hwit h₁
  subst e₁
  have hd₂ : ∀ ℓ, W₂ ℓ ℓ → placedSites Θ ℓ := (dualWitFamily_basic hΘ.tail h₂).2.1
  have hW₂ : IsPart W₂ := (dualWitFamily_basic hΘ.tail h₂).1
  -- `{w}` is closed under both partitions
  have hUW : ∀ u v, u = .address w → union (single (.address w)) W₂ u v → v = .address w := by
    rintro u v rfl (hv | hv)
    · exact hv.2
    · exact (hapart _ hw (hd₂ _ (hW₂.left hv))).elim
  have hUP : ∀ u v, u = .address w → starPartition Φ (placedSign ((C, w) :: Θ)) u v →
      v = .address w := by
    rintro u v rfl ⟨k', h₁', h₂'⟩
    obtain rfl := hu.star_eq hk h₁'
    rcases placed_holdsSite_mem h h₂' with ⟨c, hc, hcv⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (hsites _).mp hcv
    · exact (hno' v ⟨c, hc, hcv⟩ h₂').elim
  obtain ⟨ℓ, hℓ⟩ := exists_placedSites_of_ne_nil hne
  have hℓ' : placedSites ((C, w) :: Θ) ℓ := by
    obtain ⟨c, hc, hcℓ⟩ := hℓ
    exact ⟨c, List.mem_cons_of_mem _ hc, hcℓ⟩
  have hdℓ : Dom (union (single (.address w)) W₂)
      (starPartition Φ (placedSign ((C, w) :: Θ))) ℓ :=
    .inl ((dW ℓ).mpr hℓ')
  have e := Connected.closed ht.connected hUW hUP (u₀ := .address w) rfl
    (.inr (starPartition_self hk)) hdℓ
  exact hapart _ hw (e ▸ hℓ)

end General

/-! ## Lemma S between negative ⅋-products -/

section Shape

variable {N : Formula} {a : SequentVertex} {Θ : Placement} {Φ : RawConstellation signature}

/-- **No star holds two input leaves**: in a member of `(N^⊥, a), Θ`, with `N` a negative
`⅋`-product, the leaves of `N^⊥` lie in one block of every dual witness partition, so two of them
in one star would be a double link. -/
theorem placed_negPar_input_unique (hN : IsNegPar N) (hΘ : PlacedApart ((N.dual, a) :: Θ))
    (h : placed ((N.dual, a) :: Θ) Φ) {k : Nat} {x y : StableSite}
    (hx : HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k x)
    (hy : HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k y)
    (hxN : formulaSites N.dual a x) (hyN : formulaSites N.dual a y) : x = y := by
  obtain ⟨M, hM⟩ := placed_keys_bounded ((N.dual, a) :: Θ)
  obtain ⟨W, hW⟩ := exists_dualWitFamily ((N.dual, a) :: Θ)
  obtain ⟨pW, dW, pP, ht⟩ := placed_tree hΘ (List.cons_ne_nil _ _) h hM hW
  refine Classical.byContradiction fun hxy => ?_
  obtain ⟨W₁, W₂, h₁, h₂, e⟩ := hW
  rw [Formula.dual_dual] at h₁
  rw [SitePartition.sites_dual] at hxN hyN
  have hWxy : W x y := e ▸ .inl (wit_negPar_block hN h₁ hxN hyN)
  have hmem : ∀ ℓ, formulaSites N a ℓ → placedSites ((N.dual, a) :: Θ) ℓ := fun ℓ hℓ =>
    ⟨_, List.mem_cons_self, by rw [SitePartition.sites_dual]; exact hℓ⟩
  exact Tree.not_double pW pP ht (hM _ (hmem _ hxN)) (hM _ (hmem _ hyN)) hxy hWxy ⟨k, hx, hy⟩

/-- **Every star holds a leaf of the first formula**: in a member of `(C, a), Θ`, with every formula
of `Θ` a negative `⅋`-product and `C` any formula, a star with no leaf of `C` would hold only
singleton blocks of the dual witness partition, and its sites would be a component of their own.
So in a member from any formula to negative `⅋`-products every star holds an input leaf; nothing
is asked of `C`. -/
theorem placed_input_exists {C : Formula} (hΘN : ∀ c ∈ Θ, IsNegPar c.1)
    (hΘ : PlacedApart ((C, a) :: Θ)) (h : placed ((C, a) :: Θ) Φ) {k : Nat}
    (hk : (Φ k).isSome) :
    ∃ x, formulaSites C a x ∧ HoldsSite Φ (placedSign ((C, a) :: Θ)) k x := by
  obtain ⟨M, hM⟩ := placed_keys_bounded ((C, a) :: Θ)
  obtain ⟨W, hW⟩ := exists_dualWitFamily ((C, a) :: Θ)
  obtain ⟨pW, dW, pP, ht⟩ := placed_tree hΘ (List.cons_ne_nil _ _) h hM hW
  have hu := placed_atMostOneRayPerSite hΘ h
  obtain ⟨ℓ₀, hℓ₀⟩ := placed_holdsSite hΘ (List.cons_ne_nil _ _) h hk
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ x, formulaSites C a x →
      ¬ HoldsSite Φ (placedSign ((C, a) :: Θ)) k x := fun x h₁ h₂ => hno ⟨x, h₁, h₂⟩
  obtain ⟨W₁, W₂, h₁, h₂, rfl⟩ := hW
  have hd₁ : ∀ ℓ, W₁ ℓ ℓ → formulaSites C.dual a ℓ := (wit_basic h₁).2.1
  have hW₁ : IsPart W₁ := (wit_basic h₁).1
  let U : StableSite → Prop := HoldsSite Φ (placedSign ((C, a) :: Θ)) k
  have hUW : ∀ u v, U u → union W₁ W₂ u v → U v := by
    rintro u v hu' (hv | hv)
    · have := hd₁ _ (hW₁.left hv)
      rw [SitePartition.sites_dual C] at this
      exact (hno' u this hu').elim
    · rw [← dualWitFamily_negPar_eq hΘN h₂ hv]
      exact hu'
  have hUP : ∀ u v, U u → starPartition Φ (placedSign ((C, a) :: Θ)) u v → U v := by
    rintro u v hu' ⟨k', h₁', h₂'⟩
    obtain rfl := hu.star_eq hu' h₁'
    exact h₂'
  obtain ⟨p, hp⟩ := formulaSites_nonempty C a
  have hdp : Dom (union W₁ W₂) (starPartition Φ (placedSign ((C, a) :: Θ))) p :=
    .inl ((dW p).mpr ⟨_, List.mem_cons_self, hp⟩)
  exact hno' p hp (Connected.closed ht.connected hUW hUP hℓ₀ (.inr (starPartition_self hℓ₀)) hdp)

/-- **Lemma S** (agent K, final report §4.1). Let `N` and every formula of `Θ` be negative
`⅋`-products, and `Φ` an admissible arrow over `(N^⊥, a), Θ`, so an arrow from `N` to the formulas
of `Θ`. Then:
1. every star of `Φ` holds exactly one leaf of `N^⊥`;
2. every leaf of the placement is held by exactly one star;
3. at every leaf `Φ` has exactly one ray of the leaf's sign, and none of the other sign;
4. `Φ` has exactly as many stars as `N` has leaves.

So each output leaf `q` lies in exactly one star, and that star holds exactly one input leaf,
`φ(q)`; and every other ray is plain (`Located`). -/
theorem lemmaS (hN : IsNegPar N) (hΘN : ∀ c ∈ Θ, IsNegPar c.1)
    (h : IsAdmissibleArrow ((N.dual, a) :: Θ) Φ) :
    (∀ k, (Φ k).isSome → ∃ x, formulaSites N.dual a x ∧
        HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k x ∧
        ∀ y, formulaSites N.dual a y → HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k y →
          y = x) ∧
      (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ →
        ∃ k, HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k ℓ ∧
          ∀ k', HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k' ℓ → k' = k) ∧
      (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ → ∀ {k p k' p' : Nat} {t t' : Term signature},
        Φ.rayRef k p = some (siteRay (placedSign ((N.dual, a) :: Θ) ℓ) ℓ t) →
        Φ.rayRef k' p' = some (siteRay (placedSign ((N.dual, a) :: Θ) ℓ) ℓ t') →
          (k, p) = (k', p')) ∧
      (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ →
        ¬ HasSiteRay Φ (!placedSign ((N.dual, a) :: Θ) ℓ) ℓ) ∧
      (∀ {M B : Nat}, Φ.SupportBelow M →
        (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ → ℓ.key < B) → starCount M Φ = leafCount N) := by
  have hΘ := h.arrow.apart
  have hm := h.arrow.mem
  have hu := placed_atMostOneRayPerSite hΘ hm
  refine ⟨fun k hk => ?_, fun ℓ hℓ => ?_, fun ℓ _ => hu.eq, fun ℓ hℓ => ?_,
    fun hM hB => ?_⟩
  · obtain ⟨x, hx, hkx⟩ := placed_input_exists hΘN hΘ hm hk
    exact ⟨x, hx, hkx, fun y hy hky => placed_negPar_input_unique hN hΘ hm hky hkx hy hx⟩
  · obtain ⟨c, hc, hcℓ⟩ := hℓ
    have hsign := placedSign_eq_leafSign hΘ hc hcℓ
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route c.1 c.2).mp hcℓ
    obtain ⟨-, k, ⟨p, t, hk⟩, -⟩ :=
      leafCoverage_iff_starPartition.mp ((h.admissible c hc).complete π hπ)
    have hk' : HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k (.address (c.2.1, c.2.2 ++ π)) :=
      ⟨p, t, by rw [hsign]; exact hk⟩
    exact ⟨k, hk', fun k' hk'' => hu.star_eq hk'' hk'⟩
  · obtain ⟨c, hc, hcℓ⟩ := hℓ
    have hsign := placedSign_eq_leafSign hΘ hc hcℓ
    rw [hsign]
    intro hs
    have := ((admissibleAt_iff_leafSign.mp (h.admissible c hc)) ℓ hcℓ _).mp hs
    cases e : leafSign c.1 c.2 ℓ <;> simp [e] at this
  · have hc := admissible_starCount hΘ (List.cons_ne_nil _ _) h hM hB
    have e₁ := tensorCount_dual_negPar hN
    have e₂ := placedTensors_negPar hΘN
    simp only [placedTensors, List.map_cons, List.sum_cons] at hc e₂
    omega

end Shape

end ProbeR00

end TranscendentalSyntax.MLL.LocalisedStellar
