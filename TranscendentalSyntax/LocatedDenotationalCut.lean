import TranscendentalSyntax.LocatedComposition
import TranscendentalSyntax.LocatedPolarityFlip

/-!
# Denotational cut: the transport of a premise through the cut, and consumption up to presentation

The denotational-cut gate of #58's C3 programme, after #312 (`LocatedComposition`), set by #312's
review (sections 3 and 5). A reconstruction (#58's evidence label 6), on the library's
ray-injective execution, which ES2022 Def 2.16 does not ask for, under `hMGU`, at #294's stable
sites, in #292's linear base (`linearBase`, the counting-classes reading). `K_A` is #312's
`cutWiring`, a leafwise elaboration motivated by ES2022 Def 4.17, not a proved translation of it.

Two objects are kept apart throughout: **`𝒰_L`**, the residual linear universe in which #312's
`composition_linearAt` puts an admissible composite's execution, and **membership of an
interpretation `⟦⊢ Γ, Δ⟧_Ω`**, which is what a denotational cut rule would assert. And two kinds of
premise: **semantic elements** (members of an interpretation) and **proof-net translations**
(#294's stable vehicles of typed structures); #312's calibration composes translations only.

**What is proved** (Lean):
- **Consumption does not see presentations** (`Consumes.of_presentationEquiv`), so #312's
  `Admissible` can be checked on any presentation of a composite.
- **Two binary stars linked at one site, any polarities** (`stablePair_execution`):
  `Ex([x₁ a(X), y b(X)] + [!y b(X), x₂ d(X)])` is `[x₁ a(X), x₂ d(X)]`, up to equivalence of
  presentations, multiplicities included, for `a`, `b`, `d` pairwise distinct. It follows #312's
  `stableTriple_execution` (one tree component for the colour of the link, #207; its entry is its
  two free rays, #209), for two stars and any polarities.
- **The transport of a premise through an atomic cut is its flip at the interface, relocated**
  (`transport_atomic`): for `K = [−a(X), −b(X)]` (`A` atomic at `a`, `A^⊥` at `b`) and the
  binary premise `Q = [+b(X), x d(X)]` (one ray of `Δ` at `d`), `Ex(K ⊎ Q)` is
  `swap(b, a)(flipAt (· = b) Q) = [−a(X), x d(X)]`, up to presentation, counting classes. With
  `Δ` empty, the flip at the interface is #312's polarity flip of all of `Q`'s selected rays.

**By hand, not in Lean.**
- The same for `A` with two leaves and `Q = [+a₁′(X), +a₂′(X)]`: `K_A ⊎ Q` is a three-star path
  `[−a₁, −a₁′] + [+a₁′, +a₂′] + [−a₂′, −a₂]`, and its execution is `[−a₁(X), −a₂(X)] = flip(Q)`
  relocated, by `stableTriple_execution`'s argument with these polarities (not formalised).
- **The sufficient condition gives membership.** If the composite is admissible and the transport
  `φ = Ex(K_A ⊎ Q)` lies in `⟦⊢ A^⊥, Δ⟧` at `A`'s sites, then `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦⊢ Γ, Δ⟧`. For
  `Δ` empty: for a test `T ∈ ⟦Γ⟧^⊥`, `T ⊎ φ` is a test of `⟦⊢ Γ, A⟧`, so `P ⊎ T ⊎ φ` is in
  `𝒰`; #292's execution invariance for the pair `(K_A ⊎ Q, P ⊎ T)` and then for
  `(P ⊎ K_A ⊎ Q, T)` gives finitely many classes for `Ex(P ⊎ K_A ⊎ Q) ⊎ T`, once at most one
  partner is checked site by site (rays at `Γ`'s sites meet `P` and `T` only, rays at the
  interface `P`, `K_A` and `Q` only). What is not formalised: that site-by-site check for an
  arbitrary `P`, and above all that `Ex(R) ⊎ T` has at most one partner when `R ⊎ T` does, which
  needs the rays of `Ex(R)` to come injectively from the free rays of `R`'s classes (a freezing
  property the library does not state: `LinearLocated` proves `SeesExecution` for `⊥^fin`, not
  for `O_L`). So even the atomic, `Δ`-empty case is not in Lean.
- **Flip-closure gives the condition for every admissible premise.** An admissible `Q` has, for
  each leaf of `A^⊥`, exactly one selected ray there, positive (a second or a negative one would
  give a ray two partners or none); so `Ex(K_A ⊎ Q)` is `Q` flipped at the interface and relocated
  (Lean for one atom and one binary star, `transport_atomic`). Over a flip-closed basis,
  `⟦A^⊥⟧` is flip-closed (`LocatedBasis.interp_flipClosed`, Lean) and relocation-invariant (#302's
  adapter), so the transport is again a member. For every member, admissible or not, it fails
  over every basis: `∅` (`LocatedDenotationalCutExamples.transport_empty_not_mem`, Lean).

**What is not claimed.** No semantic cut rule: nothing here puts an execution in `⟦⊢ Γ, Δ⟧`. Not
ES2022 Thm 6.12 or Thm 4.19 at the stable sites, not a translation of Def 4.17, and nothing about
the normalising bases.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-- **Consumption does not see presentations**: the rays of an equivalent presentation are the
original rays renamed, star by star, with the same colours, locations and links. -/
theorem Consumes.of_presentationEquiv {R R' : RawConstellation signature}
    {C : StableSite → Prop} (e : R.PresentationEquiv R') (h : Consumes R C) : Consumes R' C := by
  intro i r hr ⟨ℓ, hℓ, hat⟩
  have hv := e.symm.ray_value r
  obtain ⟨k, s, hd⟩ := h (e.symm.ray r)
    (by rw [hv]; exact (hasSelectedColour_rename _ _ _).mpr hr)
    ⟨ℓ, hℓ, by rw [hv]; exact hat.rename _⟩
  refine ⟨_, e.ray s, ?_⟩
  rw [hv] at hd
  rw [e.ray_value, ← Term.rename_backward_forward (e.symm.star r.occurrence).permutation r.value]
  exact (dual_rename_iff _ _ _ (e.symm.star r.occurrence).permutation.symm _).mpr hd

/-! ## One cut star against one binary star, any polarities -/

/-- **The two links of a pair**: `(0, 1)` with `(1, 0)`. -/
def PairLink (i m j m' : Nat) : Prop :=
  (i = 0 ∧ m = 1 ∧ j = 1 ∧ m' = 0) ∨ (i = 1 ∧ m = 0 ∧ j = 0 ∧ m' = 1)

/-- The sites of a pair `[x₁ a(X), y b(X)] + [!y b(X), x₂ d(X)]`: the link at `b`, the outer ends
`a` and `d` apart from it and from each other. The polarities are any. -/
structure StablePairSites (x₁ y x₂ : Bool) (a b d : StableSite) : Prop where
  ab : a ≠ b
  db : d ≠ b
  ad : a ≠ d

section StablePair

variable (x₁ y x₂ : Bool) (a b d : StableSite)

/-- The rays of the pair, by star and position: `[x₁ a(X), y b(X)]` and `[!y b(X), x₂ d(X)]`. -/
def stablePairRay : Nat → Nat → Term signature
  | 0, 0 => stableRay x₁ a
  | 0, _ => stableRay y b
  | _, 0 => stableRay (!y) b
  | _, _ => stableRay x₂ d

/-- The star of the pair at `i`. -/
def stablePairStar (i : Nat) : RawStar signature :=
  binaryStar (stablePairRay x₁ y x₂ a b d i 0) (stablePairRay x₁ y x₂ a b d i 1)

/-- **Two binary stars linked at `b`**: `[x₁ a(X), y b(X)]` and `[!y b(X), x₂ d(X)]`, any
polarities. -/
def stablePair : RawConstellation signature :=
  RawConstellation.ofList [stablePairStar x₁ y x₂ a b d 0, stablePairStar x₁ y x₂ a b d 1]

/-- **Its contraction**, `[x₁ a(X), x₂ d(X)]`. -/
def stablePairContraction : RawStar signature := binaryStar (stableRay x₁ a) (stableRay x₂ d)

variable {x₁ y x₂ a b d}

theorem stablePair_of_lt {i : Nat} (hi : i < 2) :
    stablePair x₁ y x₂ a b d i = some (stablePairStar x₁ y x₂ a b d i) := by
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl <;> rfl

/-- The ray at a star and a position. -/
def stablePairCanon (i m : Nat) (hi : i < 2) (hm : m < 2) :
    IndexedRay (stablePair x₁ y x₂ a b d) i :=
  { count := 2, star := (stablePairStar x₁ y x₂ a b d i).2, found := stablePair_of_lt hi,
    index := ⟨m, hm⟩ }

/-- **Every ray of the pair is at a star below 2 and a position below 2.** -/
theorem stablePair_ray_cases {i : Nat} (r : IndexedRay (stablePair x₁ y x₂ a b d) i) :
    i < 2 ∧ r.index.val < 2 ∧ r.value = stablePairRay x₁ y x₂ a b d i r.index.val := by
  have hi : i < 2 := by
    have := RawConstellation.ofList_isSome_iff.mp r.isSome
    simpa using this
  have hf := stablePair_of_lt (x₁ := x₁) (y := y) (x₂ := x₂) (a := a) (b := b) (d := d) hi
  have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hf))
  have hm : r.index.val < 2 := by
    have := r.index.isLt
    omega
  refine ⟨hi, hm, ?_⟩
  rw [IndexedRay.value_of_binaryStar r hf]
  have hi' : i = 0 ∨ i = 1 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hm' with h | h <;> simp [h, stablePairRay]

private theorem colour_eq_iff' {ℓ ℓ' : StableSite} : ℓ.colour = ℓ'.colour ↔ ℓ = ℓ' :=
  ⟨StableSite.colour_injective, fun h => h ▸ rfl⟩

private theorem interface_iff' {ℓ : StableSite} {p : Bool} :
    interfaceColours b b p ℓ.colour ↔ ℓ = b := by
  unfold interfaceColours
  rw [colour_eq_iff', or_self]

private theorem selectStable_colour' {ℓ : StableSite} {p : Bool} : selectStable p ℓ.colour :=
  ⟨ℓ, rfl⟩

/-- **Two rays of the pair are linked for the colour of `b` exactly when they form its link.** -/
theorem stablePair_dual_iff (h : StablePairSites x₁ y x₂ a b d) {i m j m' : Nat}
    (hi : i < 2) (hm : m < 2) (hj : j < 2) (hm' : m' < 2) :
    Dual (interfaceColours b b) (stablePairRay x₁ y x₂ a b d i m)
      (stablePairRay x₁ y x₂ a b d j m') ↔ PairLink i m j m' := by
  have hi' : i = 0 ∨ i = 1 := by omega
  have hm₁ : m = 0 ∨ m = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  have hm₂ : m' = 0 ∨ m' = 1 := by omega
  have := h.ab
  have := h.db
  have := h.ad
  have := h.ab.symm
  have := h.db.symm
  have := h.ad.symm
  rcases hi' with rfl | rfl <;> rcases hm₁ with rfl | rfl <;>
    rcases hj' with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
    simp_all [stablePairRay, dual_stableRay_iff, interface_iff', PairLink]

/-- **The same for all the site colours**: the outer ends have no partner. -/
theorem stablePair_dual_stable_iff (h : StablePairSites x₁ y x₂ a b d) {i m j m' : Nat}
    (hi : i < 2) (hm : m < 2) (hj : j < 2) (hm' : m' < 2) :
    Dual selectStable (stablePairRay x₁ y x₂ a b d i m) (stablePairRay x₁ y x₂ a b d j m') ↔
      PairLink i m j m' := by
  have hi' : i = 0 ∨ i = 1 := by omega
  have hm₁ : m = 0 ∨ m = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  have hm₂ : m' = 0 ∨ m' = 1 := by omega
  have := h.ab
  have := h.db
  have := h.ad
  have := h.ab.symm
  have := h.db.symm
  have := h.ad.symm
  rcases hi' with rfl | rfl <;> rcases hm₁ with rfl | rfl <;>
    rcases hj' with rfl | rfl <;> rcases hm₂ with rfl | rfl <;>
    simp_all [stablePairRay, dual_stableRay_iff, selectStable_colour', PairLink]

theorem stablePair_link_of_dual (h : StablePairSites x₁ y x₂ a b d) {i j : Nat}
    {r : IndexedRay (stablePair x₁ y x₂ a b d) i} {s : IndexedRay (stablePair x₁ y x₂ a b d) j}
    (hd : Dual (interfaceColours b b) r.value s.value) : PairLink i r.index.val j s.index.val := by
  obtain ⟨hi, hm, hrv⟩ := stablePair_ray_cases r
  obtain ⟨hj, hm', hsv⟩ := stablePair_ray_cases s
  rw [hrv, hsv] at hd
  exact (stablePair_dual_iff h hi hm hj hm').mp hd

/-- **The colour of `b` and all the site colours select the same links of the pair.** -/
theorem stablePair_sameLinks (h : StablePairSites x₁ y x₂ a b d) :
    (stablePair x₁ y x₂ a b d).SameLinks selectStable (interfaceColours b b) := by
  intro i j r s
  obtain ⟨hi, hm, hrv⟩ := stablePair_ray_cases r
  obtain ⟨hj, hm', hsv⟩ := stablePair_ray_cases s
  rw [hrv, hsv, stablePair_dual_iff h hi hm hj hm', stablePair_dual_stable_iff h hi hm hj hm']

private theorem stableRay_oneVariable' (p : Bool) (ℓ : StableSite) :
    (stableRay p ℓ).HasVar 0 ∧ ∀ z, (stableRay p ℓ).HasVar z → z = 0 := by
  have hpos : 0 < (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity := by
    rw [show (Head.colour p ℓ.colour ℓ.colour_colourable : Head signature).arity =
      signature.arity ℓ.colour from rfl, arity_of_colourable ℓ.colour_colourable]
    exact Nat.one_pos
  exact ⟨⟨⟨0, hpos⟩, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

theorem stablePair_oneVariable : (stablePair x₁ y x₂ a b d).OneVariable := by
  intro i r
  obtain ⟨hi, hm, hval⟩ := stablePair_ray_cases r
  rw [hval]
  have hi' : i = 0 ∨ i = 1 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hm' with h | h <;> rw [h] <;>
    simp only [stablePairRay] <;> exact stableRay_oneVariable' _ _

theorem stablePair_equalLinked (h : StablePairSites x₁ y x₂ a b d) :
    (stablePair x₁ y x₂ a b d).EqualLinked (interfaceColours b b) := by
  intro i j s s' hd
  have hl := stablePair_link_of_dual h hd
  rw [(stablePair_ray_cases s).2.2, (stablePair_ray_cases s').2.2]
  rcases hl with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂] <;> rfl

theorem stablePair_supportBelow : (stablePair x₁ y x₂ a b d).SupportBelow 2 := by
  intro i hi
  have := RawConstellation.ofList_isSome_iff.mp hi
  simpa using this

private theorem not_interface_of_ne {ℓ : StableSite} (hne : ℓ ≠ b) {p : Bool} :
    ¬ HasSelectedColour (interfaceColours b b) (stableRay p ℓ) := by
  rintro (hs | ⟨_, hs⟩)
  · exact hne (interface_iff'.mp hs)
  · exact hs

theorem stablePair_uniquePartners (h : StablePairSites x₁ y x₂ a b d) :
    (stablePair x₁ y x₂ a b d).UniquePartners (interfaceColours b b) := by
  intro i r hsel
  obtain ⟨hi, hm, hval⟩ := stablePair_ray_cases r
  have hex : ∃ j m', j < 2 ∧ m' < 2 ∧ PairLink i r.index.val j m' := by
    have hi' : i = 0 ∨ i = 1 := by omega
    have hm₁ : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl <;> rcases hm₁ with h' | h'
    · rw [hval, h'] at hsel
      exact absurd hsel (not_interface_of_ne h.ab)
    · exact ⟨1, 0, by decide, by decide, by unfold PairLink; omega⟩
    · exact ⟨0, 1, by decide, by decide, by unfold PairLink; omega⟩
    · rw [hval, h'] at hsel
      exact absurd hsel (not_interface_of_ne h.db)
  obtain ⟨j, m', hj, hm', hl⟩ := hex
  refine ⟨j, stablePairCanon j m' hj hm', ?_, fun j' s' hd' => ?_⟩
  · rw [hval, (stablePair_ray_cases (stablePairCanon j m' hj hm')).2.2]
    exact (stablePair_dual_iff h hi hm hj hm').mpr hl
  · have hl' := stablePair_link_of_dual h hd'
    change j' = j ∧ s'.index.val = m'
    unfold PairLink at hl hl'
    omega

theorem stablePair_atMostOneSelected (h : StablePairSites x₁ y x₂ a b d) (i : Nat) :
    (stablePair x₁ y x₂ a b d).AtMostOneSelected (interfaceColours b b) i := by
  intro r s hr hs
  obtain ⟨hi, hm, hrv⟩ := stablePair_ray_cases r
  obtain ⟨-, hm', hsv⟩ := stablePair_ray_cases s
  rw [hrv] at hr
  rw [hsv] at hs
  have hi' : i = 0 ∨ i = 1 := by omega
  have hm₁ : r.index.val = 0 ∨ r.index.val = 1 := by omega
  have hm₂ : s.index.val = 0 ∨ s.index.val = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hm₁ with h₁ | h₁ <;> rcases hm₂ with h₂ | h₂ <;>
    rw [h₁, h₂] <;> rw [h₁] at hr <;> rw [h₂] at hs
  all_goals first
    | rfl
    | exact absurd hr (not_interface_of_ne h.ab)
    | exact absurd hs (not_interface_of_ne h.ab)
    | exact absurd hr (not_interface_of_ne h.db)
    | exact absurd hs (not_interface_of_ne h.db)

theorem stablePair_acyclic (h : StablePairSites x₁ y x₂ a b d) :
    DependencyAcyclic (stablePair x₁ y x₂ a b d) (interfaceColours b b) :=
  RawConstellation.UniquePartners.dependencyAcyclic (stablePair_uniquePartners h) fun _ =>
    .inl (stablePair_atMostOneSelected h _)

theorem stablePair_zero : (stablePair x₁ y x₂ a b d 0).isSome := rfl

theorem stablePair_linked :
    (stablePair x₁ y x₂ a b d).Linked (interfaceColours b b) 0 1 :=
  ⟨stablePairCanon 0 1 (by decide) (by decide), stablePairCanon 1 0 (by decide) (by decide),
    show Dual (interfaceColours b b) (stableRay y b) (stableRay (!y) b) from
      dual_stableRay_iff.mpr ⟨Or.inl rfl, Or.inl rfl, by simp, rfl⟩⟩

theorem stablePair_reach {j : Nat} (hj : j < 2) :
    (stablePair x₁ y x₂ a b d).LinkReach (interfaceColours b b) 0 j := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact .refl
  · exact RawConstellation.LinkReach.refl.tail stablePair_linked

variable (h : StablePairSites x₁ y x₂ a b d)

/-- The diagram of the pair's one component. -/
noncomputable abbrev stablePairDiagram :
    DiagramOver (quotientOfRaw (stablePair x₁ y x₂ a b d)) (interfaceColours b b) :=
  presentedDiagramOver ((stablePair x₁ y x₂ a b d).componentDiagram 2 0 stablePair_supportBelow
    (stablePair_uniquePartners h) stablePair_zero)

theorem stablePair_zero_mem :
    0 ∈ (stablePair x₁ y x₂ a b d).component (interfaceColours b b) 2 0 :=
  RawConstellation.self_mem_component stablePair_supportBelow stablePair_zero

theorem stablePair_one_mem :
    1 ∈ (stablePair x₁ y x₂ a b d).component (interfaceColours b b) 2 0 :=
  RawConstellation.mem_component_of_linked stablePair_supportBelow stablePair_zero_mem
    stablePair_linked

noncomputable abbrev stablePairV0 :
    Fin ((stablePair x₁ y x₂ a b d).component (interfaceColours b b) 2 0).length :=
  (stablePair x₁ y x₂ a b d).componentVertex 2 0 stablePair_zero_mem

noncomputable abbrev stablePairV1 :
    Fin ((stablePair x₁ y x₂ a b d).component (interfaceColours b b) 2 0).length :=
  (stablePair x₁ y x₂ a b d).componentVertex 2 0 stablePair_one_mem

theorem stablePairV0_label :
    (stablePairDiagram h).diagram.presentation.map.vertex stablePairV0 = 0 :=
  RawConstellation.componentVertex_label stablePair_zero_mem

theorem stablePairV1_label :
    (stablePairDiagram h).diagram.presentation.map.vertex stablePairV1 = 1 :=
  RawConstellation.componentVertex_label stablePair_one_mem

theorem stablePairV0_ne_stablePairV1 :
    (stablePairV0 : Fin ((stablePair x₁ y x₂ a b d).component (interfaceColours b b) 2 0).length) ≠
      stablePairV1 := by
  intro e
  have h₀ := RawConstellation.componentVertex_label
    (stablePair_zero_mem (x₁ := x₁) (y := y) (x₂ := x₂) (a := a) (b := b) (d := d))
  have h₁ := RawConstellation.componentVertex_label
    (stablePair_one_mem (x₁ := x₁) (y := y) (x₂ := x₂) (a := a) (b := b) (d := d))
  have h' := congrArg
    (fun v : Fin ((stablePair x₁ y x₂ a b d).component (interfaceColours b b) 2 0).length =>
      ((stablePair x₁ y x₂ a b d).component (interfaceColours b b) 2 0)[v]) e
  exact absurd (h₀.symm.trans (h'.trans h₁)) (by decide)

include h in
theorem eq_stablePairV0
    {v : Fin ((stablePair x₁ y x₂ a b d).component (interfaceColours b b) 2 0).length}
    (hv : (stablePairDiagram h).diagram.presentation.map.vertex v = 0) : v = stablePairV0 :=
  RawConstellation.component_vertex_inj (hv.trans (stablePairV0_label h).symm)

include h in
theorem eq_stablePairV1
    {v : Fin ((stablePair x₁ y x₂ a b d).component (interfaceColours b b) 2 0).length}
    (hv : (stablePairDiagram h).diagram.presentation.map.vertex v = 1) : v = stablePairV1 :=
  RawConstellation.component_vertex_inj (hv.trans (stablePairV1_label h).symm)

omit h in
private theorem stablePair_unselected (h : StablePairSites x₁ y x₂ a b d) {i : Nat}
    (r : IndexedRay (stablePair x₁ y x₂ a b d) i)
    (hn : ¬ HasSelectedColour (interfaceColours b b) r.value) :
    (i = 0 ∧ r.index.val = 0) ∨ (i = 1 ∧ r.index.val = 1) := by
  obtain ⟨hi, hm, hval⟩ := stablePair_ray_cases r
  rw [hval] at hn
  have hi' : i = 0 ∨ i = 1 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  have _ := h
  rcases hi' with rfl | rfl <;> rcases hm' with h' | h' <;> rw [h'] at hn
  · exact .inl ⟨rfl, h'⟩
  · exact absurd (Or.inl (Or.inl rfl)) hn
  · exact absurd (Or.inl (Or.inl rfl)) hn
  · exact .inr ⟨rfl, h'⟩

/-- **A port of the pair's diagram is free exactly when it is an outer end.** -/
theorem stablePair_freePort_iff (p : RayPort (stablePairDiagram h).graph) :
    FreePort (stablePairDiagram h) p ↔
      (p.vertex = stablePairV0 ∧ p.position = 0) ∨ (p.vertex = stablePairV1 ∧ p.position = 1) := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (stablePairDiagram h).rawRayAtAvailablePort p hp.1
    have hsel := (RawConstellation.componentDiagram_freePort_iff stablePair_supportBelow
      (stablePair_uniquePartners h) stablePair_zero p r hr).mp hp
    rcases stablePair_unselected h r hsel with ⟨hi, hm⟩ | ⟨hi, hm⟩
    · exact .inl ⟨eq_stablePairV0 h hi, hr ▸ hm⟩
    · exact .inr ⟨eq_stablePairV1 h hi, hr ▸ hm⟩
  · rintro (⟨hvx, hpos⟩ | ⟨hvx, hpos⟩)
    · obtain ⟨w, m⟩ := p
      change w = stablePairV0 at hvx
      change m = 0 at hpos
      subst hvx hpos
      exact (RawConstellation.componentDiagram_freePort_iff stablePair_supportBelow
        (stablePair_uniquePartners h) stablePair_zero ⟨stablePairV0, 0⟩
        ((stablePairCanon 0 0 (by decide) (by decide)).castOcc
          (stablePairV0_label h).symm) rfl).mpr (not_interface_of_ne h.ab)
    · obtain ⟨w, m⟩ := p
      change w = stablePairV1 at hvx
      change m = 1 at hpos
      subst hvx hpos
      exact (RawConstellation.componentDiagram_freePort_iff stablePair_supportBelow
        (stablePair_uniquePartners h) stablePair_zero ⟨stablePairV1, 1⟩
        ((stablePairCanon 1 1 (by decide) (by decide)).castOcc
          (stablePairV1_label h).symm) rfl).mpr (not_interface_of_ne h.db)

noncomputable def stablePairPortA :
    {p : RayPort (stablePairDiagram h).graph // FreePort (stablePairDiagram h) p} :=
  ⟨⟨stablePairV0, 0⟩, (stablePair_freePort_iff h _).mpr (.inl ⟨rfl, rfl⟩)⟩

noncomputable def stablePairPortD :
    {p : RayPort (stablePairDiagram h).graph // FreePort (stablePairDiagram h) p} :=
  ⟨⟨stablePairV1, 1⟩, (stablePair_freePort_iff h _).mpr (.inr ⟨rfl, rfl⟩)⟩

private theorem fin_two_cases' (j : Fin 2) : j = 0 ∨ j = 1 := by
  have := j.isLt
  by_cases h : j.val = 0
  · exact .inl (Fin.ext h)
  · exact .inr (Fin.ext (by omega))

open Classical in
noncomputable def stablePairOrder :
    IndexBijection (Fin 2)
      {p : RayPort (stablePairDiagram h).graph // FreePort (stablePairDiagram h) p} where
  forward j := if j.val = 0 then stablePairPortA h else stablePairPortD h
  backward p := if p.val.vertex = stablePairV0 then 0 else 1
  leftInv j := by
    rcases fin_two_cases' j with rfl | rfl
    · exact ite_eq_left_iff.mpr fun h => absurd rfl h
    · exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm stablePairV0_ne_stablePairV1)
  rightInv p := by
    rcases (stablePair_freePort_iff h p.val).mp p.property with ⟨hvx, hpos⟩ | ⟨hvx, hpos⟩
    · have hb : (if p.val.vertex = stablePairV0 then (0 : Fin 2) else 1) = 0 :=
        ite_eq_left_iff.mpr fun h => absurd hvx h
      show (if (if p.val.vertex = stablePairV0 then (0 : Fin 2) else 1).val = 0 then
        stablePairPortA h else stablePairPortD h) = p
      rw [hb]
      obtain ⟨⟨w, m⟩, hp⟩ := p
      change w = stablePairV0 at hvx
      change m = 0 at hpos
      subst hvx hpos
      rfl
    · have hne : p.val.vertex ≠ stablePairV0 := hvx ▸ Ne.symm stablePairV0_ne_stablePairV1
      have hb : (if p.val.vertex = stablePairV0 then (0 : Fin 2) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h => absurd h hne
      show (if (if p.val.vertex = stablePairV0 then (0 : Fin 2) else 1).val = 0 then
        stablePairPortA h else stablePairPortD h) = p
      rw [hb]
      obtain ⟨⟨w, m⟩, hp⟩ := p
      change w = stablePairV1 at hvx
      change m = 1 at hpos
      subst hvx hpos
      rfl

noncomputable abbrev stablePairClass :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (stablePair x₁ y x₂ a b d))
      (interfaceColours b b) :=
  (stablePair x₁ y x₂ a b d).componentClass stablePair_supportBelow (stablePair_uniquePartners h)
    (RawConstellation.EqualLinked.renamingLinked (stablePair_equalLinked h)) ⟨0, stablePair_zero⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

theorem stablePair_entry :
    rayInjectiveExecution hMGU (stablePairClass h) =
      Quotient.mk _ (stablePairContraction x₁ x₂ a d) := by
  refine rayInjectiveExecution_oneVariable_eq hMGU (stablePairDiagram h) rfl
    stablePair_oneVariable (stablePair_equalLinked h) (stablePairContraction x₁ x₂ a d).2
    (stablePairOrder h) fun j => ?_
  rcases fin_two_cases' j with rfl | rfl
  · exact (stablePairDiagram h).freeRayValue_eq (stablePairPortA h)
      ((stablePairCanon 0 0 (by decide) (by decide)).castOcc (stablePairV0_label h).symm) rfl
  · exact (stablePairDiagram h).freeRayValue_eq (stablePairPortD h)
      ((stablePairCanon 1 1 (by decide) (by decide)).castOcc (stablePairV1_label h).symm) rfl

include h in
/-- **Two binary stars linked at one site execute to the star of their outer ends**:
`Ex([x₁ a(X), y b(X)] + [!y b(X), x₂ d(X)]) = [x₁ a(X), x₂ d(X)]`, for any polarities, up to
equivalence of presentations, multiplicities included. The pair is one tree component for the
colour of `b` (#207), whose entry is its two free rays (#209). -/
theorem stablePair_execution :
    (rayInjectiveExecutionRaw hMGU (stablePair x₁ y x₂ a b d) selectStable).PresentationEquivalent
      (RawConstellation.ofList [stablePairContraction x₁ x₂ a d]) := by
  have hc := rayInjectiveExecutionRaw_presentationEquivalent_components hMGU
    stablePair_supportBelow (stablePair_uniquePartners h)
    (RawConstellation.EqualLinked.renamingLinked (stablePair_equalLinked h))
    (fun o => (stablePair_acyclic h).treeComponent 2 o.val)
    (fun _ : Unit => (⟨0, stablePair_zero⟩ : (stablePair x₁ y x₂ a b d).Occurrence))
    (fun o => ⟨(), stablePair_reach (stablePair_supportBelow _ o.property)⟩)
    (fun _ _ _ => rfl) (code := fun _ => 0) (fun _ _ _ => rfl)
    (star := fun _ => stablePairContraction x₁ x₂ a d) (fun _ => (stablePair_entry h hMGU).symm)
  rw [ofFamily_unit] at hc
  obtain ⟨e⟩ := hc
  exact ⟨(rayInjectiveExecutionRaw_reselect hMGU (stablePair_sameLinks h)).trans e⟩

end StablePair

/-! ## The transport of a premise through an atomic cut -/

section Transport

variable {a b d : StableSite} {x : Bool}

/-- **The flip at `b`, then `b` moved to `a`, of `[+b(X), x d(X)]`** is `[−a(X), x d(X)]`. -/
theorem relocate_flipAt_binary (hdb : d ≠ b) (hda : d ≠ a) :
    (SiteRelocation.swap b a).relocate (flipAt (· = b)
      (RawConstellation.ofList [binaryStar (stableRay true b) (stableRay x d)])) =
      RawConstellation.ofList [binaryStar (stableRay false a) (stableRay x d)] := by
  unfold flipAt
  rw [RawConstellation.mapRays_ofList]
  show (RawConstellation.ofList _).mapRays _ = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [⟨2, fun k => SiteRelocation.ray _
    (flipRay _ (if k.val = 0 then stableRay true b else stableRay x d))⟩] = _
  congr
  funext k
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte]
    rw [flipRay_stableRay_of_mem (M := (· = b)) rfl, SiteRelocation.ray_stableRay,
      SiteRelocation.swap_map_left]
    rfl
  · simp only [hk, ↓reduceIte]
    rw [flipRay_stableRay_of_not_mem (M := (· = b)) hdb, SiteRelocation.ray_stableRay]
    have : (SiteRelocation.swap b a).map d = d := by
      show (if d = b then a else if d = a then b else d) = d
      rw [ite_eq_right_iff.mpr fun h => absurd h hdb, ite_eq_right_iff.mpr fun h => absurd h hda]
    rw [this]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The transport of a binary premise through an atomic cut is its flip, relocated** (task of
#312's review, section 3): for the cut star `K = [−a(X), −b(X)]` (`A` atomic at `a`, `A^⊥` at
`b`) and `Q = [+b(X), x d(X)]` (`A^⊥` at `b`, one `Δ` ray at `d`), `Ex(K ⊎ Q)` is `Q` with its
interface ray flipped and moved from `b` to `a`, `[−a(X), x d(X)]`, up to equivalence of
presentations, multiplicities included (`stablePair_execution`). The ray at `Δ` keeps its sign:
the flip is at the interface only (`flipAt (· = b)`); with `Δ` empty it is the whole flip. -/
theorem transport_atomic (hab : a ≠ b) (hdb : d ≠ b) (hda : d ≠ a) :
    (rayInjectiveExecutionRaw hMGU ((RawConstellation.ofList [cutStar a b]).disjointUnion
      (RawConstellation.ofList [binaryStar (stableRay true b) (stableRay x d)]))
      selectStable).PresentationEquivalent
      ((SiteRelocation.swap b a).relocate (flipAt (· = b)
        (RawConstellation.ofList [binaryStar (stableRay true b) (stableRay x d)]))) := by
  rw [relocate_flipAt_binary hdb hda]
  obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (RawConstellation.ofListAppend [cutStar a b]
      [binaryStar (stableRay true b) (stableRay x d)]).symm
  have h : StablePairSites false false x a b d := ⟨hab, hdb, hda.symm⟩
  obtain ⟨e₂⟩ := stablePair_execution h hMGU
  exact ⟨e₁.trans e₂⟩

end Transport

end TranscendentalSyntax.MLL
