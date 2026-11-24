import Probe.ResidualErasure

/-!
# Probe (research only, #58 C3): star deletion is not closed with a context (R2, step 2)

R1 (a) (`starDeletion_not_closed`) broke the closure of star deletion at the empty sequent. Here
the context is not empty.

**The example.** `M = [+u(X), +v(Y)]` (`posPair`), one star with two positive rays at the sites of
`u` and `v`, with distinct variables, is a member of `⊢ Xᵢ, Xⱼ` at `u` and `v` for all `i` and `j`
(`posPair_mem`): it is the generic member of that placement, a single star. `∅` is a member of
`⊢ Xᵢ^⊥` at `u` (`empty_placed_negAtom`). Cut at `Xᵢ`, at `u`:
- freezing gives a member of `⊢ Xⱼ` at `v` (`cut_closure`);
- so does ray deletion (`dropRays_cut_closure`, step 1);
- star deletion gives `∅` (`dropStarsAt_posPair`): the only star of `M ⊎ ∅` has a ray at the cut,
  and nothing links it;
- `∅` is not a member of `⊢ Xⱼ` (`not_empty_placed_atom`): a member of the basis has a star.

**Is `∅` a test of a positive atom?** Yes, at every address (`empty_tests_atom`): it is orthogonal
to both generators of the basis, each of which alone is one class, so it lies in their negation, and
hence in the negation of the basis, which is the set of tests of `Xⱼ` (`test_of_generatorsTest`).
The members of `⊢ Xᵢ^⊥` at `u` and the tests of `Xᵢ` at `u` are both the negation of the basis at
the site of `u` (by hand: the sites of `Xᵢ` at `u` are that one site), so the `∅` of the cut is
itself a test of `Xᵢ`. And since `∅` is a test of `Xⱼ`, a member of `⊢ Xⱼ` must be orthogonal to it,
and `∅` against `∅` has no star, so no class: this is `∅ ∉ ⊢ Xⱼ` read as an orthogonality. The
proof here takes the shorter route, by the shape of the members of the basis.

**Why the gluing theorem is restated.** `M`'s membership uses the gluing theorem of
`LocalisedStellar.Atoms`, whose second side must have its star. A test of a positive atom may have
none (it may be `∅`), and here both sides are tests of positive atoms. The proof never needs the
star when there is no link through it, so `gluing_universe_singleClass_of_sides` is the same theorem
without that hypothesis, with the same proof made conditional at the second side's ray. The library
statement is unchanged.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
`hMGU` appears where an execution does.
-/

namespace TranscendentalSyntax.MLL.ProbeResidual

open SourceStellar LocalisedStellar ProbeFrozenCut

/-! ## The gluing theorem, the second side possibly without its star -/

section Gluing

variable {c₁ c₂ : Bool} {ℓ₁ ℓ₂ : StableSite} {w₁ w₂ ta tb : Term signature}
  {A B : RawConstellation signature} {ra rb : Nat × Nat}

/-- **The gluing theorem, with no condition on `B`'s star**: `A ⊎ (M ⊎ B)` is in `𝒰ᵒ` at `{ℓ₁, ℓ₂}`
and has exactly one correct saturated class, when `A` and `B` are sides with special rays of the
signs opposite to `M`'s rays there, and one substitution per star solves the two link equations.
Either side may have no star. The proof of `gluing_universe_singleClass`, with the value at `B`'s
special ray used only when `B` has its star. -/
theorem gluing_universe_singleClass_of_sides (hA : Side A ℓ₁ (!c₁) ta ra)
    (hB : Side B ℓ₂ (!c₂) tb rb) (hℓ : ℓ₁ ≠ ℓ₂) (hw₁ : PlainTerm w₁) (hw₂ : PlainTerm w₂)
    {NA NB : Nat} (hNA : A.SupportBelow NA) (hNB : B.SupportBelow NB)
    {α μ β : Nat → Term signature}
    (hj : Term.subst α ta = Term.subst μ w₁ ∧ Term.subst μ w₂ = Term.subst β tb) :
    Universe (fun ℓ => ℓ = ℓ₁ ∨ ℓ = ℓ₂) (gluing A (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B) ∧
      (gluing A (twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂) B).SingleClass selectStable := by
  let M := twoRay c₁ ℓ₁ w₁ c₂ ℓ₂ w₂
  let G := gluing A M B
  have links := linkedRefs_gluing hA hB hℓ hw₁ hw₂
  have hNM : M.SupportBelow 1 := fun i hi => by
    have := RawConstellation.ofList_isSome_iff.mp hi; simp at this; omega
  have hN : G.SupportBelow _ := hNA.disjointUnion (hNM.disjointUnion hNB)
  have hone : G.AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w w' ha hb hc hd hd' => by
      rcases links a b ⟨_, _, ha, hb, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links a c ⟨_, _, ha, hc, hd'⟩ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ |
          ⟨h1', h2'⟩ <;>
        rw [h2, h2'] <;> rw [h1] at h1' <;> simp only [Prod.mk.injEq] at h1' ⊢ <;> omega
  -- the values at the four linked references
  have v10 : G.rayRef 1 0 = some (siteRay c₁ ℓ₁ w₁) := by rw [rayRef_gluing_middle]; rfl
  have v11 : G.rayRef 1 1 = some (siteRay c₂ ℓ₂ w₂) := by rw [rayRef_gluing_middle]; rfl
  have vA : (A ra.1).isSome → G.rayRef (2 * ra.1) ra.2 = some (siteRay (!c₁) ℓ₁ ta) := fun h => by
    rw [rayRef_gluing_left]; exact hA.special h
  have vB : (B rb.1).isSome → G.rayRef (4 * rb.1 + 3) rb.2 = some (siteRay (!c₂) ℓ₂ tb) :=
    fun h => by rw [rayRef_gluing_right]; exact hB.special h
  -- a ray at `B`'s special reference means that `B` has its star
  have occB : ∀ {i : Nat} (q : IndexedRay G i), (i, q.index.val) = (4 * rb.1 + 3, rb.2) →
      (B rb.1).isSome := fun q h => by
    have hq := q.rayRef_eq
    obtain ⟨rfl, hp⟩ := Prod.mk.inj h
    rw [hp, rayRef_gluing_right] at hq
    exact RawConstellation.isSome_of_rayRef hq
  have valA : ∀ {i} (q : IndexedRay G i), (i, q.index.val) = (2 * ra.1, ra.2) →
      q.value = siteRay (!c₁) ℓ₁ ta := fun q h => by
    have hq := q.rayRef_eq
    obtain ⟨rfl, hp⟩ := Prod.mk.inj h
    rw [hp, rayRef_gluing_left] at hq
    rw [hA.special (RawConstellation.isSome_of_rayRef hq)] at hq
    exact (Option.some.inj hq).symm
  have hκ : G.LinksSolvedBySubstitutions selectStable
      (fun n => if n = 1 then μ else if n % 2 = 0 then α else β) := by
    intro i j s' s'' hd
    have e1 : Term.subst α (Term.underlying (siteRay (!c₁) ℓ₁ ta)) =
        Term.subst μ (Term.underlying (siteRay c₁ ℓ₁ w₁)) := by
      rw [subst_underlying_siteRay _ _ _ hA.plain, subst_underlying_siteRay _ _ _ hw₁, hj.1]
    have e2 : Term.subst μ (Term.underlying (siteRay c₂ ℓ₂ w₂)) =
        Term.subst β (Term.underlying (siteRay (!c₂) ℓ₂ tb)) := by
      rw [subst_underlying_siteRay _ _ _ hB.plain, subst_underlying_siteRay _ _ _ hw₂, hj.2]
    have kA : (if 2 * ra.1 = 1 then μ else if 2 * ra.1 % 2 = 0 then α else β) = α := by
      simp only [show 2 * ra.1 ≠ 1 by omega, show 2 * ra.1 % 2 = 0 by omega, ↓reduceIte]
    have kB : (if 4 * rb.1 + 3 = 1 then μ else if (4 * rb.1 + 3) % 2 = 0 then α else β) = β := by
      simp only [show 4 * rb.1 + 3 ≠ 1 by omega, show ¬ (4 * rb.1 + 3) % 2 = 0 by omega,
        ↓reduceIte]
    rcases links (i, s'.index.val) (j, s''.index.val) ⟨_, _, s'.rayRef_eq, s''.rayRef_eq, hd⟩ with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [valA s' h1, value_of_rayRef s'' h2 v10]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kA]; simp only [↓reduceIte]; exact e1
    · rw [valA s'' h2, value_of_rayRef s' h1 v10]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kA]; simp only [↓reduceIte]; exact e1.symm
    · rw [value_of_rayRef s' h1 (vB (occB s' h1)), value_of_rayRef s'' h2 v11]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kB]; simp only [↓reduceIte]; exact e2.symm
    · rw [value_of_rayRef s'' h2 (vB (occB s'' h2)), value_of_rayRef s' h1 v11]
      obtain ⟨rfl, -⟩ := Prod.mk.inj h1
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      dsimp only; rw [kB]; simp only [↓reduceIte]; exact e2
  have hac : DependencyAcyclic G selectStable := by
    refine DependencyAcyclic.of_grading hone (fun n => n % 2 + n % 4 / 3) (fun i p j q h => ?_)
      (fun i p q j p' k q' h h' hl hl' => ?_) (fun i p q j p' k q' h h' hl hl' => ?_)
    · rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 <;> omega
    all_goals
      rcases links _ _ h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases links _ _ h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        simp only [Prod.mk.injEq] at h1 h2 h1' h2' <;> omega
  have dA : (A ra.1).isSome → G.LinkedRefs selectStable (1, 0) (2 * ra.1, ra.2) := fun h =>
    ⟨_, _, v10, vA h, (dual_siteRay_iff hw₁ hA.plain).mpr
      ⟨by rw [Bool.not_not], rfl, μ, α, hj.1.symm⟩⟩
  have dB : (B rb.1).isSome → G.LinkedRefs selectStable (1, 1) (4 * rb.1 + 3, rb.2) := fun h =>
    ⟨_, _, v11, vB h, (dual_siteRay_iff hw₂ hB.plain).mpr
      ⟨by rw [Bool.not_not], rfl, μ, β, hj.2⟩⟩
  have reach1 : ∀ o : G.Occurrence, G.LinkReach selectStable 1 o.val := fun o => by
    rcases isSome_gluing o.property with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hA.occ _ h2
      have ho : o.val = 2 * ra.1 := by omega
      rw [this] at h2
      obtain ⟨v, w, hv, hw, hd⟩ := dA h2
      rw [ho]
      exact .single (RawConstellation.linked_of_rayRef hv hw hd)
    · have h0 : o.val / 4 = 0 := by
        have := RawConstellation.ofList_isSome_iff.mp h2; simp at this; omega
      rw [show o.val = 1 by omega]
      exact .refl
    · have := hB.occ _ h2
      have ho : o.val = 4 * rb.1 + 3 := by omega
      rw [this] at h2
      obtain ⟨v, w, hv, hw, hd⟩ := dB h2
      rw [ho]
      exact .single (RawConstellation.linked_of_rayRef hv hw hd)
  have occ1 : (G 1).isSome := by
    change ((A.disjointUnion (M.disjointUnion B)) 1).isSome = true
    unfold RawConstellation.disjointUnion; rfl
  refine ⟨⟨⟨⟨_, hN⟩, hone, hone.finiteClasses_of_linksSolvedBySubstitutions hN hκ hac⟩,
    fun n p x hx => ?_⟩, (hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ hac).mpr
      ⟨⟨⟨1, occ1⟩⟩, fun o o' => (reach1 o).symm.trans (reach1 o')⟩⟩
  rcases rayRef_gluing hx with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
  · exact (hA.loc _ _ _ hx).mono fun _ h => .inl h
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
    · exact .inl ⟨c₁, ℓ₁, w₁, .inl rfl, hw₁, rfl⟩
    · exact .inl ⟨c₂, ℓ₂, w₂, .inr rfl, hw₂, rfl⟩
  · exact (hB.loc _ _ _ hx).mono fun _ h => .inr h

end Gluing

/-! ## The member `[+u(X), +v(Y)]` of `⊢ Xᵢ, Xⱼ` -/

section Member

variable {u v : SequentVertex}

/-- **`[+u(X), +v(Y)]`**: one star with two positive rays at the sites of `u` and `v`, with the
distinct variables `X = x₀` and `Y = x₁`. -/
abbrev posPair (u v : SequentVertex) : RawConstellation signature :=
  twoRay true (.address u) X true (.address v) (.var 1)

/-- **Apart addresses are distinct.** -/
theorem ne_of_placedApart {C D : Formula} (hap : PlacedApart [(C, u), (D, v)]) : u ≠ v :=
  fun e => hap.head (D, v) List.mem_cons_self _ (below_self u) (by rw [e]; exact below_self v)

/-- **The sites of `u` and `v` are those of the placement `[(Xᵢ, u), (Xⱼ, v)]`.** -/
theorem placedSites_posPair {i j : Nat} :
    ∀ ℓ, (ℓ = StableSite.address u ∨ ℓ = .address v) →
      placedSites [(.atom i, u), (.atom j, v)] ℓ :=
  fun _ h => h.elim (fun h => ⟨_, List.mem_cons_self, h⟩)
    (fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)

/-- **`[+u(X), +v(Y)]` is a member of `⊢ Xᵢ, Xⱼ`**, at any apart `u` and `v`, for all `i` and `j`:
every test is `a ⊎ (b ⊎ ∅)` with `a` a test of `Xᵢ` at `u` and `b` one of `Xⱼ` at `v`, each a side
with no star or one negative special ray, and the two payloads `X` and `Y` share no variable, so
the two links are solved separately. -/
theorem posPair_mem {i j : Nat} (hap : PlacedApart [(.atom i, u), (.atom j, v)]) :
    placed [(.atom i, u), (.atom j, v)] (posPair u v) := by
  have hne : StableSite.address u ≠ .address v := fun e =>
    ne_of_placedApart hap (StableSite.address.inj e)
  have hN : (posPair u v).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn
    simp at this
    omega
  refine ⟨⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy => ?_) hN,
    fun k p x hx => ?_⟩, ?_⟩
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx <;>
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
    all_goals
      exact twoRay_not_dual (c₁ := true) (c₂ := true) hne plainTerm_X (.var 1)
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
    · exact .inl ⟨_, _, _, placedSites_posPair _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, placedSites_posPair _ (.inr rfl), .var 1, rfl⟩
  · rintro _ ⟨a, _, ha, ⟨b, _, hb, rfl, rfl⟩, rfl⟩
    obtain ⟨ta, ra, hA, -⟩ := test_side ha
    obtain ⟨tb, rb, hB, -⟩ := test_side hb
    have hg := gluing_universe_singleClass_of_sides (c₁ := true) (c₂ := true) (w₁ := X)
      (w₂ := .var 1) (α := Term.var) (μ := fun n => if n = 0 then ta else tb) (β := Term.var)
      hA hB hne plainTerm_X (.var 1) ha.1.1.1.choose_spec hb.1.1.1.choose_spec
      ⟨by rw [Term.subst_var]; rfl, by rw [Term.subst_var]; rfl⟩
    exact (show Orthogonal (fun ℓ => ℓ = .address u ∨ ℓ = .address v) a
      ((posPair u v).disjointUnion b) from hg).of_equiv (axiomEquiv a b (posPair u v)).symm
        placedSites_posPair

/-- **Its two rays never link**, both positive. -/
theorem posPair_unlinked (huv : u ≠ v) {B : Bool → Nat → Prop}
    (hB : ∀ p f, B p f → selectStable p f) : DependencyEdge (posPair u v) B → False := fun d => by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hd := Dual.mono hB d.dual
  obtain ⟨-, hl⟩ := twoRay_rayRef d.left.rayRef_eq
  obtain ⟨-, hr⟩ := twoRay_rayRef d.right.rayRef_eq
  exact twoRay_not_dual (c₁ := true) (c₂ := true) hne plainTerm_X (.var 1)
    (hl.elim (fun h => .inl h.2) (fun h => .inr h.2))
    (hr.elim (fun h => .inl h.2) (fun h => .inr h.2)) hd

end Member

/-! ## `∅` against a positive atom -/

section Empty

/-- **`∅` is a test of every positive atom**: it is orthogonal to both generators of the basis, so
it lies in the negation of the basis. -/
theorem empty_tests_atom (j : Nat) (v : SequentVertex) :
    tests (.atom j) v (emptyConstellation signature) :=
  test_of_generatorsTest empty_generatorsTest

/-- **`∅` is not a member of `⊢ Xⱼ`**: a member of the basis has a star. -/
theorem not_empty_placed_atom (j : Nat) (v : SequentVertex) :
    ¬ placed [(.atom j, v)] (emptyConstellation signature) := fun h => by
  rw [BlockFacts.placed_singleton] at h
  obtain ⟨-, r, -, hne, -⟩ := member_side_basis (i := j) (ℓ := .address v) h
  exact absurd hne (by simp [emptyConstellation])

end Empty

/-! ## The cut at `Xᵢ` with `∅` -/

section Cut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {u v : SequentVertex}

open TreeExecution (siteColours freeze contracted)

/-- **A star of a presentation with a ray at the cut has, renamed, one in every equivalent
presentation**, at the corresponding occurrence. -/
theorem selectedRay_of_equiv {R R' : RawConstellation signature} (e : R.PresentationEquiv R')
    {S : Bool → Nat → Prop}
    (h : ∀ k, (R' k).isSome → ∃ p x, R'.rayRef k p = some x ∧ HasSelectedColour S x) :
    ∀ k, (R k).isSome → ∃ p x, R.rayRef k p = some x ∧ HasSelectedColour S x := by
  intro k hk
  let o' := e.occurrence.forward ⟨k, hk⟩
  obtain ⟨p, x, hx, hsel⟩ := h o'.val o'.property
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  have hocc : (e.symm.occurrence.forward r.occurrence).val = k := by
    have h1 : r.occurrence = o' := Subtype.ext rfl
    rw [h1]
    exact congrArg Subtype.val (e.occurrence.leftInv ⟨k, hk⟩)
  have key : ∃ p x, R.rayRef (e.symm.occurrence.forward r.occurrence).val p = some x ∧
      HasSelectedColour S x :=
    ⟨_, _, (e.symm.ray r).rayRef_eq, by
      rw [RawConstellation.PresentationEquiv.ray_value, hasSelectedColour_rename]
      exact hsel⟩
  rw [hocc] at key
  exact key

/-- **Deleting the stars with a ray at the cut leaves nothing when every star has one.** -/
theorem dropStarsAt_eq_empty_of {L : StableSite → Prop} {R : RawConstellation signature}
    (h : ∀ k, (R k).isSome →
      ∃ p x, R.rayRef k p = some x ∧ HasSelectedColour (siteColours L) x) :
    dropStarsAt L R = emptyConstellation signature := by
  classical
  funext k
  unfold dropStarsAt keepStars
  cases hk : R k with
  | none => rfl
  | some s =>
      obtain ⟨p, x, hx, hsel⟩ := h k (by rw [hk]; rfl)
      rw [rayRef_of_some hk] at hx
      split at hx
      · rename_i hp
        obtain rfl := Option.some.inj hx
        simp only
        rw [ite_eq_right (fun h => h ⟨p, hp⟩ hsel)]
        rfl
      · cases hx

/-- **The contraction of `M ⊎ ∅` at the sites of `Xᵢ` is `M`**: there is no link. -/
theorem contracted_posPair_empty (huv : u ≠ v) (L : StableSite → Prop) :
    (contracted hMGU ((posPair u v).disjointUnion (emptyConstellation signature))
      (siteColours L)).PresentationEquivalent (posPair u v) := by
  obtain ⟨e₁⟩ := FrozenCutCoherence.contracted_equivalent hMGU (B := siteColours L)
    ⟨RawConstellation.disjointUnion_empty_right (posPair u v)⟩
  obtain ⟨e₂⟩ := FrozenCutCoherence.contracted_of_unlinked hMGU (B := siteColours L)
    (posPair_unlinked huv (TreeExecution.siteColours_le L))
  exact ⟨e₁.trans e₂⟩

/-- **Star deletion gives `∅`**: the only star of the contraction has its ray at `u`. -/
theorem dropStarsAt_posPair (huv : u ≠ v) (i : Nat) :
    policyCut hMGU dropStarsAt (formulaSites (.atom i) u) (posPair u v)
      (emptyConstellation signature) = emptyConstellation signature := by
  obtain ⟨e⟩ := contracted_posPair_empty hMGU huv (formulaSites (.atom i) u)
  refine dropStarsAt_eq_empty_of (selectedRay_of_equiv e fun k hk => ?_)
  have hk0 : k = 0 := by
    have := RawConstellation.ofList_isSome_iff.mp hk
    simp at this
    omega
  subst hk0
  exact ⟨0, _, rfl, (TreeExecution.hasSelectedColour_siteRay plainTerm_X).mpr
    (formulaSites_atom_address i u)⟩

/-- **R2 step 2: star deletion is not closed with a nonempty context.** At apart `u` and `v`,
`M = [+u(X), +v(Y)]` is a member of `⊢ Xᵢ, Xⱼ` and `∅` one of `⊢ Xᵢ^⊥` at `u`. Cut at `Xᵢ`, at `u`,
freezing and ray deletion give members of `⊢ Xⱼ` at `v`; star deletion gives `∅`, which is not a
member of `⊢ Xⱼ`, because `∅` is a test of `Xⱼ`. -/
theorem starDeletion_not_closed_context {i j : Nat}
    (hap : PlacedApart [(.atom i, u), (.atom j, v)]) :
    placed [(.atom i, u), (.atom j, v)] (posPair u v) ∧
      placed [(.negAtom i, u)] (emptyConstellation signature) ∧
      placed [(.atom j, v)] (policyCut hMGU freeze (formulaSites (.atom i) u) (posPair u v)
        (emptyConstellation signature)) ∧
      placed [(.atom j, v)] (policyCut hMGU dropRaysAt (formulaSites (.atom i) u) (posPair u v)
        (emptyConstellation signature)) ∧
      policyCut hMGU dropStarsAt (formulaSites (.atom i) u) (posPair u v)
          (emptyConstellation signature) = emptyConstellation signature ∧
      tests (.atom j) v (emptyConstellation signature) ∧
      ¬ placed [(.atom j, v)] (policyCut hMGU dropStarsAt (formulaSites (.atom i) u)
        (posPair u v) (emptyConstellation signature)) := by
  have huv := ne_of_placedApart hap
  have hΦ := posPair_mem hap
  have hΨ : placed [((Formula.atom i).dual, u)] (emptyConstellation signature) :=
    empty_placed_negAtom i u
  have hapΨ : PlacedApart [((Formula.atom i).dual, u)] := List.pairwise_singleton _ _
  have hapΓΔ : PlacedApart ([(Formula.atom j, v)] ++ []) := List.pairwise_singleton _ _
  have hdrop := dropStarsAt_posPair hMGU huv i
  refine ⟨hΦ, empty_placed_negAtom i u,
    cut_closure hMGU (Γ := [(.atom j, v)]) (Δ := []) hap hapΨ hapΓΔ hΦ hΨ,
    dropRays_cut_closure hMGU (Γ := [(.atom j, v)]) (Δ := []) hap hapΨ hapΓΔ hΦ hΨ,
    hdrop, empty_tests_atom j v, ?_⟩
  rw [hdrop]
  exact not_empty_placed_atom j v

/-- **The same at the roots**: `⊢ Xᵢ, Xⱼ` as a sequent, with `Xᵢ` at the root `0` and `Xⱼ` at the
root `1`. -/
theorem starDeletion_not_closed_sequent (i j : Nat) :
    sequent [.atom i, .atom j] (posPair (0, []) (1, [])) ∧
      ¬ placed [(.atom j, (1, []))] (policyCut hMGU dropStarsAt (formulaSites (.atom i) (0, []))
        (posPair (0, []) (1, [])) (emptyConstellation signature)) ∧
      placed [(.atom j, (1, []))] (policyCut hMGU freeze (formulaSites (.atom i) (0, []))
        (posPair (0, []) (1, [])) (emptyConstellation signature)) := by
  have hap : PlacedApart [(.atom i, ((0, []) : SequentVertex)), (.atom j, (1, []))] :=
    ProbeMultiplicative.placedApart_pair (FrozenCutRelocation.apart_of_index (by decide))
  obtain ⟨h₁, -, h₃, -, -, -, h₇⟩ := starDeletion_not_closed_context hMGU hap
  exact ⟨h₁, h₇, h₃⟩

end Cut

end TranscendentalSyntax.MLL.ProbeResidual
