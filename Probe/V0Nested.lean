import Probe.V0Tree

/-!
# Probe (experiment only, #58 C3): the nested identity sequent in `𝒰ᵒ`

For `Γ = ⊢ (X₀ ⊗ X₁) ⅋ X₂, (X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥` and its typed identity linking
`[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)] ⊎ [+u₂(X), −v₂(X)]`, `osequent Γ typedN` holds in the
reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`): the vehicle is one class with
**every** admissible compound test (`nested_osequent`).

The route:
1. **A vehicle/test frame** (`VSide`, `PreTest`, `gl_links`, `gl_partner`, `gl_glue`): a union
   `V ⊎ T` where `V` has one ray per site, of a fixed sign `σ ℓ`, and `T` has at most one ray of the
   opposite sign per site, not unifying with its own rays of sign `σ ℓ`. Its links are exactly
   `V`'s ray at `ℓ` with `T`'s opposite ray at `ℓ`; at most one partner per ray; with a rank as in
   `ProbeV0Tree.acyclic_of_tree` and a per-star solution, one class.
2. **Members of `⟦(X₀ ⊗ X₁) ⅋ X₂⟧`** (`mm_mem`): two-star constellations
   `[+ℓp(wp), +u₂(w₂)] ⊎ [+ℓs(ws)]` with `{ℓp, ℓs} = {u₀, u₁}`.
3. **Shape of a test `A` of `(X₀ ⊗ X₁) ⅋ X₂`** (`left_shape`): a main star holding the one `−u₀(t₀)`
   and the one `−u₁(t₁)`, jointly solvable against `(0·Y, 1·Y)`; possibly a second star holding
   the one `−u₂(t₂)`, with `t₂ ~ 2·Y`; nothing else.
4. **Shape of a test `B` of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`** (`right_shape`): every star holds `+v₀` or
   `+v₁` (never both); `+v₂` exists and shares a star with one of them; and every star has one
   substitution matching its rays against `[−v₀(0·g₀), −v₁(1·g₁)] ⊎ [−v₂(q₂)]` for ground `g₀`,
   `g₁` and any `q₂ ~ 2·Y` (`right_solution`).
5. **The gluing** (`nested_glue`): `A`'s main star made ground; `B`'s stars solved against the
   ground values and against `A`'s second star's payload `t₂` (transported to `v₂`).
6. **Question 3** (`U3_noClass`, `B3_not_test`, `A3_test`): the typed vehicle with
   `A₃ = [−u₀(0·(0·X)), −u₁(1·X)] ⊎ [−u₂(2·(1·X))]` and `B₃ = [+v₀(0·X), +v₂(2·X)] ⊎ [+v₁(1·X)]`
   has no class although each wire alone is consistent; `A₃` is a test, `B₃` is not, and
   `right_shape` is what excludes it. The negative lemma is `ExecutionLinkPaths`'
   `LinkPath.not_singleClass`.

Counting classes, the library's ray-injective execution, stable sites, `𝒰ᵒ` (selected rays with
plain payloads plus uncoloured padding: narrower than ES2022's objective fragment after Def 2.2).
A reconstruction (#58's label 6), not ES2022 Def 6.1 or Thm 6.14 as printed.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Nested

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples

/-! ## The vehicle/test frame -/

section Frame

variable {V T : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **The vehicle side**: every ray is `σℓ ℓ(w)` at a site of `S` with plain `w`, one ray per
site. -/
structure VSide (V : RawConstellation signature) (S : StableSite → Prop) (σ : StableSite → Bool) :
    Prop where
  isRay : ∀ {k p : Nat} {x : Term signature}, V.rayRef k p = some x →
    ∃ ℓ w, S ℓ ∧ PlainTerm w ∧ x = ray (σ ℓ) ℓ w
  uniq : ∀ {ℓ : StableSite} {k p k' p' : Nat} {w w' : Term signature},
    V.rayRef k p = some (ray (σ ℓ) ℓ w) → V.rayRef k' p' = some (ray (σ ℓ) ℓ w') →
      (k, p) = (k', p')

/-- **The test side**: located at `S`; at most one ray of sign `!σℓ` at each `ℓ`; it does not
unify with the side's own rays of sign `σℓ` at `ℓ`. -/
structure PreTest (T : RawConstellation signature) (S : StableSite → Prop) (σ : StableSite → Bool) :
    Prop where
  loc : OLocated S T
  uniq : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t t' : Term signature},
    T.rayRef k p = some (ray (!σ ℓ) ℓ t) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t') →
      (k, p) = (k', p')
  free : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t s : Term signature},
    T.rayRef k p = some (ray (!σ ℓ) ℓ t) → T.rayRef k' p' = some (ray (σ ℓ) ℓ s) → ¬ Unif t s

/-- `V ⊎ T`: `V`'s stars at even indices, `T`'s at odd ones. -/
abbrev Gl (V T : RawConstellation signature) : RawConstellation signature := V.disjointUnion T

theorem gl_ref {n p : Nat} {x : Term signature} (h : (Gl V T).rayRef n p = some x) :
    (n % 2 = 0 ∧ V.rayRef (n / 2) p = some x) ∨ (n % 2 = 1 ∧ T.rayRef (n / 2) p = some x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h; exact .inl ⟨hn, h⟩
  · simp only [hn, ↓reduceIte] at h; exact .inr ⟨by omega, h⟩

theorem gl_refV (k p : Nat) : (Gl V T).rayRef (2 * k) p = V.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]

theorem gl_refT (k p : Nat) : (Gl V T).rayRef (2 * k + 1) p = T.rayRef k p := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  rfl

theorem gl_occ {n : Nat} (h : ((Gl V T) n).isSome) :
    (n % 2 = 0 ∧ (V (n / 2)).isSome) ∨ (n % 2 = 1 ∧ (T (n / 2)).isSome) := by
  change ((V.disjointUnion T) n).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h; exact .inl ⟨hn, h⟩
  · simp only [hn, ↓reduceIte] at h; exact .inr ⟨by omega, h⟩

theorem gl_occV {k : Nat} (h : (V k).isSome) : ((Gl V T) (2 * k)).isSome := by
  change ((V.disjointUnion T) (2 * k)).isSome = true
  unfold RawConstellation.disjointUnion
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]
  exact h

theorem gl_occT {k : Nat} (h : (T k).isSome) : ((Gl V T) (2 * k + 1)).isSome := by
  change ((V.disjointUnion T) (2 * k + 1)).isSome = true
  unfold RawConstellation.disjointUnion
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  exact h

theorem gl_loc (hV : VSide V S σ) (hT : PreTest T S σ) : OLocated S (Gl V T) := fun n p x hx => by
  rcases gl_ref hx with ⟨-, hx⟩ | ⟨-, hx⟩
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hV.isRay hx
    exact .inl ⟨_, _, _, hℓ, hw, rfl⟩
  · exact hT.loc _ _ _ hx

/-- **The links of `V ⊎ T`**, vehicle end first. -/
def VT (V T : RawConstellation signature) (σ : StableSite → Bool) (a b : Nat × Nat) : Prop :=
  ∃ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
    V.rayRef k p = some (ray (σ ℓ) ℓ w) ∧ T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) ∧ Unif w t ∧
      a = (2 * k, p) ∧ b = (2 * k' + 1, p')

theorem dual_sn {b : Bool} {ℓ : StableSite} {w t : Term signature} (hw : PlainTerm w)
    (ht : PlainTerm t) (hu : Unif w t) : Dual selectStable (ray b ℓ w) (ray (!b) ℓ t) :=
  (dual_ray_iff hw ht).mpr ⟨(Bool.not_not b).symm, rfl, hu⟩

theorem dual_ns {b : Bool} {ℓ : StableSite} {w t : Term signature} (hw : PlainTerm w)
    (ht : PlainTerm t) (hu : Unif t w) : Dual selectStable (ray (!b) ℓ t) (ray b ℓ w) :=
  (dual_ray_iff ht hw).mpr ⟨rfl, rfl, hu⟩

theorem vray_plain (hV : VSide V S σ) {k p : Nat} {b : Bool} {ℓ : StableSite} {w : Term signature}
    (h : V.rayRef k p = some (ray b ℓ w)) : PlainTerm w ∧ S ℓ ∧ b = σ ℓ := by
  obtain ⟨ℓ', w', hℓ, hw, e⟩ := hV.isRay h
  obtain ⟨rfl, rfl, rfl⟩ := ray_inj e
  exact ⟨hw, hℓ, rfl⟩

theorem gl_links (hV : VSide V S σ) (hT : PreTest T S σ) {a b : Nat × Nat}
    (h : (Gl V T).LinkedRefs selectStable a b) : VT V T σ a b ∨ VT V T σ b a := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  have hloc := gl_loc hV hT
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, hu⟩ := dual_obj (hloc _ _ _ hx) (hloc _ _ _ hy) hd
  rcases gl_ref hx with ⟨ha, hx'⟩ | ⟨ha, hx'⟩ <;> rcases gl_ref hy with ⟨hb, hy'⟩ | ⟨hb, hy'⟩
  · obtain ⟨-, -, e1⟩ := vray_plain hV hx'
    obtain ⟨-, -, e2⟩ := vray_plain hV hy'
    exact absurd (e1.trans e2.symm) (bool_ne_not c)
  · obtain ⟨-, -, rfl⟩ := vray_plain hV hx'
    exact .inl ⟨ℓ, _, _, _, _, t, s, hx', hy', hu, Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩
  · obtain ⟨-, -, e⟩ := vray_plain hV hy'
    have hc : c = !σ ℓ := by rw [← e, Bool.not_not]
    subst hc
    rw [Bool.not_not] at hy'
    exact .inr ⟨ℓ, _, _, _, _, s, t, hy', hx', hu.symm, Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩
  · by_cases hc : c = σ ℓ
    · subst hc
      exact absurd hu.symm (hT.free hy' hx')
    · have hc' : c = !σ ℓ := by cases c <;> cases h : σ ℓ <;> simp_all
      subst hc'
      rw [Bool.not_not] at hy'
      exact absurd hu (hT.free hx' hy')

theorem vt_dual (hV : VSide V S σ) (hT : PreTest T S σ) {ℓ : StableSite} {k p k' p' : Nat}
    {w t : Term signature} (hv : V.rayRef k p = some (ray (σ ℓ) ℓ w))
    (ht : T.rayRef k' p' = some (ray (!σ ℓ) ℓ t)) (hu : Unif w t) :
    Dual selectStable (ray (σ ℓ) ℓ w) (ray (!σ ℓ) ℓ t) :=
  dual_sn (vray_plain hV hv).1 (loc_ray hT.loc ht).1 hu

/-- A link of `V ⊎ T`, as a star link. -/
theorem gl_link (hV : VSide V S σ) (hT : PreTest T S σ) {ℓ : StableSite} {k p k' p' : Nat}
    {w t : Term signature} (hv : V.rayRef k p = some (ray (σ ℓ) ℓ w))
    (ht : T.rayRef k' p' = some (ray (!σ ℓ) ℓ t)) (hu : Unif w t) :
    (Gl V T).Linked selectStable (2 * k) (2 * k' + 1) :=
  RawConstellation.linked_of_rayRef (a := (2 * k, p)) (b := (2 * k' + 1, p'))
    ((gl_refV k p).trans hv) ((gl_refT k' p').trans ht) (vt_dual hV hT hv ht hu)

theorem gl_link' (hV : VSide V S σ) (hT : PreTest T S σ) {ℓ : StableSite} {k p k' p' : Nat}
    {w t : Term signature} (hv : V.rayRef k p = some (ray (σ ℓ) ℓ w))
    (ht : T.rayRef k' p' = some (ray (!σ ℓ) ℓ t)) (hu : Unif w t) :
    (Gl V T).Linked selectStable (2 * k' + 1) (2 * k) :=
  RawConstellation.linked_of_rayRef (a := (2 * k' + 1, p')) (b := (2 * k, p))
    ((gl_refT k' p').trans ht) ((gl_refV k p).trans hv) (vt_dual hV hT hv ht hu).symm

theorem vt_parity {a b : Nat × Nat} (h : VT V T σ a b) : a.1 % 2 = 0 ∧ b.1 % 2 = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl, rfl⟩ := h
  exact ⟨by simp only; omega, by simp only; omega⟩

/-- **At most one partner** in `V ⊎ T`. -/
theorem gl_partner (hV : VSide V S σ) (hT : PreTest T S σ) :
    (Gl V T).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_refs.mpr fun a b c v w w' ha hb hc hd hd' => by
    rcases gl_links hV hT ⟨_, _, ha, hb, hd⟩ with H | H <;>
      rcases gl_links hV hT ⟨_, _, ha, hc, hd'⟩ with H' | H'
    · obtain ⟨ℓ, k, p, k', p', w₁, t₁, h1, h2, -, rfl, rfl⟩ := H
      obtain ⟨ℓ', k₂, p₂, k'', p'', w₂, t₂, h3, h4, -, e, rfl⟩ := H'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      obtain rfl : k₂ = k := by omega
      rw [h1] at h3
      obtain ⟨-, rfl, -⟩ := ray_inj (Option.some.inj h3)
      have := hT.uniq h2 h4
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨by omega, this.2⟩
    · have := (vt_parity H).1; have := (vt_parity H').2; omega
    · have := (vt_parity H).2; have := (vt_parity H').1; omega
    · obtain ⟨ℓ, k, p, k', p', w₁, t₁, h1, h2, -, rfl, rfl⟩ := H
      obtain ⟨ℓ', k₂, p₂, k'', p'', w₂, t₂, h3, h4, -, rfl, e⟩ := H'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, rfl⟩ := e
      obtain rfl : k'' = k' := by omega
      rw [h2] at h4
      obtain ⟨-, rfl, -⟩ := ray_inj (Option.some.inj h4)
      have := hV.uniq h1 h3
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨by omega, this.2⟩

/-- **What generic vehicle rays force on the test side.** If `V` has, at every site of `S`, a ray
whose payload unifies with everything, at most one partner per ray makes `T` a `PreTest`. -/
theorem preTest_of (hV : VSide V S σ)
    (hcov : ∀ ℓ, S ℓ → ∃ k p w, V.rayRef k p = some (ray (σ ℓ) ℓ w) ∧ ∀ t, Unif w t)
    (hloc : OLocated S T) (hone : (Gl V T).AtMostOnePartner selectStable) : PreTest T S σ := by
  have refs := RawConstellation.atMostOnePartner_iff_refs.mp hone
  refine ⟨hloc, fun {ℓ k p k' p' t t'} h h' => ?_, fun {ℓ k p k' p' t s} h h' hu => ?_⟩
  · obtain ⟨ht, hℓ⟩ := loc_ray hloc h
    obtain ⟨ht', -⟩ := loc_ray hloc h'
    obtain ⟨g, q, w, hg, hw⟩ := hcov ℓ hℓ
    have pw := (vray_plain hV hg).1
    have e := refs (2 * g, q) (2 * k + 1, p) (2 * k' + 1, p') _ _ _ ((gl_refV g q).trans hg)
      ((gl_refT k p).trans h) ((gl_refT k' p').trans h') (dual_sn pw ht (hw t))
      (dual_sn pw ht' (hw t'))
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · obtain ⟨ht, hℓ⟩ := loc_ray hloc h
    obtain ⟨hs, -⟩ := loc_ray hloc h'
    obtain ⟨g, q, w, hg, hw⟩ := hcov ℓ hℓ
    have pw := (vray_plain hV hg).1
    have d1 : Dual selectStable (ray (!σ ℓ) ℓ t) (ray (σ ℓ) ℓ w) := dual_ns pw ht (hw t).symm
    have d2 : Dual selectStable (ray (!σ ℓ) ℓ t) (ray (σ ℓ) ℓ s) := dual_ns hs ht hu
    have e := refs (2 * k + 1, p) (2 * g, q) (2 * k' + 1, p') _ _ _ ((gl_refT k p).trans h)
      ((gl_refV g q).trans hg) ((gl_refT k' p').trans h') d1 d2
    simp only [Prod.mk.injEq] at e
    omega

/-- **Payload-level solutions solve the links.** -/
theorem gl_solved (hV : VSide V S σ) (hT : PreTest T S σ) (κ : Nat → Nat → Term signature)
    (hκ : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      V.rayRef k p = some (ray (σ ℓ) ℓ w) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) → Unif w t →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t) :
    LinksSolvedByS (Gl V T) selectStable κ := by
  intro i j r r' hd
  rcases gl_links hV hT (a := (i, r.index.val)) (b := (j, r'.index.val))
      ⟨_, _, r.rayRef_eq, r'.rayRef_eq, hd⟩ with H | H
  · obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, hu, e1, e2⟩ := H
    rw [val_of r e1 ((gl_refV k p).trans h1), val_of r' e2 ((gl_refT k' p').trans h2)]
    obtain ⟨rfl, -⟩ := Prod.mk.inj e1
    obtain ⟨rfl, -⟩ := Prod.mk.inj e2
    rw [subst_underlying_ray _ _ _ (vray_plain hV h1).1,
      subst_underlying_ray _ _ _ (loc_ray hT.loc h2).1, hκ ℓ k p k' p' w t h1 h2 hu]
  · obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, hu, e1, e2⟩ := H
    rw [val_of r e2 ((gl_refT k' p').trans h2), val_of r' e1 ((gl_refV k p).trans h1)]
    obtain ⟨rfl, -⟩ := Prod.mk.inj e1
    obtain ⟨rfl, -⟩ := Prod.mk.inj e2
    rw [subst_underlying_ray _ _ _ (vray_plain hV h1).1,
      subst_underlying_ray _ _ _ (loc_ray hT.loc h2).1, hκ ℓ k p k' p' w t h1 h2 hu]

/-- **The frame's gluing theorem**: a rank changing by one along every link with one parent link
per star (`acyclic_of_tree`), a payload-level solution, and a root reaching every star give
`𝒰ᵒ` and exactly one class. -/
theorem gl_glue (hV : VSide V S σ) (hT : PreTest T S σ) {N : Nat}
    (hN : (Gl V T).SupportBelow N) (ρ : Nat → Nat)
    (hstep : ∀ a b, VT V T σ a b → ρ b.1 = ρ a.1 + 1 ∨ ρ a.1 = ρ b.1 + 1)
    (hdown : ∀ i p q b c, (VT V T σ (i, p) b ∨ VT V T σ b (i, p)) →
      (VT V T σ (i, q) c ∨ VT V T σ c (i, q)) → ρ b.1 < ρ i → ρ c.1 < ρ i → p = q)
    (κ : Nat → Nat → Term signature)
    (hκ : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      V.rayRef k p = some (ray (σ ℓ) ℓ w) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) → Unif w t →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t)
    {o : Nat} (ho : ((Gl V T) o).isSome)
    (hreach : ∀ o' : (Gl V T).Occurrence, (Gl V T).LinkReach selectStable o o'.val) :
    OU S (Gl V T) ∧ (Gl V T).SingleClass selectStable := by
  have hone : (Gl V T).AtMostOnePartner selectStable := gl_partner hV hT
  have hac : DependencyAcyclic (Gl V T) selectStable :=
    acyclic_of_tree (ρ := ρ) hone
      (fun i p j q h => (gl_links hV hT h).elim (fun H => hstep _ _ H)
        (fun H => (hstep _ _ H).symm))
      (fun i p q j p' k q' h h' hl hl' =>
        hdown i p q (j, p') (k, q') (gl_links hV hT h) (gl_links hV hT h') hl hl')
  obtain ⟨hsc, hfin⟩ := tree_singleClass hN hone (gl_solved hV hT κ hκ) hac ho hreach
  exact ⟨⟨⟨⟨_, hN⟩, hone, hfin⟩, gl_loc hV hT⟩, hsc⟩

/-- **Connectivity from one class**, given any payload-level solution of the links. -/
theorem gl_reach (hV : VSide V S σ) (hT : PreTest T S σ) {N : Nat}
    (hN : (Gl V T).SupportBelow N) (hsc : (Gl V T).SingleClass selectStable)
    (κ : Nat → Nat → Term signature)
    (hκ : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      V.rayRef k p = some (ray (σ ℓ) ℓ w) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) → Unif w t →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t) :
    ∀ o o' : (Gl V T).Occurrence, (Gl V T).LinkReach selectStable o.val o'.val :=
  allReach hN (Φ := Gl V T) (gl_partner hV hT) (gl_solved hV hT κ hκ) hsc

/-- **Acyclicity from one class**, as above. -/
theorem gl_acyclic (hV : VSide V S σ) (hT : PreTest T S σ) {N : Nat}
    (hN : (Gl V T).SupportBelow N) (hsc : (Gl V T).SingleClass selectStable)
    (κ : Nat → Nat → Term signature)
    (hκ : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      V.rayRef k p = some (ray (σ ℓ) ℓ w) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) → Unif w t →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t) :
    DependencyAcyclic (Gl V T) selectStable :=
  acyclic_of_singleClassS hN (Φ := Gl V T) (gl_partner hV hT) (gl_solved hV hT κ hκ) hsc

/-- **A set of stars closed under the links of `V ⊎ T`** contains every star its members reach. -/
theorem gl_closed (hV : VSide V S σ) (hT : PreTest T S σ) (P : Nat → Prop)
    (hP : ∀ a b, VT V T σ a b → (P a.1 ↔ P b.1)) {o o' : Nat}
    (h : (Gl V T).LinkReach selectStable o o') (ho : P o) : P o' :=
  reach_closed P (fun a b hab ha => (gl_links hV hT hab).elim (fun H => (hP a b H).mp ha)
    (fun H => (hP b a H).mpr ha)) h ho

/-- **Two links between the same two stars close a cycle.** -/
theorem no_double {Φ : RawConstellation signature} (hac : DependencyAcyclic Φ selectStable)
    {i j p q p' q' : Nat} {x y x' y' : Term signature}
    (hx : Φ.rayRef i p = some x) (hy : Φ.rayRef j p' = some y) (hd : Dual selectStable x y)
    (hx' : Φ.rayRef i q = some x') (hy' : Φ.rayRef j q' = some y')
    (hd' : Dual selectStable x' y') (hpq : p ≠ q) : False := by
  obtain ⟨r1, i1, v1⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨r2, i2, v2⟩ := RawConstellation.exists_ray_of_rayRef hy
  obtain ⟨r3, i3, v3⟩ := RawConstellation.exists_ray_of_rayRef hx'
  obtain ⟨r4, i4, v4⟩ := RawConstellation.exists_ray_of_rayRef hy'
  let e1 : DependencyEdge Φ selectStable := ⟨i, j, r1, r2, by rw [v1, v2]; exact hd⟩
  let e2 : DependencyEdge Φ selectStable := ⟨i, j, r3, r4, by rw [v3, v4]; exact hd'⟩
  let t : DependencyDart Φ selectStable := ⟨e1, false⟩
  let u : DependencyDart Φ selectStable := ⟨e2, true⟩
  have w : DependencyWalk t u := .cons rfl (fun hrev => by
    have := hrev.2.2.2
    change r3.index.val = r1.index.val at this
    omega) (.single u)
  exact hac t u w rfl

theorem vt_left {i p : Nat} {b : Nat × Nat} (h : VT V T σ (i, p) b) :
    i % 2 = 0 ∧ ∃ (ℓ : StableSite) (w t : Term signature) (k' p' : Nat),
      V.rayRef (i / 2) p = some (ray (σ ℓ) ℓ w) ∧ T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) ∧
        b = (2 * k' + 1, p') := by
  obtain ⟨ℓ, k, p₁, k', p', w, t, h1, h2, -, e, rfl⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨by omega, ℓ, w, t, k', p', by rw [show 2 * k / 2 = k by omega]; exact h1, h2, rfl⟩

theorem vt_right {i p : Nat} {b : Nat × Nat} (h : VT V T σ b (i, p)) :
    i % 2 = 1 ∧ ∃ (ℓ : StableSite) (w t : Term signature) (k p₁ : Nat),
      V.rayRef k p₁ = some (ray (σ ℓ) ℓ w) ∧ T.rayRef (i / 2) p = some (ray (!σ ℓ) ℓ t) ∧
        b = (2 * k, p₁) := by
  obtain ⟨ℓ, k, p₁, k', p', w, t, h1, h2, -, rfl, e⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨by omega, ℓ, w, t, k, p₁, h1, by rw [show (2 * k' + 1) / 2 = k' by omega]; exact h2, rfl⟩

/-- **Two test sides on disjoint sites make one.** -/
theorem PreTest.union {A B : RawConstellation signature} {S₁ S₂ : StableSite → Prop}
    (hA : PreTest A S₁ σ) (hB : PreTest B S₂ σ) (hdis : ∀ ℓ, S₁ ℓ → S₂ ℓ → False)
    (hS : ∀ ℓ, S₁ ℓ ∨ S₂ ℓ → S ℓ) : PreTest (A.disjointUnion B) S σ := by
  refine ⟨fun n p x hx => ?_, fun {ℓ k p k' p' t t'} h h' => ?_,
    fun {ℓ k p k' p' t s} h h' => ?_⟩
  · rcases gl_ref (V := A) (T := B) hx with ⟨-, hx⟩ | ⟨-, hx⟩
    · exact (hA.loc _ _ _ hx).mono fun ℓ h => hS ℓ (.inl h)
    · exact (hB.loc _ _ _ hx).mono fun ℓ h => hS ℓ (.inr h)
  · rcases gl_ref (V := A) (T := B) h with ⟨hk, h⟩ | ⟨hk, h⟩ <;>
      rcases gl_ref (V := A) (T := B) h' with ⟨hk', h'⟩ | ⟨hk', h'⟩
    · have := hA.uniq h h'; simp only [Prod.mk.injEq] at this ⊢; exact ⟨by omega, this.2⟩
    · exact (hdis _ (loc_ray hA.loc h).2 (loc_ray hB.loc h').2).elim
    · exact (hdis _ (loc_ray hA.loc h').2 (loc_ray hB.loc h).2).elim
    · have := hB.uniq h h'; simp only [Prod.mk.injEq] at this ⊢; exact ⟨by omega, this.2⟩
  · rcases gl_ref (V := A) (T := B) h with ⟨hk, h⟩ | ⟨hk, h⟩ <;>
      rcases gl_ref (V := A) (T := B) h' with ⟨hk', h'⟩ | ⟨hk', h'⟩
    · exact hA.free h h'
    · exact (hdis _ (loc_ray hA.loc h).2 (loc_ray hB.loc h').2).elim
    · exact (hdis _ (loc_ray hA.loc h').2 (loc_ray hB.loc h).2).elim
    · exact hB.free h h'

end Frame

/-! ## The sequent and its sites -/

section Sites

/-- `X₀ ⊗ X₁` sits at `(0, l)`, `X₀^⊥ ⅋ X₁^⊥` at `(1, l)`. -/
abbrev wL : SequentVertex := child r₀ .left
abbrev wR : SequentVertex := child r₁ .left
/-- The leaves `u₀ = (0, ll)`, `u₁ = (0, lr)`, `u₂ = (0, r)` and `v₀`, `v₁`, `v₂` likewise. -/
abbrev u0 : StableSite := .address (child wL .left)
abbrev u1 : StableSite := .address (child wL .right)
abbrev u2 : StableSite := .address (child r₀ .right)
abbrev v0 : StableSite := .address (child wR .left)
abbrev v1 : StableSite := .address (child wR .right)
abbrev v2 : StableSite := .address (child r₁ .right)

/-- `(X₀ ⊗ X₁) ⅋ X₂` and `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`. -/
abbrev FL : Formula := .par (.tensor (.atom 0) (.atom 1)) (.atom 2)
abbrev FR : Formula := .tensor (.par (.negAtom 0) (.negAtom 1)) (.negAtom 2)
/-- **The nested identity sequent** `⊢ (X₀ ⊗ X₁) ⅋ X₂, (X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`. -/
abbrev Γn : List Formula := [FL, FR]

abbrev SA : StableSite → Prop := formulaSites FL r₀
abbrev SB : StableSite → Prop := formulaSites FR r₁

theorem sa_of {ℓ : StableSite} (h : ℓ = u0 ∨ ℓ = u1 ∨ ℓ = u2) : SA ℓ := by
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

theorem sa_iff {ℓ : StableSite} (h : SA ℓ) : ℓ = u0 ∨ ℓ = u1 ∨ ℓ = u2 := by
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem sb_of {ℓ : StableSite} (h : ℓ = v0 ∨ ℓ = v1 ∨ ℓ = v2) : SB ℓ := by
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

theorem sb_iff {ℓ : StableSite} (h : SB ℓ) : ℓ = v0 ∨ ℓ = v1 ∨ ℓ = v2 := by
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

theorem sa_sb {ℓ : StableSite} (h : SA ℓ) (h' : SB ℓ) : False := by
  rcases sa_iff h with rfl | rfl | rfl <;> rcases sb_iff h' with h' | h' | h' <;>
    exact absurd h' (by decide)

/-- **Tests of `X₀ ⊗ X₁` at `(0, l)`** (`ProbeV0Tree.tensor_test_shape`, moved one level down). -/
theorem tensor_shapeL {A : RawConstellation signature}
    (h : oitests (.tensor (.atom 0) (.atom 1)) wL A) :
    ∃ k p₀ p₁ t₀ t₁, TSide A u0 u1 k p₀ p₁ t₀ t₁ ∧
      ∃ α β₀ β₁ : Nat → Term signature, Term.subst α t₀ = Term.subst β₀ (dot (idxTerm 0) X) ∧
        Term.subst α t₁ = Term.subst β₁ (dot (idxTerm 1) X) := by
  have orth : ∀ {w₀ w₁ : Term signature}, (w₀ = X ∨ w₀ = dot (idxTerm 0) X) →
      (w₁ = X ∨ w₁ = dot (idxTerm 1) X) →
      OOneAt (formulaSites (.tensor (.atom 0) (.atom 1)) wL) (posPair u0 u1 w₀ w₁) A := by
    intro w₀ w₁ h₀ h₁
    have p₀ : PlainTerm w₀ := by rcases h₀ with rfl | rfl; exact plainTerm_X; exact plainTerm_idxX 0
    have p₁ : PlainTerm w₁ := by rcases h₁ with rfl | rfl; exact plainTerm_X; exact plainTerm_idxX 1
    refine h.2 _ (mem_biorthO ((posPair_OU p₀ p₁).of_equiv (fun _ h => h)
      (RawConstellation.PresentationEquiv.refl _)) ⟨_, _, gens_memO _ ?_, gens_memO _ ?_, rfl⟩)
    · rcases h₀ with rfl | rfl; exact .inl rfl; exact .inr rfl
    · rcases h₁ with rfl | rfl; exact .inl rfl; exact .inr rfl
  have hA : OLocated (L2 u0 u1) A := h.1.2.mono fun _ h => h
  have hX := orth (.inl rfl) (.inl rfl)
  obtain ⟨k, p₀, p₁, t₀, t₁, hT⟩ := tside_of hA hX.1.1.1.choose_spec hX.1.1.2.1 hX.2
  have hI := orth (.inr rfl) (.inr rfl)
  exact ⟨k, p₀, p₁, t₀, t₁, hT, tside_joint hT (plainTerm_idxX 0) (plainTerm_idxX 1)
    hI.1.1.1.choose_spec hI.1.1.2.1 hI.2⟩

theorem tside_swap {A : RawConstellation signature} {ℓ₀ ℓ₁ : StableSite} {k p₀ p₁ : Nat}
    {t₀ t₁ : Term signature} (h : TSide A ℓ₀ ℓ₁ k p₀ p₁ t₀ t₁) : TSide A ℓ₁ ℓ₀ k p₁ p₀ t₁ t₀ :=
  ⟨⟨h.loc.mono fun _ h => h.symm, h.uniq, h.free⟩, h.occ, h.ref₁, h.ref₀⟩

theorem tside_pre {A : RawConstellation signature} {ℓ₀ ℓ₁ : StableSite} {k p₀ p₁ : Nat}
    {t₀ t₁ : Term signature} (h : TSide A ℓ₀ ℓ₁ k p₀ p₁ t₀ t₁) :
    PreTest A (L2 ℓ₀ ℓ₁) (fun _ => true) :=
  ⟨h.loc, fun h1 h2 => h.uniq h1 h2, fun h1 h2 => h.free h1 h2⟩

theorem side_pre {a : RawConstellation signature} {ℓ : StableSite} {t : Term signature}
    {r : Nat × Nat} (h : Side a ℓ false t r) : PreTest a (· = ℓ) (fun _ => true) := by
  refine ⟨h.loc, fun {ℓ' k p k' p' t₁ t₂} h1 h2 => ?_, fun {ℓ' k p k' p' t₁ s} h1 h2 => ?_⟩
  · obtain ⟨-, rfl⟩ := loc_ray h.loc h1
    exact (h.uniq _ _ _ h1).trans (h.uniq _ _ _ h2).symm
  · obtain ⟨-, rfl⟩ := loc_ray h.loc h1
    obtain ⟨rk, rp⟩ := r
    have e := h.uniq _ _ _ h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hs := h.special (occ_of_rayRef h1)
    rw [hs] at h1
    obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h1)
    exact h.free _ _ _ h2

theorem side_neg {a : RawConstellation signature} {ℓ : StableSite} {t : Term signature}
    {r : Nat × Nat} (h : Side a ℓ false t r) {k p : Nat} {ℓ' : StableSite} {t' : Term signature}
    (h1 : a.rayRef k p = some (ray false ℓ' t')) : k = r.1 ∧ p = r.2 ∧ t' = t ∧ ℓ' = ℓ := by
  obtain ⟨-, rfl⟩ := loc_ray h.loc h1
  obtain ⟨rk, rp⟩ := r
  have e := h.uniq _ _ _ h1
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hs := h.special (occ_of_rayRef h1)
  rw [hs] at h1
  obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h1)
  exact ⟨rfl, rfl, rfl, rfl⟩

end Sites

theorem ρG_cases (n : Nat) : (n % 4 = 1 ∧ ρG n = 0) ∨ (n % 4 = 3 ∧ ρG n = 2) ∨
    (n % 4 ≠ 1 ∧ n % 4 ≠ 3 ∧ ρG n = 1) := by
  unfold ρG
  by_cases h1 : n % 4 = 1
  · exact .inl ⟨h1, by simp [h1]⟩
  · by_cases h3 : n % 4 = 3
    · exact .inr (.inl ⟨h3, by simp [h3]⟩)
    · exact .inr (.inr ⟨h1, h3, by simp [h1, h3]⟩)

/-! ## Members of `⟦(X₀ ⊗ X₁) ⅋ X₂⟧`: `[+ℓp(wp), +u₂(w₂)] ⊎ [+ℓs(ws)]` -/

section Members

variable {ℓp ℓs : StableSite} {wp ws w₂ : Term signature}

abbrev mm (ℓp ℓs : StableSite) (wp ws w₂ : Term signature) : RawConstellation signature :=
  (mid true ℓp wp true u2 w₂).disjointUnion (one true ℓs ws)

theorem mm_ref {k p : Nat} {x : Term signature} (h : (mm ℓp ℓs wp ws w₂).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray true ℓp wp) ∨ (k = 0 ∧ p = 1 ∧ x = ray true u2 w₂) ∨
      (k = 1 ∧ p = 0 ∧ x = ray true ℓs ws) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mid_ref h
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inr (.inr ⟨by omega, rfl, rfl⟩)

theorem mm_ref00 : (mm ℓp ℓs wp ws w₂).rayRef 0 0 = some (ray true ℓp wp) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl
theorem mm_ref01 : (mm ℓp ℓs wp ws w₂).rayRef 0 1 = some (ray true u2 w₂) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl
theorem mm_ref10 : (mm ℓp ℓs wp ws w₂).rayRef 1 0 = some (ray true ℓs ws) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl

theorem mm_occ {k : Nat} (h : ((mm ℓp ℓs wp ws w₂) k).isSome) : k = 0 ∨ k = 1 := by
  change ((mid true ℓp wp true u2 w₂).disjointUnion (one true ℓs ws) k).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega

theorem mm_support : (mm ℓp ℓs wp ws w₂).SupportBelow 2 := fun n hn => by
  rcases mm_occ hn with rfl | rfl <;> omega

theorem lpair_ne_u2 {ℓ : StableSite} (h : ℓ = u0 ∨ ℓ = u1) : ℓ ≠ u2 := by
  rcases h with rfl | rfl <;> decide

theorem mm_vside (hp : ℓp = u0 ∨ ℓp = u1) (hs : ℓs = u0 ∨ ℓs = u1) (hne : ℓp ≠ ℓs)
    (pp : PlainTerm wp) (ps : PlainTerm ws) (p2 : PlainTerm w₂) :
    VSide (mm ℓp ℓs wp ws w₂) SA (fun _ => true) := by
  have hp2 := lpair_ne_u2 hp
  have hs2 := lpair_ne_u2 hs
  refine ⟨fun {k p x} h => ?_, fun {ℓ k p k' p' w w'} h h' => ?_⟩
  · rcases mm_ref h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨_, _, sa_of (by rcases hp with h | h <;> simp [h]), pp, rfl⟩
    · exact ⟨_, _, sa_of (.inr (.inr rfl)), p2, rfl⟩
    · exact ⟨_, _, sa_of (by rcases hs with h | h <;> simp [h]), ps, rfl⟩
  · rcases mm_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases mm_ref h' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
      obtain ⟨-, h1, -⟩ := ray_inj e <;> obtain ⟨-, h2, -⟩ := ray_inj e' <;>
      first
        | rfl
        | exact absurd (h1.symm.trans h2) hp2
        | exact absurd (h1.symm.trans h2).symm hp2
        | exact absurd (h1.symm.trans h2) hs2
        | exact absurd (h1.symm.trans h2).symm hs2
        | exact absurd (h1.symm.trans h2) hne
        | exact absurd (h1.symm.trans h2).symm hne

theorem mm_OU (hp : ℓp = u0 ∨ ℓp = u1) (hs : ℓs = u0 ∨ ℓs = u1) (hne : ℓp ≠ ℓs)
    (pp : PlainTerm wp) (ps : PlainTerm ws) (p2 : PlainTerm w₂) : OU SA (mm ℓp ℓs wp ws w₂) := by
  have hV := mm_vside hp hs hne pp ps p2
  refine ⟨(noLinks_facts mm_support fun a b x y hx hy hd => ?_).1, fun k p x hx => ?_⟩
  · obtain ⟨ℓ, w, -, hw, rfl⟩ := hV.isRay hx
    obtain ⟨ℓ', w', -, hw', rfl⟩ := hV.isRay hy
    exact not_dual_same_sign hw hw' hd
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hV.isRay hx
    exact .inl ⟨_, _, _, hℓ, hw, rfl⟩

/-- **Members of `⟦(X₀ ⊗ X₁) ⅋ X₂⟧ᵒ` at `r₀`.** `[+ℓp(wp), +u₂(w₂)] ⊎ [+ℓs(ws)]`, with
`{ℓp, ℓs} = {u₀, u₁}`, is a member when `wp` uses only the variable `0` and `w₂` only `1`, every
test of `X₀ ⊗ X₁` has a joint solution against `(wp, ws)`, and `w₂` unifies with every `t ~ 2·Y`.
Against a test `ta ⊎ t₂` the union is the tree `M₂ — ta — M₁`, `M₂ — t₂` (`gl_glue`). -/
theorem mm_mem (hp : ℓp = u0 ∨ ℓp = u1) (hs : ℓs = u0 ∨ ℓs = u1) (hne : ℓp ≠ ℓs)
    (pp : PlainTerm wp) (ps : PlainTerm ws) (p2 : PlainTerm w₂)
    (dp : ∀ θ θ' : Nat → Term signature, θ 0 = θ' 0 → Term.subst θ wp = Term.subst θ' wp)
    (d2 : ∀ θ θ' : Nat → Term signature, θ 1 = θ' 1 → Term.subst θ w₂ = Term.subst θ' w₂)
    (hTa : ∀ ta, oitests (.tensor (.atom 0) (.atom 1)) wL ta →
      ∃ k qp qs tp ts, TSide ta ℓp ℓs k qp qs tp ts ∧
        ∃ α βp βs : Nat → Term signature, Term.subst α tp = Term.subst βp wp ∧
          Term.subst α ts = Term.subst βs ws)
    (h2 : ∀ t, Unif (dot (idxTerm 2) X) t → Unif w₂ t) :
    ointerp FL r₀ (mm ℓp ℓs wp ws w₂) := by
  let M := mm ℓp ℓs wp ws w₂
  have hV := mm_vside hp hs hne pp ps p2
  have hp2 := lpair_ne_u2 hp
  have hs2 := lpair_ne_u2 hs
  have core : oneg SA ((oitests (.tensor (.atom 0) (.atom 1)) wL).pretensor
      (oitests (.atom 2) (child r₀ .right))) M := by
    refine ⟨mm_OU hp hs hne pp ps p2, ?_⟩
    rintro _ ⟨ta, t2, hta, ht2, rfl⟩
    obtain ⟨k, qp, qs, tp, ts, hT, α, βp, βs, ep, es⟩ := hTa ta hta
    obtain ⟨t₂, r, hS, hu2⟩ := test_side ht2
    have hP : PreTest (ta.disjointUnion t2) SA (fun _ => true) :=
      (tside_pre hT).union (side_pre hS) (fun ℓ h h' => by
        rcases h with rfl | rfl
        · exact hp2 h'
        · exact hs2 h')
        (fun ℓ h => by
          rcases h with (rfl | rfl) | rfl
          · exact sa_of (by rcases hp with h | h <;> simp [h])
          · exact sa_of (by rcases hs with h | h <;> simp [h])
          · exact sa_of (.inr (.inr rfl)))
    have hN : (Gl M (ta.disjointUnion t2)).SupportBelow _ :=
      mm_support.disjointUnion (hta.1.1.1.choose_spec.disjointUnion ht2.1.1.1.choose_spec)
    -- the T-side rays
    have tref : ∀ {k' p' : Nat} {ℓ : StableSite} {t : Term signature},
        (ta.disjointUnion t2).rayRef k' p' = some (ray false ℓ t) →
        (k' % 2 = 0 ∧ k' / 2 = k ∧ ((ℓ = ℓp ∧ p' = qp ∧ t = tp) ∨ (ℓ = ℓs ∧ p' = qs ∧ t = ts))) ∨
          (k' % 2 = 1 ∧ k' / 2 = r.1 ∧ p' = r.2 ∧ ℓ = u2 ∧ t = t₂ ∧ (t2 r.1).isSome) := by
      intro k' p' ℓ t h
      rcases gl_ref (V := ta) (T := t2) h with ⟨hk, h⟩ | ⟨hk, h⟩
      · obtain ⟨-, hℓ⟩ := loc_ray hT.loc h
        rcases hℓ with rfl | rfl
        · obtain ⟨e1, e2, e3⟩ := (tside_neg hT).1 h
          exact .inl ⟨hk, e1, .inl ⟨rfl, e2, e3⟩⟩
        · obtain ⟨e1, e2, e3⟩ := (tside_neg hT).2 h
          exact .inl ⟨hk, e1, .inr ⟨rfl, e2, e3⟩⟩
      · obtain ⟨e1, e2, e3, e4⟩ := side_neg hS h
        exact .inr ⟨hk, e1, e2, e4, e3, by rw [← e1]; exact occ_of_rayRef h⟩
    -- the solution of `t₂`
    have ex2 : ∃ β₂ γ : Nat → Term signature, (t2 r.1).isSome →
        Term.subst β₂ w₂ = Term.subst γ t₂ := by
      by_cases hr : (t2 r.1).isSome
      · obtain ⟨a, b, e⟩ := h2 _ (hu2 hr)
        exact ⟨a, b, fun _ => e⟩
      · exact ⟨Term.var, Term.var, fun h => absurd h hr⟩
    obtain ⟨β₂, γ, e2⟩ := ex2
    let κ : Nat → Nat → Term signature := fun n =>
      if n = 0 then (fun x => if x = 0 then βp 0 else β₂ x) else if n = 2 then βs
      else if n % 4 = 1 then α else γ
    have κ0 : κ 0 = fun x => if x = 0 then βp 0 else β₂ x := rfl
    have κ2 : κ 2 = βs := rfl
    have κA : ∀ j, j % 2 = 0 → κ (2 * j + 1) = α := fun j hj => by
      simp only [κ, show 2 * j + 1 ≠ 0 by omega, show 2 * j + 1 ≠ 2 by omega,
        show (2 * j + 1) % 4 = 1 by omega, ↓reduceIte]
    have κB : ∀ j, j % 2 = 1 → κ (2 * j + 1) = γ := fun j hj => by
      simp only [κ, show 2 * j + 1 ≠ 0 by omega, show 2 * j + 1 ≠ 2 by omega,
        show ¬ (2 * j + 1) % 4 = 1 by omega, ↓reduceIte]
    have hrp : Unif wp tp := ⟨βp, α, ep.symm⟩
    have hrs : Unif ws ts := ⟨βs, α, es.symm⟩
    have hκ : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
        M.rayRef k p = some (ray ((fun _ => true) ℓ) ℓ w) →
        (ta.disjointUnion t2).rayRef k' p' = some (ray (!(fun _ => true) ℓ) ℓ t) → Unif w t →
          Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t := by
      intro ℓ k₁ p₁ k' p' w t h h' _
      rcases tref h' with ⟨hk, -, (⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩)⟩ | ⟨hk, hk', -, rfl, rfl, hocc⟩
      · rcases mm_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
          obtain ⟨-, h1, rfl⟩ := ray_inj e
        · rw [κA _ hk, ep]; exact dp _ _ (by simp only [κ0, ↓reduceIte])
        · first | exact absurd h1 hp2 | exact absurd h1.symm hp2
        · exact absurd h1 hne
      · rcases mm_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
          obtain ⟨-, h1, rfl⟩ := ray_inj e
        · exact absurd h1.symm hne
        · first | exact absurd h1 hs2 | exact absurd h1.symm hs2
        · rw [κA _ hk, es]; rfl
      · rcases mm_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
          obtain ⟨-, h1, rfl⟩ := ray_inj e
        · first | exact absurd h1 hp2 | exact absurd h1.symm hp2
        · rw [κB _ hk, ← e2 hocc]
          exact d2 _ _ (by simp only [κ0]; rfl)
        · first | exact absurd h1 hs2 | exact absurd h1.symm hs2
    -- ranks: the tensor test's star 0, the member's stars 1, `t₂`'s star 2
    have hstep : ∀ a b, VT M (ta.disjointUnion t2) (fun _ => true) a b →
        ρG b.1 = ρG a.1 + 1 ∨ ρG a.1 = ρG b.1 + 1 := by
      rintro a b ⟨ℓ, k₁, p₁, k', p', w, t, -, -, -, rfl, rfl⟩
      dsimp only
      rcases ρG_cases (2 * k₁) with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, h1', e1⟩ <;>
        rcases ρG_cases (2 * k' + 1) with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, h2', e2⟩ <;>
        rw [e1, e2] <;> omega
    have hdown : ∀ i p q b c, (VT M (ta.disjointUnion t2) (fun _ => true) (i, p) b ∨
        VT M (ta.disjointUnion t2) (fun _ => true) b (i, p)) →
        (VT M (ta.disjointUnion t2) (fun _ => true) (i, q) c ∨
          VT M (ta.disjointUnion t2) (fun _ => true) c (i, q)) →
        ρG b.1 < ρG i → ρG c.1 < ρG i → p = q := by
      intro i p q b c H H' hb hc
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi
      · -- a member's star: its down links go to the tensor test's star, at `ℓp` or `ℓs`
        have side : ∀ {p' : Nat} {b' : Nat × Nat},
            (VT M (ta.disjointUnion t2) (fun _ => true) (i, p') b' ∨
              VT M (ta.disjointUnion t2) (fun _ => true) b' (i, p')) → ρG b'.1 < ρG i → p' = 0 := by
          intro p' b' H hb
          rcases H with H | H
          · obtain ⟨-, ℓ, w, t, k', p'', h1, h2', rfl⟩ := vt_left H
            have hk : k' % 2 = 0 := by
              rcases ρG_cases i with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, h1', e1⟩ <;>
                rcases ρG_cases (2 * k' + 1) with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, h2', e2⟩ <;>
                simp only [e1, e2] at hb <;> omega
            rcases tref h2' with ⟨-, -, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ | ⟨hk', -⟩
            · rcases mm_ref h1 with ⟨-, rfl, -⟩ | ⟨-, rfl, e⟩ | ⟨-, rfl, -⟩
              · rfl
              · obtain ⟨-, f, -⟩ := ray_inj e; exact absurd f hp2
              · rfl
            · rcases mm_ref h1 with ⟨-, rfl, -⟩ | ⟨-, rfl, e⟩ | ⟨-, rfl, -⟩
              · rfl
              · obtain ⟨-, f, -⟩ := ray_inj e; exact absurd f hs2
              · rfl
            · omega
          · exact absurd (vt_right H).1 (by omega)
        rw [side H hb, side H' hc]
      · -- `t₂`'s star: one negative ray; the tensor test's star has no lower neighbour
        have side : ∀ {p' : Nat} {b' : Nat × Nat},
            (VT M (ta.disjointUnion t2) (fun _ => true) (i, p') b' ∨
              VT M (ta.disjointUnion t2) (fun _ => true) b' (i, p')) → ρG b'.1 < ρG i →
              p' = r.2 := by
          intro p' b' H hb
          rcases H with H | H
          · exact absurd (vt_left H).1 (by omega)
          · obtain ⟨-, ℓ, w, t, k₁, p₁, h1, h2', rfl⟩ := vt_right H
            rcases tref h2' with ⟨hk, -⟩ | ⟨-, -, e, -⟩
            · rcases ρG_cases i with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, h1', e1⟩ <;>
                rcases ρG_cases (2 * k₁) with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, h2', e2⟩ <;>
                simp only [e1, e2] at hb <;> omega
            · exact e
        rw [side H hb, side H' hc]
    -- the tensor test's star reaches every star
    have ho : ((Gl M (ta.disjointUnion t2)) (2 * (2 * k) + 1)).isSome :=
      gl_occT (gl_occV (V := ta) (T := t2) (occ_of_rayRef hT.ref₀))
    have lp : (Gl M (ta.disjointUnion t2)).Linked selectStable (2 * (2 * k) + 1) (2 * 0) :=
      gl_link' hV hP (k := 0) (p := 0) mm_ref00 ((gl_refV (V := ta) (T := t2) k qp).trans hT.ref₀) hrp
    have ls : (Gl M (ta.disjointUnion t2)).Linked selectStable (2 * (2 * k) + 1) (2 * 1) :=
      gl_link' hV hP (k := 1) (p := 0) mm_ref10 ((gl_refV (V := ta) (T := t2) k qs).trans hT.ref₁) hrs
    have hreach : ∀ o' : (Gl M (ta.disjointUnion t2)).Occurrence,
        (Gl M (ta.disjointUnion t2)).LinkReach selectStable (2 * (2 * k) + 1) o'.val := by
      intro o'
      rcases gl_occ o'.property with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · rcases mm_occ h2' with h | h
        · rw [show o'.val = 2 * 0 by omega]; exact .single lp
        · rw [show o'.val = 2 * 1 by omega]; exact .single ls
      · rcases gl_occ (V := ta) (T := t2) h2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · have := hT.occ _ h4
          rw [show o'.val = 2 * (2 * k) + 1 by omega]; exact .refl
        · have e := hS.occ _ h4
          have hsp := hS.special (by rw [← e]; exact h4)
          have l2 : (Gl M (ta.disjointUnion t2)).Linked selectStable (2 * 0)
              (2 * (2 * r.1 + 1) + 1) :=
            gl_link hV hP (k := 0) (p := 1) mm_ref01
              ((gl_refT (V := ta) (T := t2) r.1 r.2).trans hsp)
              (h2 _ (hu2 (by rw [← e]; exact h4)))
          rw [show o'.val = 2 * (2 * r.1 + 1) + 1 by omega]
          exact (RawConstellation.LinkReach.single lp).tail l2
    obtain ⟨hU, hsc⟩ := gl_glue hV hP hN ρG hstep hdown κ hκ ho hreach
    exact OOneAt.symm ⟨hU, hsc⟩
  exact PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) _ core

end Members

/-! ## Tests of `(X₀ ⊗ X₁) ⅋ X₂`: a main star `{−u₀, −u₁}`, possibly a star `{−u₂}` -/

section LeftShape

variable {ℓp ℓs : StableSite} {wp ws w₂ : Term signature} {A : RawConstellation signature}

theorem mm_occ0 : ((mm ℓp ℓs wp ws w₂) 0).isSome := rfl
theorem mm_occ1 : ((mm ℓp ℓs wp ws w₂) 1).isSome := rfl

theorem pair_cases (hp : ℓp = u0 ∨ ℓp = u1) (hs : ℓs = u0 ∨ ℓs = u1) (hne : ℓp ≠ ℓs)
    {ℓ : StableSite} (h : ℓ = u0 ∨ ℓ = u1) : ℓ = ℓp ∨ ℓ = ℓs := by
  rcases hp with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases h with rfl | rfl <;>
    first | exact .inl rfl | exact .inr rfl | exact absurd rfl hne

/-- **The links of a member against a test.** -/
theorem mm_vt {a b : Nat × Nat} (h : VT (mm ℓp ℓs wp ws w₂) A (fun _ => true) a b) :
    ∃ k' p' t, b = (2 * k' + 1, p') ∧
      ((a = (0, 0) ∧ A.rayRef k' p' = some (ray false ℓp t) ∧ Unif wp t) ∨
        (a = (0, 1) ∧ A.rayRef k' p' = some (ray false u2 t) ∧ Unif w₂ t) ∨
        (a = (2, 0) ∧ A.rayRef k' p' = some (ray false ℓs t) ∧ Unif ws t)) := by
  obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, hu, rfl, rfl⟩ := h
  refine ⟨k', p', t, rfl, ?_⟩
  rcases mm_ref h1 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
    obtain ⟨-, rfl, rfl⟩ := ray_inj e
  · exact .inl ⟨rfl, h2, hu⟩
  · exact .inr (.inl ⟨rfl, h2, hu⟩)
  · exact .inr (.inr ⟨rfl, h2, hu⟩)

/-- **A payload-level solution of a member's links, site by site.** -/
theorem mm_hκ (κ : Nat → Nat → Term signature)
    (Cp : ∀ k' p' t, A.rayRef k' p' = some (ray false ℓp t) → Unif wp t →
      Term.subst (κ (2 * 0)) wp = Term.subst (κ (2 * k' + 1)) t)
    (C2 : ∀ k' p' t, A.rayRef k' p' = some (ray false u2 t) → Unif w₂ t →
      Term.subst (κ (2 * 0)) w₂ = Term.subst (κ (2 * k' + 1)) t)
    (Cs : ∀ k' p' t, A.rayRef k' p' = some (ray false ℓs t) → Unif ws t →
      Term.subst (κ (2 * 1)) ws = Term.subst (κ (2 * k' + 1)) t) :
    ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      (mm ℓp ℓs wp ws w₂).rayRef k p = some (ray ((fun _ => true) ℓ) ℓ w) →
      A.rayRef k' p' = some (ray (!(fun _ => true) ℓ) ℓ t) → Unif w t →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t := by
  intro ℓ k p k' p' w t h1 h2 hu
  rcases mm_ref h1 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
    obtain ⟨-, rfl, rfl⟩ := ray_inj e
  · exact Cp k' p' t h2 hu
  · exact C2 k' p' t h2 hu
  · exact Cs k' p' t h2 hu

/-- **What a generic member `[+ℓp(X), +u₂(Y)] ⊎ [+ℓs(X)]` forces on a test `A`**: `A` is a
`PreTest`; it has a `−ℓs` ray; the star of any `−ℓs` ray also holds `−ℓp` or `−u₂`; no star holds
both `−ℓp` and `−u₂` (a cycle through the member's two-ray star); every star holds a negative
ray. -/
theorem mm_gen (hp : ℓp = u0 ∨ ℓp = u1) (hs : ℓs = u0 ∨ ℓs = u1) (hne : ℓp ≠ ℓs)
    (hA : OLocated SA A) (hO : OOneAt SA (mm ℓp ℓs X X Yv) A) :
    PreTest A SA (fun _ => true) ∧ (∃ k q t, A.rayRef k q = some (ray false ℓs t)) ∧
      (∀ k q t, A.rayRef k q = some (ray false ℓs t) →
        (∃ q' t', A.rayRef k q' = some (ray false ℓp t')) ∨
          (∃ q' t', A.rayRef k q' = some (ray false u2 t'))) ∧
      (∀ k q q' t t', A.rayRef k q = some (ray false ℓp t) →
        A.rayRef k q' = some (ray false u2 t') → False) ∧
      (∀ k, (A k).isSome → ∃ ℓ q t, A.rayRef k q = some (ray false ℓ t)) := by
  let M := mm ℓp ℓs X X Yv
  have hV : VSide M SA (fun _ => true) := mm_vside hp hs hne plainTerm_X plainTerm_X (.var 1)
  have hone : (Gl M A).AtMostOnePartner selectStable := hO.1.1.2.1
  have hN := hO.1.1.1.choose_spec
  have hsc := hO.2
  have hp2 := lpair_ne_u2 hp
  have hs2 := lpair_ne_u2 hs
  have hPre : PreTest A SA (fun _ => true) := preTest_of hV (fun ℓ hℓ => by
    rcases sa_iff hℓ with h | h | rfl
    · rcases pair_cases hp hs hne (.inl h) with rfl | rfl
      · exact ⟨0, 0, X, mm_ref00, unif_X⟩
      · exact ⟨1, 0, X, mm_ref10, unif_X⟩
    · rcases pair_cases hp hs hne (.inr h) with rfl | rfl
      · exact ⟨0, 0, X, mm_ref00, unif_X⟩
      · exact ⟨1, 0, X, mm_ref10, unif_X⟩
    · exact ⟨0, 1, Yv, mm_ref01, unif_var 1⟩) hA hone
  obtain ⟨Tp, hTp⟩ := payload_unique (Φ := A) (b := false) (ℓ := ℓp) (fun h h' => hPre.uniq h h')
  obtain ⟨Ts, hTs⟩ := payload_unique (Φ := A) (b := false) (ℓ := ℓs) (fun h h' => hPre.uniq h h')
  obtain ⟨T2, hT2⟩ := payload_unique (Φ := A) (b := false) (ℓ := u2) (fun h h' => hPre.uniq h h')
  let κ : Nat → Nat → Term signature := fun n =>
    if n = 0 then (fun x => if x = 0 then Tp else T2) else if n = 2 then (fun _ => Ts) else Term.var
  have κo : ∀ k, κ (2 * k + 1) = Term.var := fun k => by
    simp only [κ, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 1 ≠ 2 by omega, ↓reduceIte]
  have hκ := mm_hκ (A := A) (ℓp := ℓp) (ℓs := ℓs) (wp := X) (ws := X) (w₂ := Yv) κ
    (fun k' p' t h _ => by rw [κo, subst_var_self, hTp _ _ _ h]; rfl)
    (fun k' p' t h _ => by rw [κo, subst_var_self, hT2 _ _ _ h]; rfl)
    (fun k' p' t h _ => by rw [κo, subst_var_self, hTs _ _ _ h]; rfl)
  have reach := gl_reach hV hPre hN hsc κ hκ
  have acyc := gl_acyclic hV hPre hN hsc κ hκ
  have o0 : ((Gl M A) (2 * 0)).isSome := gl_occV (T := A) (mm_occ0 (ℓp := ℓp))
  have o2 : ((Gl M A) (2 * 1)).isSome := gl_occV (T := A) (mm_occ1 (ℓp := ℓp))
  -- a `−ℓs` ray exists
  have ex : ∃ k q t, A.rayRef k q = some (ray false ℓs t) := by
    refine Classical.byContradiction fun hex => ?_
    have := gl_closed hV hPre (fun n => n = 2 * 1) (fun a b H => ?_) (reach ⟨_, o2⟩ ⟨_, o0⟩) rfl
    · simp only at this; omega
    obtain ⟨k', p', t, rfl, (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h, -⟩)⟩ := mm_vt H
    · exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
    · exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
    · exact absurd ⟨_, _, _, h⟩ hex
  refine ⟨hPre, ex, fun ks qs ts hks => ?_, fun k q q' t t' h h' => ?_, fun k hk => ?_⟩
  · -- the star of `−ℓs` reaches the two-ray star only through `−ℓp` or `−u₂`
    refine Classical.byContradiction fun hno => ?_
    have nop : ∀ q' t', ¬ A.rayRef ks q' = some (ray false ℓp t') :=
      fun q' t' h => hno (.inl ⟨q', t', h⟩)
    have no2 : ∀ q' t', ¬ A.rayRef ks q' = some (ray false u2 t') :=
      fun q' t' h => hno (.inr ⟨q', t', h⟩)
    have := gl_closed hV hPre (fun n => n = 2 * 1 ∨ n = 2 * ks + 1) (fun a b H => ?_)
      (reach ⟨_, o2⟩ ⟨_, o0⟩) (.inl rfl)
    · simp only at this; omega
    obtain ⟨k', p', t, rfl, (⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩)⟩ := mm_vt H
    · refine ⟨fun h => by simp only at h; omega, fun e => ?_⟩
      simp only at e
      rcases e with e | e
      · omega
      · obtain rfl : k' = ks := by omega
        exact (nop _ _ h).elim
    · refine ⟨fun h => by simp only at h; omega, fun e => ?_⟩
      simp only at e
      rcases e with e | e
      · omega
      · obtain rfl : k' = ks := by omega
        exact (no2 _ _ h).elim
    · have e := hPre.uniq h hks
      simp only [Prod.mk.injEq] at e
      exact ⟨fun _ => .inr (by simp only; omega), fun _ => .inl rfl⟩
  · -- `−ℓp` and `−u₂` in one star close a cycle with the member's two-ray star
    have ht := (loc_ray hPre.loc h).1
    have ht' := (loc_ray hPre.loc h').1
    exact no_double acyc ((gl_refV (T := A) 0 0).trans mm_ref00) ((gl_refT (V := M) k q).trans h)
      (dual_pn plainTerm_X ht (unif_X t)) ((gl_refV (T := A) 0 1).trans mm_ref01)
      ((gl_refT (V := M) k q').trans h') (dual_pn (.var 1) ht' (unif_var 1 t')) (by decide)
  · -- every star holds a negative ray
    have := gl_closed hV hPre (fun n => n % 2 = 0 ∨
        (n % 2 = 1 ∧ ∃ ℓ q t, A.rayRef (n / 2) q = some (ray false ℓ t))) (fun a b H => ?_)
      (reach ⟨_, o0⟩ ⟨_, gl_occT (V := M) hk⟩) (.inl rfl)
    · dsimp only at this
      rcases this with h | ⟨-, h⟩
      · omega
      · rwa [show (2 * k + 1) / 2 = k by omega] at h
    obtain ⟨k', p', t, rfl, (⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩)⟩ := mm_vt H <;>
      exact ⟨fun _ => .inr ⟨by simp only; omega, _, _, _, by
        rw [show (2 * k' + 1) / 2 = k' by omega]; exact h⟩, fun _ => .inl rfl⟩

theorem subst_idxY (θ : Nat → Term signature) (i : Nat) :
    Term.subst θ (dot (idxTerm i) Yv) = dot (idxTerm i) (θ 1) := by
  rw [subst_dot, subst_idxTerm]; rfl

theorem unif_shift {i : Nat} {t : Term signature} (h : Unif (dot (idxTerm i) Yv) t) :
    Unif (dot (idxTerm i) X) t := by
  obtain ⟨a, b, e⟩ := h
  exact ⟨fun _ => a 1, b, by rw [subst_idx, ← e, subst_idxY]⟩

theorem unif_shift' {i : Nat} {t : Term signature} (h : Unif (dot (idxTerm i) X) t) :
    Unif (dot (idxTerm i) Yv) t := by
  obtain ⟨a, b, e⟩ := h
  exact ⟨fun _ => a 0, b, by rw [subst_idxY, ← e, subst_idx]⟩

/-- **The main star's joint solution**, from the member `[+u₀(0·X), +u₂(Y)] ⊎ [+u₁(1·X)]`: both
links of the main star exist (else a star is cut off, the other links being solvable one by one),
and `star_solution` at the main star gives one substitution for both. -/
theorem mm_joint (hPre : PreTest A SA (fun _ => true)) {ka q0 q1 : Nat} {t₀ t₁ : Term signature}
    (h0 : A.rayRef ka q0 = some (ray false u0 t₀)) (h1 : A.rayRef ka q1 = some (ray false u1 t₁))
    (hno2 : ∀ q t, ¬ A.rayRef ka q = some (ray false u2 t))
    (hcov : ∀ k, (A k).isSome → k = ka ∨ ∃ q t, A.rayRef k q = some (ray false u2 t))
    (hO : OOneAt SA (mm u0 u1 (dot (idxTerm 0) X) (dot (idxTerm 1) X) Yv) A) :
    ∃ α β₀ β₁ : Nat → Term signature, Term.subst α t₀ = Term.subst β₀ (dot (idxTerm 0) X) ∧
      Term.subst α t₁ = Term.subst β₁ (dot (idxTerm 1) X) := by
  let M := mm u0 u1 (dot (idxTerm 0) X) (dot (idxTerm 1) X) Yv
  have hV : VSide M SA (fun _ => true) :=
    mm_vside (.inl rfl) (.inr rfl) (by decide) (plainTerm_idxX 0) (plainTerm_idxX 1) (.var 1)
  have hone : (Gl M A).AtMostOnePartner selectStable := hO.1.1.2.1
  have hN := hO.1.1.1.choose_spec
  have hsc := hO.2
  have pt₀ := (loc_ray hPre.loc h0).1
  have pt₁ := (loc_ray hPre.loc h1).1
  obtain ⟨T2, hT2⟩ := payload_unique (Φ := A) (b := false) (ℓ := u2) (fun h h' => hPre.uniq h h')
  have u0uniq : ∀ {k q t}, A.rayRef k q = some (ray false u0 t) → k = ka ∧ q = q0 ∧ t = t₀ :=
    fun {k q t} h => by
      have e := hPre.uniq h h0
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h0] at h
      exact ⟨rfl, rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  have u1uniq : ∀ {k q t}, A.rayRef k q = some (ray false u1 t) → k = ka ∧ q = q1 ∧ t = t₁ :=
    fun {k q t} h => by
      have e := hPre.uniq h h1
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h1] at h
      exact ⟨rfl, rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  have ne2 : ∀ {k q t}, A.rayRef k q = some (ray false u2 t) → k ≠ ka := fun h e => by
    subst e; exact hno2 _ _ h
  have aux : ∀ (w t : Term signature), ∃ β α : Nat → Term signature, Unif w t →
      Term.subst β w = Term.subst α t := fun w t => by
    by_cases h : Unif w t
    · obtain ⟨β, α, e⟩ := h; exact ⟨β, α, fun _ => e⟩
    · exact ⟨Term.var, Term.var, fun h' => absurd h' h⟩
  have o0 : ((Gl M A) (2 * 0)).isSome := gl_occV (T := A) (mm_occ0 (ℓp := u0))
  have o2 : ((Gl M A) (2 * 1)).isSome := gl_occV (T := A) (mm_occ1 (ℓp := u0))
  have hu0 : Unif (dot (idxTerm 0) X) t₀ := by
    refine Classical.byContradiction fun hu => ?_
    obtain ⟨β₁, α₁, e₁⟩ := aux (dot (idxTerm 1) X) t₁
    let κ : Nat → Nat → Term signature := fun n =>
      if n = 0 then (fun x => if x = 0 then X else T2) else if n = 2 then β₁
      else if n = 2 * ka + 1 then α₁ else Term.var
    have hκ := mm_hκ (A := A) (ℓp := u0) (ℓs := u1) (wp := dot (idxTerm 0) X)
      (ws := dot (idxTerm 1) X) (w₂ := Yv) κ
      (fun k' p' t h hu' => by obtain ⟨rfl, rfl, rfl⟩ := u0uniq h; exact absurd hu' hu)
      (fun k' p' t h _ => by
        have hk := ne2 h
        simp only [κ, show 2 * k' + 1 ≠ 0 by omega, show 2 * k' + 1 ≠ 2 by omega,
          show 2 * k' + 1 ≠ 2 * ka + 1 by omega, ↓reduceIte]
        rw [subst_var_self, hT2 _ _ _ h]; rfl)
      (fun k' p' t h hu' => by
        obtain ⟨rfl, rfl, rfl⟩ := u1uniq h
        simp only [κ, show 2 * k' + 1 ≠ 0 by omega, show 2 * k' + 1 ≠ 2 by omega, ↓reduceIte]
        exact e₁ hu')
    have reach := gl_reach hV hPre hN hsc κ hκ
    have := gl_closed hV hPre (fun n => n = 2 * 1 ∨ n = 2 * ka + 1) (fun a b H => ?_)
      (reach ⟨_, o2⟩ ⟨_, o0⟩) (.inl rfl)
    · simp only at this; omega
    obtain ⟨k', p', t, rfl, (⟨rfl, h, hu'⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩)⟩ := mm_vt H
    · obtain ⟨rfl, rfl, rfl⟩ := u0uniq h; exact absurd hu' hu
    · have hk := ne2 h
      exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
    · obtain ⟨rfl, rfl, rfl⟩ := u1uniq h
      exact ⟨fun _ => .inr rfl, fun _ => .inl rfl⟩
  have hu1 : Unif (dot (idxTerm 1) X) t₁ := by
    refine Classical.byContradiction fun hu => ?_
    obtain ⟨β₀, α₀, e₀⟩ := aux (dot (idxTerm 0) X) t₀
    let κ : Nat → Nat → Term signature := fun n =>
      if n = 0 then (fun x => if x = 0 then β₀ 0 else T2)
      else if n = 2 * ka + 1 then α₀ else Term.var
    have hκ := mm_hκ (A := A) (ℓp := u0) (ℓs := u1) (wp := dot (idxTerm 0) X)
      (ws := dot (idxTerm 1) X) (w₂ := Yv) κ
      (fun k' p' t h hu' => by
        obtain ⟨rfl, rfl, rfl⟩ := u0uniq h
        simp only [κ, show 2 * k' + 1 ≠ 0 by omega, ↓reduceIte]
        rw [subst_idx, ← e₀ hu', subst_idx]; rfl)
      (fun k' p' t h _ => by
        have hk := ne2 h
        simp only [κ, show 2 * k' + 1 ≠ 0 by omega,
          show 2 * k' + 1 ≠ 2 * ka + 1 by omega, ↓reduceIte]
        rw [subst_var_self, hT2 _ _ _ h]; rfl)
      (fun k' p' t h hu' => by obtain ⟨rfl, rfl, rfl⟩ := u1uniq h; exact absurd hu' hu)
    have reach := gl_reach hV hPre hN hsc κ hκ
    have := gl_closed hV hPre (fun n => n = 2 * 1) (fun a b H => ?_)
      (reach ⟨_, o2⟩ ⟨_, o0⟩) rfl
    · simp only at this; omega
    obtain ⟨k', p', t, rfl, (⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, hu'⟩)⟩ := mm_vt H
    · exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
    · exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
    · obtain ⟨rfl, rfl, rfl⟩ := u1uniq h; exact absurd hu' hu
  -- every star reaches the main star
  have l0 := gl_link hV hPre (k := 0) (p := 0) mm_ref00 h0 hu0
  have l2 := gl_link hV hPre (k := 1) (p := 0) mm_ref10 h1 hu1
  have hreach : ∀ o' : (Gl M A).Occurrence, (Gl M A).LinkReach selectStable o'.val (2 * ka + 1) := by
    intro o'
    rcases gl_occ o'.property with ⟨e, h⟩ | ⟨e, h⟩
    · rcases mm_occ h with h | h
      · rw [show o'.val = 2 * 0 by omega]; exact .single l0
      · rw [show o'.val = 2 * 1 by omega]; exact .single l2
    · rcases hcov _ h with h' | ⟨q, t, h'⟩
      · rw [show o'.val = 2 * ka + 1 by omega]; exact .refl
      · rw [show o'.val = 2 * (o'.val / 2) + 1 by omega]
        exact (RawConstellation.LinkReach.single
          (gl_link' hV hPre (k := 0) (p := 1) mm_ref01 h' (unif_var 1 t))).tail l0
  obtain ⟨D, -⟩ := hsc
  obtain ⟨α, hα⟩ := star_solution hone D hreach
  obtain ⟨β₀, e₀⟩ := hα q0 _ (2 * 0) 0 _ ((gl_refT (V := M) ka q0).trans h0)
    ((gl_refV (T := A) 0 0).trans mm_ref00) (dual_pn (plainTerm_idxX 0) pt₀ hu0).symm
  obtain ⟨β₁, e₁⟩ := hα q1 _ (2 * 1) 0 _ ((gl_refT (V := M) ka q1).trans h1)
    ((gl_refV (T := A) 1 0).trans mm_ref10) (dual_pn (plainTerm_idxX 1) pt₁ hu1).symm
  exact ⟨α, β₀, β₁, payload_eq pt₀ (plainTerm_idxX 0) e₀, payload_eq pt₁ (plainTerm_idxX 1) e₁⟩

/-- **The second star's payload unifies with `2·Y`**, from the member
`[+u₀(X), +u₂(2·Y)] ⊎ [+u₁(X)]`: otherwise that star is cut off. -/
theorem mm_two (hPre : PreTest A SA (fun _ => true)) {ka q0 q1 : Nat} {t₀ t₁ : Term signature}
    (h0 : A.rayRef ka q0 = some (ray false u0 t₀)) (h1 : A.rayRef ka q1 = some (ray false u1 t₁))
    (hno2 : ∀ q t, ¬ A.rayRef ka q = some (ray false u2 t))
    (hO : OOneAt SA (mm u0 u1 X X (dot (idxTerm 2) Yv)) A) :
    ∀ k q t, A.rayRef k q = some (ray false u2 t) → Unif (dot (idxTerm 2) X) t := by
  intro k q t h
  let M := mm u0 u1 X X (dot (idxTerm 2) Yv)
  have hV : VSide M SA (fun _ => true) :=
    mm_vside (.inl rfl) (.inr rfl) (by decide) plainTerm_X plainTerm_X
      (plain_idx 2 (.var 1))
  have hN := hO.1.1.1.choose_spec
  have hsc := hO.2
  have u0uniq : ∀ {k q t}, A.rayRef k q = some (ray false u0 t) → k = ka ∧ t = t₀ :=
    fun {k q t} h => by
      have e := hPre.uniq h h0
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h0] at h
      exact ⟨rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  have u1uniq : ∀ {k q t}, A.rayRef k q = some (ray false u1 t) → k = ka ∧ t = t₁ :=
    fun {k q t} h => by
      have e := hPre.uniq h h1
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h1] at h
      exact ⟨rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  have u2uniq : ∀ {k' q' t'}, A.rayRef k' q' = some (ray false u2 t') → k' = k ∧ t' = t :=
    fun {k' q' t'} h' => by
      have e := hPre.uniq h' h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h] at h'
      exact ⟨rfl, (ray_inj (Option.some.inj h')).2.2.symm⟩
  have hk : k ≠ ka := fun e => by subst e; exact hno2 _ _ h
  refine unif_shift (Classical.byContradiction fun hu => ?_)
  let κ : Nat → Nat → Term signature := fun n =>
    if n = 0 then (fun x => if x = 0 then t₀ else X) else if n = 2 then (fun _ => t₁)
    else Term.var
  have κo : ∀ k, κ (2 * k + 1) = Term.var := fun k => by
    simp only [κ, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 1 ≠ 2 by omega, ↓reduceIte]
  have hκ := mm_hκ (A := A) (ℓp := u0) (ℓs := u1) (wp := X) (ws := X)
    (w₂ := dot (idxTerm 2) Yv) κ
    (fun k' p' t h _ => by obtain ⟨-, rfl⟩ := u0uniq h; rw [κo, subst_var_self]; rfl)
    (fun k' p' t h hu' => by obtain ⟨-, rfl⟩ := u2uniq h; exact absurd hu' hu)
    (fun k' p' t h _ => by obtain ⟨-, rfl⟩ := u1uniq h; rw [κo, subst_var_self]; rfl)
  have reach := gl_reach hV hPre hN hsc κ hκ
  have o0 : ((Gl M A) (2 * 0)).isSome := gl_occV (T := A) (mm_occ0 (ℓp := u0))
  have := gl_closed hV hPre (fun n => n = 2 * k + 1) (fun a b H => ?_)
    (reach ⟨_, gl_occT (V := M) (occ_of_rayRef h)⟩ ⟨_, o0⟩) rfl
  · simp only at this; omega
  obtain ⟨k', p', t', rfl, (⟨rfl, h', -⟩ | ⟨rfl, h', hu'⟩ | ⟨rfl, h', -⟩)⟩ := mm_vt H
  · obtain ⟨rfl, -⟩ := u0uniq h'
    exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
  · obtain ⟨rfl, rfl⟩ := u2uniq h'; exact absurd hu' hu
  · obtain ⟨rfl, -⟩ := u1uniq h'
    exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩


/-- **Tests of `(X₀ ⊗ X₁) ⅋ X₂` at `r₀` in `𝒰ᵒ` (necessary shape).** A test `A` is a `PreTest`;
it has a main star `ka` holding its one `−u₀(t₀)` and its one `−u₁(t₁)`, jointly solvable against
`(0·Y, 1·Y)`, and no `−u₂`; every other star holds the one `−u₂(t₂)`, with `t₂ ~ 2·Y`. From the
members `[+u₀(X), +u₂(Y)] ⊎ [+u₁(X)]`, `[+u₁(X), +u₂(Y)] ⊎ [+u₀(X)]`,
`[+u₀(0·X), +u₂(Y)] ⊎ [+u₁(1·X)]` and `[+u₀(X), +u₂(2·Y)] ⊎ [+u₁(X)]` (`mm_mem`). -/
theorem left_shape {A : RawConstellation signature} (h : oitests FL r₀ A) :
    PreTest A SA (fun _ => true) ∧ ∃ ka q0 q1 t₀ t₁,
      A.rayRef ka q0 = some (ray false u0 t₀) ∧ A.rayRef ka q1 = some (ray false u1 t₁) ∧
      (∀ q t, ¬ A.rayRef ka q = some (ray false u2 t)) ∧
      (∀ k, (A k).isSome → k = ka ∨ ∃ q t, A.rayRef k q = some (ray false u2 t)) ∧
      (∃ α β₀ β₁ : Nat → Term signature, Term.subst α t₀ = Term.subst β₀ (dot (idxTerm 0) X) ∧
        Term.subst α t₁ = Term.subst β₁ (dot (idxTerm 1) X)) ∧
      (∀ k q t, A.rayRef k q = some (ray false u2 t) → Unif (dot (idxTerm 2) X) t) := by
  have hA : OLocated SA A := h.1.2
  have dX : ∀ θ θ' : Nat → Term signature, θ 0 = θ' 0 → Term.subst θ X = Term.subst θ' X :=
    fun _ _ e => e
  have dY : ∀ θ θ' : Nat → Term signature, θ 1 = θ' 1 → Term.subst θ Yv = Term.subst θ' Yv :=
    fun _ _ e => e
  have m1 : ointerp FL r₀ (mm u0 u1 X X Yv) :=
    mm_mem (.inl rfl) (.inr rfl) (by decide) plainTerm_X plainTerm_X (.var 1) dX dY
      (fun ta hta => by
        obtain ⟨k, p₀, p₁, t₀, t₁, hT, -⟩ := tensor_shapeL hta
        exact ⟨k, p₀, p₁, t₀, t₁, hT, Term.var, fun _ => t₀, fun _ => t₁,
          by rw [subst_var_self]; rfl, by rw [subst_var_self]; rfl⟩)
      (fun t _ => unif_var 1 t)
  have m2 : ointerp FL r₀ (mm u1 u0 X X Yv) :=
    mm_mem (.inr rfl) (.inl rfl) (by decide) plainTerm_X plainTerm_X (.var 1) dX dY
      (fun ta hta => by
        obtain ⟨k, p₀, p₁, t₀, t₁, hT, -⟩ := tensor_shapeL hta
        exact ⟨k, p₁, p₀, t₁, t₀, tside_swap hT, Term.var, fun _ => t₁, fun _ => t₀,
          by rw [subst_var_self]; rfl, by rw [subst_var_self]; rfl⟩)
      (fun t _ => unif_var 1 t)
  have m3 : ointerp FL r₀ (mm u0 u1 (dot (idxTerm 0) X) (dot (idxTerm 1) X) Yv) :=
    mm_mem (.inl rfl) (.inr rfl) (by decide) (plainTerm_idxX 0) (plainTerm_idxX 1) (.var 1)
      (fun θ θ' e => by rw [subst_idx, subst_idx, e]) dY (fun ta hta => tensor_shapeL hta)
      (fun t _ => unif_var 1 t)
  have m4 : ointerp FL r₀ (mm u0 u1 X X (dot (idxTerm 2) Yv)) :=
    mm_mem (.inl rfl) (.inr rfl) (by decide) plainTerm_X plainTerm_X (plain_idx 2 (.var 1)) dX
      (fun θ θ' e => by rw [subst_idxY, subst_idxY, e])
      (fun ta hta => by
        obtain ⟨k, p₀, p₁, t₀, t₁, hT, -⟩ := tensor_shapeL hta
        exact ⟨k, p₀, p₁, t₀, t₁, hT, Term.var, fun _ => t₀, fun _ => t₁,
          by rw [subst_var_self]; rfl, by rw [subst_var_self]; rfl⟩)
      (fun t hu => unif_shift' hu)
  obtain ⟨hPre, ⟨ka, q1, t₁, h1⟩, hb, hc, hd⟩ :=
    mm_gen (.inl rfl) (.inr rfl) (by decide) hA (h.2 _ m1)
  obtain ⟨-, -, -, hc2, -⟩ := mm_gen (.inr rfl) (.inl rfl) (by decide) hA (h.2 _ m2)
  have hno2 : ∀ q t, ¬ A.rayRef ka q = some (ray false u2 t) := fun q t h2 => hc2 _ _ _ _ _ h1 h2
  obtain ⟨q0, t₀, h0⟩ : ∃ q t, A.rayRef ka q = some (ray false u0 t) := by
    rcases hb _ _ _ h1 with h | ⟨q, t, h2⟩
    · exact h
    · exact (hno2 _ _ h2).elim
  have hcov : ∀ k, (A k).isSome → k = ka ∨ ∃ q t, A.rayRef k q = some (ray false u2 t) := by
    intro k hk
    obtain ⟨ℓ, q, t, h'⟩ := hd k hk
    rcases sa_iff (loc_ray hPre.loc h').2 with rfl | rfl | rfl
    · have e := hPre.uniq h' h0; simp only [Prod.mk.injEq] at e; exact .inl e.1
    · have e := hPre.uniq h' h1; simp only [Prod.mk.injEq] at e; exact .inl e.1
    · exact .inr ⟨q, t, h'⟩
  exact ⟨hPre, ka, q0, q1, t₀, t₁, h0, h1, hno2, hcov,
    mm_joint hPre h0 h1 hno2 hcov (h.2 _ m3), mm_two hPre h0 h1 hno2 (h.2 _ m4)⟩

end LeftShape

/-! ## Tests of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`: against `[−v₀(q₀), −v₁(q₁)] ⊎ [−v₂(q₂)]` -/

section RightShape

variable {q₀ q₁ q₂ : Term signature} {B : RawConstellation signature}

/-- `[−v₀(q₀), −v₁(q₁)] ⊎ [−v₂(q₂)]`. -/
abbrev kk (q₀ q₁ q₂ : Term signature) : RawConstellation signature :=
  (mid false v0 q₀ false v1 q₁).disjointUnion (one false v2 q₂)

theorem kk_ref {k p : Nat} {x : Term signature} (h : (kk q₀ q₁ q₂).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray false v0 q₀) ∨ (k = 0 ∧ p = 1 ∧ x = ray false v1 q₁) ∨
      (k = 1 ∧ p = 0 ∧ x = ray false v2 q₂) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mid_ref h
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inr (.inr ⟨by omega, rfl, rfl⟩)

theorem kk_ref00 : (kk q₀ q₁ q₂).rayRef 0 0 = some (ray false v0 q₀) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl
theorem kk_ref01 : (kk q₀ q₁ q₂).rayRef 0 1 = some (ray false v1 q₁) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl
theorem kk_ref10 : (kk q₀ q₁ q₂).rayRef 1 0 = some (ray false v2 q₂) := by
  rw [RawConstellation.rayRef_disjointUnion]; rfl
theorem kk_occ0 : ((kk q₀ q₁ q₂) 0).isSome := rfl
theorem kk_occ1 : ((kk q₀ q₁ q₂) 1).isSome := rfl

theorem kk_occ {k : Nat} (h : ((kk q₀ q₁ q₂) k).isSome) : k = 0 ∨ k = 1 := by
  change ((mid false v0 q₀ false v1 q₁).disjointUnion (one false v2 q₂) k).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega

theorem kk_support : (kk q₀ q₁ q₂).SupportBelow 2 := fun n hn => by
  rcases kk_occ hn with rfl | rfl <;> omega

theorem kk_vside (p0 : PlainTerm q₀) (p1 : PlainTerm q₁) (p2 : PlainTerm q₂) :
    VSide (kk q₀ q₁ q₂) SB (fun _ => false) := by
  refine ⟨fun {k p x} h => ?_, fun {ℓ k p k' p' w w'} h h' => ?_⟩
  · rcases kk_ref h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨_, _, sb_of (.inl rfl), p0, rfl⟩
    · exact ⟨_, _, sb_of (.inr (.inl rfl)), p1, rfl⟩
    · exact ⟨_, _, sb_of (.inr (.inr rfl)), p2, rfl⟩
  · rcases kk_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases kk_ref h' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
      obtain ⟨-, h1, -⟩ := ray_inj e <;> obtain ⟨-, h2, -⟩ := ray_inj e' <;>
      first
        | rfl
        | exact absurd (h1.symm.trans h2) (by decide)

theorem kk_OU (p0 : PlainTerm q₀) (p1 : PlainTerm q₁) (p2 : PlainTerm q₂) :
    OU SB (kk q₀ q₁ q₂) := by
  have hV := kk_vside p0 p1 p2
  refine ⟨(noLinks_facts kk_support fun a b x y hx hy hd => ?_).1, fun k p x hx => ?_⟩
  · obtain ⟨ℓ, w, -, hw, rfl⟩ := hV.isRay hx
    obtain ⟨ℓ', w', -, hw', rfl⟩ := hV.isRay hy
    exact not_dual_same_sign hw hw' hd
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hV.isRay hx
    exact .inl ⟨_, _, _, hℓ, hw, rfl⟩

/-- **A one-star tensor test at `v₀, v₁`** (`ProbeV0Tree.vtest`, moved one level down). -/
theorem vtestR (hq₀ : PlainTerm q₀) (hq₁ : PlainTerm q₁)
    (hsol : ∀ s₀ s₁ : Term signature, PlainTerm s₀ → PlainTerm s₁ →
      (∀ t, PlainTerm t → Unif t (dot (idxTerm 0) X) → Unif t s₀) →
      (∀ t, PlainTerm t → Unif t (dot (idxTerm 1) X) → Unif t s₁) →
      ∃ α μ β : Nat → Term signature,
        Term.subst α s₀ = Term.subst μ q₀ ∧ Term.subst μ q₁ = Term.subst β s₁) :
    ointerp (.par (.negAtom 0) (.negAtom 1)) wR (mid false v0 q₀ false v1 q₁) := by
  let Q := mid false v0 q₀ false v1 q₁
  have hne : v0 ≠ v1 := by decide
  have hQOU : OU (formulaSites (.par (.negAtom 0) (.negAtom 1)) wR) Q := by
    have hN : Q.SupportBelow 1 := fun n hn => by
      have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
    refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx <;>
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hy
      all_goals
        exact mid_dual (c₁ := false) (c₂ := false) hne hq₀ hq₁
          (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx
      · exact .inl ⟨_, _, _, .inl rfl, hq₀, rfl⟩
      · exact .inl ⟨_, _, _, .inr rfl, hq₁, rfl⟩
  have core : oneg (formulaSites (.par (.negAtom 0) (.negAtom 1)) wR)
      ((oneg (addressSite (child wR .left)) (ointerp (.negAtom 0) (child wR .left))).pretensor
        (oneg (addressSite (child wR .right)) (ointerp (.negAtom 1) (child wR .right)))) Q := by
    refine ⟨hQOU, ?_⟩
    rintro _ ⟨m₀, m₁, h₀, h₁, rfl⟩
    obtain ⟨s₀, r₀', hS₀, -, hu₀⟩ := member_side h₀
    obtain ⟨s₁, r₁', hS₁, hn₁, hu₁⟩ := member_side h₁
    obtain ⟨α, μ, β, e₁, e₂⟩ := hsol s₀ s₁ hS₀.plain hS₁.plain hu₀ hu₁
    have hglue := glue_oneClass (c₁ := false) (c₂ := false) hS₀ hS₁ hn₁ hne hq₀ hq₁
      h₀.1.1.1.choose_spec h₁.1.1.1.choose_spec ⟨e₁, e₂⟩
    exact OOneAt.of_equiv (X := m₀) (Y := Q.disjointUnion m₁)
      ((RawConstellation.disjointUnion_assoc m₀ m₁ Q).trans
        ((RawConstellation.PresentationEquiv.refl m₀).disjointUnion
          (RawConstellation.disjointUnion_comm m₁ Q))).symm (fun _ h => h) hglue
  exact ⟨hQOU, fun M hM => (hM.2 Q core).symm⟩

/-- **`[−v₀(q₀), −v₁(q₁)] ⊎ [−v₂(q₂)]` is in `⟦(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥⟧ᵒ`** when its first star is
in `⟦X₀^⊥ ⅋ X₁^⊥⟧ᵒ` and `q₂ ~ 2·Y`: `A ⊆ A^⊥⊥`. -/
theorem kk_mem (p0 : PlainTerm q₀) (p1 : PlainTerm q₁) (p2 : PlainTerm q₂)
    (hp : ointerp (.par (.negAtom 0) (.negAtom 1)) wR (mid false v0 q₀ false v1 q₁))
    (hu : Unif q₂ (dot (idxTerm 2) X)) : ointerp FR r₁ (kk q₀ q₁ q₂) :=
  mem_biorthO (kk_OU p0 p1 p2) ⟨_, _, hp, negS_testO p2 hu, rfl⟩

/-- **The generic one-star test is in `⟦X₀^⊥ ⅋ X₁^⊥⟧ᵒ`.** -/
theorem vtestR_gen : ointerp (.par (.negAtom 0) (.negAtom 1)) wR (mid false v0 X false v1 Yv) :=
  vtestR plainTerm_X (.var 1) fun s₀ s₁ _ _ _ _ =>
    ⟨Term.var, fun n => if n = 0 then s₀ else s₁, Term.var,
      by rw [subst_var_self]; rfl, by rw [subst_var_self]; rfl⟩

/-- **The ground one-star test `[−v₀(0·g₀), −v₁(1·g₁)]` is in `⟦X₀^⊥ ⅋ X₁^⊥⟧ᵒ`.** -/
theorem vtestR_ground {g₀ g₁ : Term signature} (gg₀ : Ground g₀) (gg₁ : Ground g₁)
    (pg₀ : PlainTerm g₀) (pg₁ : PlainTerm g₁) :
    ointerp (.par (.negAtom 0) (.negAtom 1)) wR
      (mid false v0 (dot (idxTerm 0) g₀) false v1 (dot (idxTerm 1) g₁)) := by
  have hg : ∀ (i : Nat) {g : Term signature}, Ground g → ∀ s,
      (∀ t, PlainTerm t → Unif t (dot (idxTerm i) X) → Unif t s) → PlainTerm g →
      ∃ β, Term.subst β s = dot (idxTerm i) g := fun i g gg s hs pg => by
    obtain ⟨a, b, e⟩ := hs _ (plain_idx i pg)
      ⟨Term.var, fun _ => g, by rw [ground_idx i gg, subst_idx]⟩
    exact ⟨b, by rw [← e, ground_idx i gg]⟩
  exact vtestR (plain_idx 0 pg₀) (plain_idx 1 pg₁) fun s₀ s₁ _ _ hu₀ hu₁ => by
    obtain ⟨b₀, e₀⟩ := hg 0 gg₀ s₀ hu₀ pg₀
    obtain ⟨b₁, e₁⟩ := hg 1 gg₁ s₁ hu₁ pg₁
    exact ⟨b₀, Term.var, b₁, by rw [e₀, ground_idx 0 gg₀], by rw [e₁, ground_idx 1 gg₁]⟩

/-- **The links of `[−v₀(q₀), −v₁(q₁)] ⊎ [−v₂(q₂)]` against a test.** -/
theorem kk_vt {a b : Nat × Nat} (h : VT (kk q₀ q₁ q₂) B (fun _ => false) a b) :
    ∃ k' p' s, b = (2 * k' + 1, p') ∧
      ((a = (0, 0) ∧ B.rayRef k' p' = some (ray true v0 s) ∧ Unif q₀ s) ∨
        (a = (0, 1) ∧ B.rayRef k' p' = some (ray true v1 s) ∧ Unif q₁ s) ∨
        (a = (2, 0) ∧ B.rayRef k' p' = some (ray true v2 s) ∧ Unif q₂ s)) := by
  obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, hu, rfl, rfl⟩ := h
  refine ⟨k', p', t, rfl, ?_⟩
  rcases kk_ref h1 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
    obtain ⟨-, rfl, rfl⟩ := ray_inj e
  · exact .inl ⟨rfl, h2, hu⟩
  · exact .inr (.inl ⟨rfl, h2, hu⟩)
  · exact .inr (.inr ⟨rfl, h2, hu⟩)

theorem kk_hκ (κ : Nat → Nat → Term signature)
    (C0 : ∀ k' p' s, B.rayRef k' p' = some (ray true v0 s) → Unif q₀ s →
      Term.subst (κ (2 * 0)) q₀ = Term.subst (κ (2 * k' + 1)) s)
    (C1 : ∀ k' p' s, B.rayRef k' p' = some (ray true v1 s) → Unif q₁ s →
      Term.subst (κ (2 * 0)) q₁ = Term.subst (κ (2 * k' + 1)) s)
    (C2 : ∀ k' p' s, B.rayRef k' p' = some (ray true v2 s) → Unif q₂ s →
      Term.subst (κ (2 * 1)) q₂ = Term.subst (κ (2 * k' + 1)) s) :
    ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      (kk q₀ q₁ q₂).rayRef k p = some (ray ((fun _ => false) ℓ) ℓ w) →
      B.rayRef k' p' = some (ray (!(fun _ => false) ℓ) ℓ t) → Unif w t →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t := by
  intro ℓ k p k' p' w t h1 h2 hu
  rcases kk_ref h1 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
    obtain ⟨-, rfl, rfl⟩ := ray_inj e
  · exact C0 k' p' t h2 hu
  · exact C1 k' p' t h2 hu
  · exact C2 k' p' t h2 hu

end RightShape

/-! ## Tests of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`: the shape and the per-star solutions -/

section RightFacts

variable {B : RawConstellation signature}

/-- **What the generic `[−v₀(X), −v₁(Y)] ⊎ [−v₂(X)]` forces on a test `B`**: `B` is a `PreTest`;
it has a `+v₂` ray; that star also holds `+v₀` or `+v₁`; no star holds both `+v₀` and `+v₁`; every
star holds a positive ray. -/
theorem kk_gen (hB : OLocated SB B) (hO : OOneAt SB (kk X Yv X) B) :
    PreTest B SB (fun _ => false) ∧ (∃ k q s, B.rayRef k q = some (ray true v2 s)) ∧
      (∀ k q s, B.rayRef k q = some (ray true v2 s) →
        (∃ q' s', B.rayRef k q' = some (ray true v0 s')) ∨
          (∃ q' s', B.rayRef k q' = some (ray true v1 s'))) ∧
      (∀ k q q' s s', B.rayRef k q = some (ray true v0 s) →
        B.rayRef k q' = some (ray true v1 s') → False) ∧
      (∀ k, (B k).isSome → ∃ ℓ q s, B.rayRef k q = some (ray true ℓ s)) := by
  let K : RawConstellation signature := kk X Yv X
  have hV : VSide K SB (fun _ => false) := kk_vside plainTerm_X (.var 1) plainTerm_X
  have hone : (Gl K B).AtMostOnePartner selectStable := hO.1.1.2.1
  have hN := hO.1.1.1.choose_spec
  have hsc := hO.2
  have hPre : PreTest B SB (fun _ => false) := preTest_of hV (fun ℓ hℓ => by
    rcases sb_iff hℓ with rfl | rfl | rfl
    · exact ⟨0, 0, X, kk_ref00, unif_X⟩
    · exact ⟨0, 1, Yv, kk_ref01, unif_var 1⟩
    · exact ⟨1, 0, X, kk_ref10, unif_X⟩) hB hone
  obtain ⟨S0, hS0⟩ := payload_unique (Φ := B) (b := true) (ℓ := v0) (fun h h' => hPre.uniq h h')
  obtain ⟨S1, hS1⟩ := payload_unique (Φ := B) (b := true) (ℓ := v1) (fun h h' => hPre.uniq h h')
  obtain ⟨S2, hS2⟩ := payload_unique (Φ := B) (b := true) (ℓ := v2) (fun h h' => hPre.uniq h h')
  let κ : Nat → Nat → Term signature := fun n =>
    if n = 0 then (fun x => if x = 0 then S0 else S1) else if n = 2 then (fun _ => S2) else Term.var
  have κo : ∀ k, κ (2 * k + 1) = Term.var := fun k => by
    simp only [κ, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 1 ≠ 2 by omega, ↓reduceIte]
  have hκ := kk_hκ (B := B) (q₀ := X) (q₁ := Yv) (q₂ := X) κ
    (fun k' p' s h _ => by rw [κo, subst_var_self, hS0 _ _ _ h]; rfl)
    (fun k' p' s h _ => by rw [κo, subst_var_self, hS1 _ _ _ h]; rfl)
    (fun k' p' s h _ => by rw [κo, subst_var_self, hS2 _ _ _ h]; rfl)
  have reach := gl_reach hV hPre hN hsc κ hκ
  have acyc := gl_acyclic hV hPre hN hsc κ hκ
  have o0 : ((Gl K B) (2 * 0)).isSome := gl_occV (T := B) (kk_occ0 (q₀ := X))
  have o2 : ((Gl K B) (2 * 1)).isSome := gl_occV (T := B) (kk_occ1 (q₀ := X))
  have ex : ∃ k q s, B.rayRef k q = some (ray true v2 s) := by
    refine Classical.byContradiction fun hex => ?_
    have := gl_closed hV hPre (fun n => n = 2 * 1) (fun a b H => ?_) (reach ⟨_, o2⟩ ⟨_, o0⟩) rfl
    · simp only at this; omega
    obtain ⟨k', p', t, rfl, (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h, -⟩)⟩ := kk_vt H
    · exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
    · exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
    · exact absurd ⟨_, _, _, h⟩ hex
  refine ⟨hPre, ex, fun kb q2 s2 hkb => ?_, fun k q q' s s' h h' => ?_, fun k hk => ?_⟩
  · refine Classical.byContradiction fun hno => ?_
    have no0 : ∀ q' s', ¬ B.rayRef kb q' = some (ray true v0 s') :=
      fun q' s' h => hno (.inl ⟨q', s', h⟩)
    have no1 : ∀ q' s', ¬ B.rayRef kb q' = some (ray true v1 s') :=
      fun q' s' h => hno (.inr ⟨q', s', h⟩)
    have := gl_closed hV hPre (fun n => n = 2 * 1 ∨ n = 2 * kb + 1) (fun a b H => ?_)
      (reach ⟨_, o2⟩ ⟨_, o0⟩) (.inl rfl)
    · simp only at this; omega
    obtain ⟨k', p', t, rfl, (⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩)⟩ := kk_vt H
    · refine ⟨fun h => by simp only at h; omega, fun e => ?_⟩
      simp only at e
      rcases e with e | e
      · omega
      · obtain rfl : k' = kb := by omega
        exact (no0 _ _ h).elim
    · refine ⟨fun h => by simp only at h; omega, fun e => ?_⟩
      simp only at e
      rcases e with e | e
      · omega
      · obtain rfl : k' = kb := by omega
        exact (no1 _ _ h).elim
    · have e := hPre.uniq h hkb
      simp only [Prod.mk.injEq] at e
      exact ⟨fun _ => .inr (by simp only; omega), fun _ => .inl rfl⟩
  · have hs := (loc_ray hPre.loc h).1
    have hs' := (loc_ray hPre.loc h').1
    exact no_double acyc ((gl_refV (T := B) 0 0).trans kk_ref00) ((gl_refT (V := K) k q).trans h)
      (dual_pn hs plainTerm_X (unif_X s).symm).symm ((gl_refV (T := B) 0 1).trans kk_ref01)
      ((gl_refT (V := K) k q').trans h') (dual_pn hs' (.var 1) (unif_var 1 s').symm).symm
      (by decide)
  · have := gl_closed hV hPre (fun n => n % 2 = 0 ∨
        (n % 2 = 1 ∧ ∃ ℓ q s, B.rayRef (n / 2) q = some (ray true ℓ s))) (fun a b H => ?_)
      (reach ⟨_, o0⟩ ⟨_, gl_occT (V := K) hk⟩) (.inl rfl)
    · dsimp only at this
      rcases this with h | ⟨-, h⟩
      · omega
      · rwa [show (2 * k + 1) / 2 = k by omega] at h
    obtain ⟨k', p', t, rfl, (⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩)⟩ := kk_vt H <;>
      exact ⟨fun _ => .inr ⟨by simp only; omega, _, _, _, by
        rw [show (2 * k' + 1) / 2 = k' by omega]; exact h⟩, fun _ => .inl rfl⟩

theorem subst_ground {g : Term signature} (hg : Ground g) (θ : Nat → Term signature) :
    Term.subst θ g = g := hg θ

/-- **Each `+v₀` payload unifies with every ground `0·g₀`**, from
`[−v₀(0·g₀), −v₁(1·g₁)] ⊎ [−v₂(X)]`: otherwise its star is cut off from the test star (the
other links being solved one at a time: the test star's payloads are ground). -/
theorem kk_unif0 (hPre : PreTest B SB (fun _ => false)) {kb₂ q2 : Nat} {S2 : Term signature}
    (h2 : B.rayRef kb₂ q2 = some (ray true v2 S2))
    (split : ∀ k q q' s s', B.rayRef k q = some (ray true v0 s) →
      B.rayRef k q' = some (ray true v1 s') → False)
    {g₀ g₁ : Term signature} (gg₁ : Ground g₁) (pg₀ : PlainTerm g₀)
    (pg₁ : PlainTerm g₁)
    (hO : OOneAt SB (kk (dot (idxTerm 0) g₀) (dot (idxTerm 1) g₁) X) B) :
    ∀ k q s, B.rayRef k q = some (ray true v0 s) → Unif (dot (idxTerm 0) g₀) s := by
  intro k₀ q₀' s₀ h₀
  refine Classical.byContradiction fun hu => ?_
  let K := kk (dot (idxTerm 0) g₀) (dot (idxTerm 1) g₁) X
  have hV : VSide K SB (fun _ => false) := kk_vside (plain_idx 0 pg₀) (plain_idx 1 pg₁) plainTerm_X
  have hN := hO.1.1.1.choose_spec
  have hsc := hO.2
  obtain ⟨S1, hS1⟩ := payload_unique (Φ := B) (b := true) (ℓ := v1) (fun h h' => hPre.uniq h h')
  have ex1 : ∃ a b : Nat → Term signature, Unif (dot (idxTerm 1) g₁) S1 →
      Term.subst a (dot (idxTerm 1) g₁) = Term.subst b S1 := by
    by_cases h : Unif (dot (idxTerm 1) g₁) S1
    · obtain ⟨a, b, e⟩ := h; exact ⟨a, b, fun _ => e⟩
    · exact ⟨Term.var, Term.var, fun h' => absurd h' h⟩
  obtain ⟨a₁, b₁, e₁⟩ := ex1
  have u0uniq : ∀ {k q s}, B.rayRef k q = some (ray true v0 s) → k = k₀ ∧ s = s₀ :=
    fun {k q s} h => by
      have e := hPre.uniq h h₀
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h₀] at h
      exact ⟨rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  have u2uniq : ∀ {k q s}, B.rayRef k q = some (ray true v2 s) → k = kb₂ ∧ s = S2 :=
    fun {k q s} h => by
      have e := hPre.uniq h h2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h2] at h
      exact ⟨rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  open Classical in
  let κB : Nat → Nat → Term signature := fun k =>
    if (∃ q s, B.rayRef k q = some (ray true v1 s)) then b₁ else Term.var
  let κ : Nat → Nat → Term signature := fun n =>
    if n = 0 then Term.var else if n = 2 then (fun _ => Term.subst (κB kb₂) S2) else κB (n / 2)
  have κo : ∀ k, κ (2 * k + 1) = κB k := fun k => by
    simp only [κ, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 1 ≠ 2 by omega,
      show (2 * k + 1) / 2 = k by omega, ↓reduceIte]
  have hκ := kk_hκ (B := B) (q₀ := dot (idxTerm 0) g₀) (q₁ := dot (idxTerm 1) g₁) (q₂ := X) κ
    (fun k' p' s h hu' => by obtain ⟨rfl, rfl⟩ := u0uniq h; exact absurd hu' hu)
    (fun k' p' s h hu' => by
      have hk : κB k' = b₁ := by
        have hc : ∃ q s, B.rayRef k' q = some (ray true v1 s) := ⟨p', s, h⟩
        simp only [κB, hc, ↓reduceIte]
      rw [κo, hk, hS1 _ _ _ h, ← e₁ (by rw [← hS1 _ _ _ h]; exact hu'),
        ground_idx 1 gg₁, ground_idx 1 gg₁])
    (fun k' p' s h _ => by
      obtain ⟨rfl, rfl⟩ := u2uniq h
      rw [κo]; rfl)
  have reach := gl_reach hV hPre hN hsc κ hκ
  have o0 : ((Gl K B) (2 * 0)).isSome := gl_occV (T := B) (kk_occ0 (q₀ := dot (idxTerm 0) g₀))
  have := gl_closed hV hPre (fun n => n = 2 * k₀ + 1 ∨ (n = 2 * 1 ∧ kb₂ = k₀)) (fun a b H => ?_)
    (reach ⟨_, gl_occT (V := K) (occ_of_rayRef h₀)⟩ ⟨_, o0⟩) (.inl rfl)
  · simp only at this; omega
  obtain ⟨k', p', t, rfl, (⟨rfl, h, hu'⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, -⟩)⟩ := kk_vt H
  · obtain ⟨rfl, rfl⟩ := u0uniq h; exact absurd hu' hu
  · have hk : k' ≠ k₀ := fun e => by subst e; exact split _ _ _ _ _ h₀ h
    exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
  · obtain ⟨rfl, rfl⟩ := u2uniq h
    exact ⟨fun h => by simp only at h; rcases h with h | ⟨-, h⟩ <;> omega,
      fun h => by simp only at h; rcases h with h | ⟨-, h⟩ <;> omega⟩

/-- **Each `+v₁` payload unifies with every ground `1·g₁`** (as `kk_unif0`). -/
theorem kk_unif1 (hPre : PreTest B SB (fun _ => false)) {kb₂ q2 : Nat} {S2 : Term signature}
    (h2 : B.rayRef kb₂ q2 = some (ray true v2 S2))
    (split : ∀ k q q' s s', B.rayRef k q = some (ray true v0 s) →
      B.rayRef k q' = some (ray true v1 s') → False)
    {g₀ g₁ : Term signature} (gg₀ : Ground g₀) (pg₀ : PlainTerm g₀)
    (pg₁ : PlainTerm g₁)
    (hO : OOneAt SB (kk (dot (idxTerm 0) g₀) (dot (idxTerm 1) g₁) X) B) :
    ∀ k q s, B.rayRef k q = some (ray true v1 s) → Unif (dot (idxTerm 1) g₁) s := by
  intro k₁ q₁' s₁ h₁
  refine Classical.byContradiction fun hu => ?_
  let K := kk (dot (idxTerm 0) g₀) (dot (idxTerm 1) g₁) X
  have hV : VSide K SB (fun _ => false) := kk_vside (plain_idx 0 pg₀) (plain_idx 1 pg₁) plainTerm_X
  have hN := hO.1.1.1.choose_spec
  have hsc := hO.2
  obtain ⟨S0, hS0⟩ := payload_unique (Φ := B) (b := true) (ℓ := v0) (fun h h' => hPre.uniq h h')
  have ex0 : ∃ a b : Nat → Term signature, Unif (dot (idxTerm 0) g₀) S0 →
      Term.subst a (dot (idxTerm 0) g₀) = Term.subst b S0 := by
    by_cases h : Unif (dot (idxTerm 0) g₀) S0
    · obtain ⟨a, b, e⟩ := h; exact ⟨a, b, fun _ => e⟩
    · exact ⟨Term.var, Term.var, fun h' => absurd h' h⟩
  obtain ⟨a₀, b₀, e₀⟩ := ex0
  have u1uniq : ∀ {k q s}, B.rayRef k q = some (ray true v1 s) → k = k₁ ∧ s = s₁ :=
    fun {k q s} h => by
      have e := hPre.uniq h h₁
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h₁] at h
      exact ⟨rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  have u2uniq : ∀ {k q s}, B.rayRef k q = some (ray true v2 s) → k = kb₂ ∧ s = S2 :=
    fun {k q s} h => by
      have e := hPre.uniq h h2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h2] at h
      exact ⟨rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  open Classical in
  let κB : Nat → Nat → Term signature := fun k =>
    if (∃ q s, B.rayRef k q = some (ray true v0 s)) then b₀ else Term.var
  let κ : Nat → Nat → Term signature := fun n =>
    if n = 0 then Term.var else if n = 2 then (fun _ => Term.subst (κB kb₂) S2) else κB (n / 2)
  have κo : ∀ k, κ (2 * k + 1) = κB k := fun k => by
    simp only [κ, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 1 ≠ 2 by omega,
      show (2 * k + 1) / 2 = k by omega, ↓reduceIte]
  have hκ := kk_hκ (B := B) (q₀ := dot (idxTerm 0) g₀) (q₁ := dot (idxTerm 1) g₁) (q₂ := X) κ
    (fun k' p' s h hu' => by
      have hk : κB k' = b₀ := by
        have hc : ∃ q s, B.rayRef k' q = some (ray true v0 s) := ⟨p', s, h⟩
        simp only [κB, hc, ↓reduceIte]
      rw [κo, hk, hS0 _ _ _ h, ← e₀ (by rw [← hS0 _ _ _ h]; exact hu'),
        ground_idx 0 gg₀, ground_idx 0 gg₀])
    (fun k' p' s h hu' => by obtain ⟨rfl, rfl⟩ := u1uniq h; exact absurd hu' hu)
    (fun k' p' s h _ => by
      obtain ⟨rfl, rfl⟩ := u2uniq h
      rw [κo]; rfl)
  have reach := gl_reach hV hPre hN hsc κ hκ
  have o0 : ((Gl K B) (2 * 0)).isSome := gl_occV (T := B) (kk_occ0 (q₀ := dot (idxTerm 0) g₀))
  have := gl_closed hV hPre (fun n => n = 2 * k₁ + 1 ∨ (n = 2 * 1 ∧ kb₂ = k₁)) (fun a b H => ?_)
    (reach ⟨_, gl_occT (V := K) (occ_of_rayRef h₁)⟩ ⟨_, o0⟩) (.inl rfl)
  · simp only at this; omega
  obtain ⟨k', p', t, rfl, (⟨rfl, h, -⟩ | ⟨rfl, h, hu'⟩ | ⟨rfl, h, -⟩)⟩ := kk_vt H
  · have hk : k' ≠ k₁ := fun e => by subst e; exact split _ _ _ _ _ h h₁
    exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
  · obtain ⟨rfl, rfl⟩ := u1uniq h; exact absurd hu' hu
  · obtain ⟨rfl, rfl⟩ := u2uniq h
    exact ⟨fun h => by simp only at h; rcases h with h | ⟨-, h⟩ <;> omega,
      fun h => by simp only at h; rcases h with h | ⟨-, h⟩ <;> omega⟩


/-- **One substitution per star of a test of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`**, from
`[−v₀(0·g₀), −v₁(1·g₁)] ⊎ [−v₂(q₂)]` (`g₀`, `g₁` ground, `q₂ ~ 2·Y`): every link exists, so every
star reaches the given star, and `star_solution` there matches its `+v₀`, `+v₁` rays to `0·g₀`,
`1·g₁` and its `+v₂` ray to an instance of `q₂`. -/
theorem kk_ground (hPre : PreTest B SB (fun _ => false))
    (split : ∀ k q q' s s', B.rayRef k q = some (ray true v0 s) →
      B.rayRef k q' = some (ray true v1 s') → False)
    (cov : ∀ k, (B k).isSome → (∃ q s, B.rayRef k q = some (ray true v0 s)) ∨
      (∃ q s, B.rayRef k q = some (ray true v1 s)))
    {kb₂ q2 : Nat} {S2 : Term signature} (h2 : B.rayRef kb₂ q2 = some (ray true v2 S2))
    {g₀ g₁ q₂ : Term signature} (gg₀ : Ground g₀) (gg₁ : Ground g₁) (pg₀ : PlainTerm g₀)
    (pg₁ : PlainTerm g₁) (pq : PlainTerm q₂)
    (un0 : ∀ k q s, B.rayRef k q = some (ray true v0 s) → Unif (dot (idxTerm 0) g₀) s)
    (un1 : ∀ k q s, B.rayRef k q = some (ray true v1 s) → Unif (dot (idxTerm 1) g₁) s)
    (hO : OOneAt SB (kk (dot (idxTerm 0) g₀) (dot (idxTerm 1) g₁) q₂) B) :
    ∀ kb, (B kb).isSome → ∃ β γ : Nat → Term signature,
      (∀ q s, B.rayRef kb q = some (ray true v0 s) → Term.subst β s = dot (idxTerm 0) g₀) ∧
      (∀ q s, B.rayRef kb q = some (ray true v1 s) → Term.subst β s = dot (idxTerm 1) g₁) ∧
      (∀ q s, B.rayRef kb q = some (ray true v2 s) → Term.subst β s = Term.subst γ q₂) := by
  let K := kk (dot (idxTerm 0) g₀) (dot (idxTerm 1) g₁) q₂
  have hV : VSide K SB (fun _ => false) := kk_vside (plain_idx 0 pg₀) (plain_idx 1 pg₁) pq
  have hone : (Gl K B).AtMostOnePartner selectStable := hO.1.1.2.1
  have hN := hO.1.1.1.choose_spec
  have hsc := hO.2
  have pS2 := (loc_ray hPre.loc h2).1
  have u2uniq : ∀ {k q s}, B.rayRef k q = some (ray true v2 s) → k = kb₂ ∧ q = q2 ∧ s = S2 :=
    fun {k q s} h => by
      have e := hPre.uniq h h2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h2] at h
      exact ⟨rfl, rfl, (ray_inj (Option.some.inj h)).2.2.symm⟩
  have o0 : ((Gl K B) (2 * 0)).isSome := gl_occV (T := B) (kk_occ0 (q₀ := dot (idxTerm 0) g₀))
  have o2 : ((Gl K B) (2 * 1)).isSome := gl_occV (T := B) (kk_occ1 (q₀ := dot (idxTerm 0) g₀))
  -- the `v₂` link exists
  have hu2 : Unif q₂ S2 := by
    refine Classical.byContradiction fun hu => ?_
    have pick : ∀ (i : Nat) (g : Term signature) (ℓ : StableSite), Ground (dot (idxTerm i) g) →
        (∀ k q s, B.rayRef k q = some (ray true ℓ s) → Unif (dot (idxTerm i) g) s) →
        ∃ b : Nat → Term signature, ∀ k q s, B.rayRef k q = some (ray true ℓ s) →
          Term.subst b s = dot (idxTerm i) g := by
      intro i g ℓ gg hu'
      by_cases hex : ∃ k q s, B.rayRef k q = some (ray true ℓ s)
      · obtain ⟨k, q, s, h⟩ := hex
        obtain ⟨a, b, e⟩ := hu' k q s h
        refine ⟨b, fun k' q' s' h' => ?_⟩
        have e' := hPre.uniq h' h
        simp only [Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        rw [h] at h'
        obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h')
        rw [← e, gg]
      · exact ⟨Term.var, fun k q s h => absurd ⟨k, q, s, h⟩ hex⟩
    obtain ⟨b₀, e₀⟩ := pick 0 g₀ v0 (ground_idx 0 gg₀) un0
    obtain ⟨b₁, e₁⟩ := pick 1 g₁ v1 (ground_idx 1 gg₁) un1
    open Classical in
    let κB : Nat → Nat → Term signature := fun k =>
      if (∃ q s, B.rayRef k q = some (ray true v0 s)) then b₀ else b₁
    let κ : Nat → Nat → Term signature := fun n =>
      if n = 0 then Term.var else if n = 2 then Term.var else κB (n / 2)
    have κo : ∀ k, κ (2 * k + 1) = κB k := fun k => by
      simp only [κ, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 1 ≠ 2 by omega,
        show (2 * k + 1) / 2 = k by omega, ↓reduceIte]
    have hκ := kk_hκ (B := B) (q₀ := dot (idxTerm 0) g₀) (q₁ := dot (idxTerm 1) g₁) (q₂ := q₂) κ
      (fun k' p' s h _ => by
        have hk : κB k' = b₀ := by
          have hc : ∃ q s, B.rayRef k' q = some (ray true v0 s) := ⟨p', s, h⟩
          simp only [κB, hc, ↓reduceIte]
        rw [κo, hk, e₀ _ _ _ h, ground_idx 0 gg₀])
      (fun k' p' s h _ => by
        have hk : κB k' = b₁ := by
          have hc : ¬ ∃ q s, B.rayRef k' q = some (ray true v0 s) :=
            fun ⟨q, s', h'⟩ => split _ _ _ _ _ h' h
          simp only [κB, hc, ↓reduceIte]
        rw [κo, hk, e₁ _ _ _ h, ground_idx 1 gg₁])
      (fun k' p' s h hu' => by obtain ⟨rfl, rfl, rfl⟩ := u2uniq h; exact absurd hu' hu)
    have reach := gl_reach hV hPre hN hsc κ hκ
    have := gl_closed hV hPre (fun n => n = 2 * 1) (fun a b H => ?_)
      (reach ⟨_, o2⟩ ⟨_, o0⟩) rfl
    · simp only at this; omega
    obtain ⟨k', p', t, rfl, (⟨rfl, h, -⟩ | ⟨rfl, h, -⟩ | ⟨rfl, h, hu'⟩)⟩ := kk_vt H
    · exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
    · exact ⟨fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩
    · obtain ⟨rfl, rfl, rfl⟩ := u2uniq h; exact absurd hu' hu
  -- every star reaches the test star `0`
  have to0 : ∀ k, (B k).isSome → (Gl K B).Linked selectStable (2 * k + 1) (2 * 0) := by
    intro k hk
    rcases cov k hk with ⟨q, s, h⟩ | ⟨q, s, h⟩
    · exact gl_link' hV hPre (k := 0) (p := 0) kk_ref00 h (un0 _ _ _ h)
    · exact gl_link' hV hPre (k := 0) (p := 1) kk_ref01 h (un1 _ _ _ h)
  have from0 : ∀ k, (B k).isSome → (Gl K B).Linked selectStable (2 * 0) (2 * k + 1) := by
    intro k hk
    rcases cov k hk with ⟨q, s, h⟩ | ⟨q, s, h⟩
    · exact gl_link hV hPre (k := 0) (p := 0) kk_ref00 h (un0 _ _ _ h)
    · exact gl_link hV hPre (k := 0) (p := 1) kk_ref01 h (un1 _ _ _ h)
  intro kb hkb
  have hreach : ∀ o' : (Gl K B).Occurrence, (Gl K B).LinkReach selectStable o'.val (2 * kb + 1) := by
    intro o'
    have r0 : (Gl K B).LinkReach selectStable o'.val (2 * 0) := by
      rcases gl_occ o'.property with ⟨e, h⟩ | ⟨e, h⟩
      · rcases kk_occ h with h | h
        · rw [show o'.val = 2 * 0 by omega]; exact .refl
        · rw [show o'.val = 2 * 1 by omega]
          exact (RawConstellation.LinkReach.single
            (gl_link hV hPre (k := 1) (p := 0) kk_ref10 h2 hu2)).tail
              (to0 _ (occ_of_rayRef h2))
      · rw [show o'.val = 2 * (o'.val / 2) + 1 by omega]
        exact .single (to0 _ h)
    exact r0.tail (from0 _ hkb)
  obtain ⟨D, -⟩ := hsc
  obtain ⟨α, hα⟩ := star_solution hone D hreach
  have ex2 : ∃ γ : Nat → Term signature, ∀ q s, B.rayRef kb q = some (ray true v2 s) →
      Term.subst α s = Term.subst γ q₂ := by
    by_cases hex : ∃ q s, B.rayRef kb q = some (ray true v2 s)
    · obtain ⟨q, s, h⟩ := hex
      have ps := (loc_ray hPre.loc h).1
      have hus : Unif q₂ s := by rw [(u2uniq h).2.2]; exact hu2
      obtain ⟨γ, e⟩ := hα q _ (2 * 1) 0 _ ((gl_refT (V := K) kb q).trans h)
        ((gl_refV (T := B) 1 0).trans kk_ref10) (dual_pn ps pq hus.symm)
      refine ⟨γ, fun q' s' h' => ?_⟩
      have e' := hPre.uniq h' h
      simp only [Prod.mk.injEq] at e'
      obtain ⟨-, rfl⟩ := e'
      rw [h] at h'
      obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h')
      exact payload_eq ps pq e
    · exact ⟨Term.var, fun q s h => absurd ⟨q, s, h⟩ hex⟩
  obtain ⟨γ, hγ⟩ := ex2
  refine ⟨α, γ, fun q s h => ?_, fun q s h => ?_, hγ⟩
  · have ps := (loc_ray hPre.loc h).1
    obtain ⟨β, e⟩ := hα q _ (2 * 0) 0 _ ((gl_refT (V := K) kb q).trans h)
      ((gl_refV (T := B) 0 0).trans kk_ref00) (dual_pn ps (plain_idx 0 pg₀) (un0 _ _ _ h).symm)
    rw [payload_eq ps (plain_idx 0 pg₀) e, ground_idx 0 gg₀]
  · have ps := (loc_ray hPre.loc h).1
    obtain ⟨β, e⟩ := hα q _ (2 * 0) 1 _ ((gl_refT (V := K) kb q).trans h)
      ((gl_refV (T := B) 0 1).trans kk_ref01) (dual_pn ps (plain_idx 1 pg₁) (un1 _ _ _ h).symm)
    rw [payload_eq ps (plain_idx 1 pg₁) e, ground_idx 1 gg₁]

/-- **Tests of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥` at `r₁` in `𝒰ᵒ` (necessary shape).** A test `B` is a
`PreTest`; it has a `+v₂` ray, in a star that also holds `+v₀` or `+v₁`; no star holds both `+v₀`
and `+v₁`; every star holds one of them; and for ground plain `g₀`, `g₁` and plain `q₂ ~ 2·Y`,
every star has one substitution sending its `+v₀`, `+v₁` payloads to `0·g₀`, `1·g₁` and its `+v₂`
payload to an instance of `q₂` (`kk_ground`). -/
theorem right_shape {B : RawConstellation signature} (h : oitests FR r₁ B) :
    PreTest B SB (fun _ => false) ∧
      (∃ kb₂ q2 S2, B.rayRef kb₂ q2 = some (ray true v2 S2)) ∧
      (∀ k q q' s s', B.rayRef k q = some (ray true v0 s) →
        B.rayRef k q' = some (ray true v1 s') → False) ∧
      (∀ k, (B k).isSome → (∃ q s, B.rayRef k q = some (ray true v0 s)) ∨
        (∃ q s, B.rayRef k q = some (ray true v1 s))) ∧
      (∀ g₀ g₁ q₂ : Term signature, Ground g₀ → Ground g₁ → PlainTerm g₀ → PlainTerm g₁ →
        PlainTerm q₂ → Unif q₂ (dot (idxTerm 2) X) →
        ∀ kb, (B kb).isSome → ∃ β γ : Nat → Term signature,
          (∀ q s, B.rayRef kb q = some (ray true v0 s) → Term.subst β s = dot (idxTerm 0) g₀) ∧
          (∀ q s, B.rayRef kb q = some (ray true v1 s) → Term.subst β s = dot (idxTerm 1) g₁) ∧
          (∀ q s, B.rayRef kb q = some (ray true v2 s) → Term.subst β s = Term.subst γ q₂)) := by
  have hB : OLocated SB B := h.1.2
  obtain ⟨hPre, ⟨kb₂, q2, S2, h2⟩, hb, split, hd⟩ :=
    kk_gen hB (h.2 _ (kk_mem plainTerm_X (.var 1) plainTerm_X vtestR_gen (unif_X _)))
  have cov : ∀ k, (B k).isSome → (∃ q s, B.rayRef k q = some (ray true v0 s)) ∨
      (∃ q s, B.rayRef k q = some (ray true v1 s)) := by
    intro k hk
    obtain ⟨ℓ, q, s, h'⟩ := hd k hk
    rcases sb_iff (loc_ray hPre.loc h').2 with rfl | rfl | rfl
    · exact .inl ⟨q, s, h'⟩
    · exact .inr ⟨q, s, h'⟩
    · have e := hPre.uniq h' h2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hb _ _ _ h2
  refine ⟨hPre, ⟨kb₂, q2, S2, h2⟩, split, cov, fun g₀ g₁ q₂ gg₀ gg₁ pg₀ pg₁ pq hq => ?_⟩
  have hO1 := h.2 _ (kk_mem (plain_idx 0 pg₀) (plain_idx 1 pg₁) plainTerm_X
    (vtestR_ground gg₀ gg₁ pg₀ pg₁) (unif_X _))
  have un0 := kk_unif0 hPre h2 split gg₁ pg₀ pg₁ hO1
  have un1 := kk_unif1 hPre h2 split gg₀ pg₀ pg₁ hO1
  exact kk_ground hPre split cov h2 gg₀ gg₁ pg₀ pg₁ pq un0 un1
    (h.2 _ (kk_mem (plain_idx 0 pg₀) (plain_idx 1 pg₁) pq (vtestR_ground gg₀ gg₁ pg₀ pg₁) hq))

end RightFacts

/-! ## The typed identity linking against every test of the nested sequent -/

section Final

/-- **The typed identity linking's vehicle**:
`[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)] ⊎ [+u₂(X), −v₂(X)]`. -/
abbrev typedN : RawConstellation signature :=
  oneLinkingVehicle [(child wL .left, child wR .left), (child wL .right, child wR .right),
    (child r₀ .right, child r₁ .right)]

theorem typedN_ref {k p : Nat} {x : Term signature} (h : typedN.rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray true u0 X) ∨ (k = 0 ∧ p = 1 ∧ x = ray false v0 X) ∨
      (k = 1 ∧ p = 0 ∧ x = ray true u1 X) ∨ (k = 1 ∧ p = 1 ∧ x = ray false v1 X) ∨
      (k = 2 ∧ p = 0 ∧ x = ray true u2 X) ∨ (k = 2 ∧ p = 1 ∧ x = ray false v2 X) := by
  match k, p, h with
  | 0, 0, h => exact .inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
  | 0, 1, h => exact .inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩)
  | 1, 0, h => exact .inr (.inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩))
  | 1, 1, h => exact .inr (.inr (.inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩)))
  | 2, 0, h => exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, (Option.some.inj h).symm⟩))))
  | 2, 1, h => exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, (Option.some.inj h).symm⟩))))
  | 0, _ + 2, h => simp [RawConstellation.rayRef, RawConstellation.ofList, oneLinkingVehicle,
      oneLinkStar, binaryStar] at h; omega
  | 1, _ + 2, h => simp [RawConstellation.rayRef, RawConstellation.ofList, oneLinkingVehicle,
      oneLinkStar, binaryStar] at h; omega
  | 2, _ + 2, h => simp [RawConstellation.rayRef, RawConstellation.ofList, oneLinkingVehicle,
      oneLinkStar, binaryStar] at h; omega
  | _ + 3, _, h => simp [RawConstellation.rayRef, RawConstellation.ofList, oneLinkingVehicle] at h

theorem typedN_r00 : typedN.rayRef 0 0 = some (ray true u0 X) := rfl
theorem typedN_r01 : typedN.rayRef 0 1 = some (ray false v0 X) := rfl
theorem typedN_r10 : typedN.rayRef 1 0 = some (ray true u1 X) := rfl
theorem typedN_r11 : typedN.rayRef 1 1 = some (ray false v1 X) := rfl
theorem typedN_r20 : typedN.rayRef 2 0 = some (ray true u2 X) := rfl
theorem typedN_r21 : typedN.rayRef 2 1 = some (ray false v2 X) := rfl

theorem typedN_support : typedN.SupportBelow 3 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega

theorem typedN_occ {n : Nat} (h : (typedN n).isSome) : n = 0 ∨ n = 1 ∨ n = 2 := by
  have := typedN_support n h; omega

/-- The vehicle's sign: positive on the left formula's sites, negative on the right's. -/
def σN : StableSite → Bool
  | .address (n, _) => n == 0
  | .position _ => false

abbrev SN : StableSite → Prop := placedSites (rootPlacement Γn 0)

theorem sn_of_a {ℓ : StableSite} (h : SA ℓ) : SN ℓ := ⟨_, List.mem_cons_self, h⟩
theorem sn_of_b {ℓ : StableSite} (h : SB ℓ) : SN ℓ :=
  ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩

theorem typedN_vside : VSide typedN SN σN := by
  refine ⟨fun {k p x} h => ?_, fun {ℓ k p k' p' w w'} h h' => ?_⟩
  · rcases typedN_ref h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨u0, X, sn_of_a (sa_of (.inl rfl)), plainTerm_X, rfl⟩
    · exact ⟨v0, X, sn_of_b (sb_of (.inl rfl)), plainTerm_X, rfl⟩
    · exact ⟨u1, X, sn_of_a (sa_of (.inr (.inl rfl))), plainTerm_X, rfl⟩
    · exact ⟨v1, X, sn_of_b (sb_of (.inr (.inl rfl))), plainTerm_X, rfl⟩
    · exact ⟨u2, X, sn_of_a (sa_of (.inr (.inr rfl))), plainTerm_X, rfl⟩
    · exact ⟨v2, X, sn_of_b (sb_of (.inr (.inr rfl))), plainTerm_X, rfl⟩
  · rcases typedN_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ |
        ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases typedN_ref h' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ |
        ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
      obtain ⟨-, h1, -⟩ := ray_inj e <;> obtain ⟨-, h2, -⟩ := ray_inj e' <;>
      first
        | rfl
        | exact absurd (h1.symm.trans h2) (by decide)

theorem typedN_OU : OU SN typedN := by
  refine ⟨(noLinks_facts typedN_support fun a b x y hx hy hd => ?_).1, fun k p x hx => ?_⟩
  · rcases typedN_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
        ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      rcases typedN_ref hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
        ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      obtain ⟨h1, h2, -⟩ := (dual_ray_iff plainTerm_X plainTerm_X).mp hd <;>
      first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := typedN_vside.isRay hx
    exact .inl ⟨_, _, _, hℓ, hw, rfl⟩

theorem preTest_congr {T : RawConstellation signature} {S : StableSite → Prop}
    {σ σ' : StableSite → Bool} (h : PreTest T S σ) (hσ : ∀ ℓ, S ℓ → σ' ℓ = σ ℓ) :
    PreTest T S σ' := by
  refine ⟨h.loc, fun {ℓ k p k' p' t t'} h1 h2 => ?_, fun {ℓ k p k' p' t s} h1 h2 => ?_⟩
  · have e := hσ ℓ (loc_ray h.loc h1).2
    rw [e] at h1 h2
    exact h.uniq h1 h2
  · have e := hσ ℓ (loc_ray h.loc h1).2
    rw [e] at h1 h2
    exact h.free h1 h2

theorem σN_a {ℓ : StableSite} (h : SA ℓ) : σN ℓ = (fun _ => true) ℓ := by
  rcases sa_iff h with rfl | rfl | rfl <;> rfl

theorem σN_b {ℓ : StableSite} (h : SB ℓ) : σN ℓ = (fun _ => false) ℓ := by
  rcases sb_iff h with rfl | rfl | rfl <;> rfl

variable {A B : RawConstellation signature}

/-- **A payload-level solution of the typed union's links, site by site.** -/
theorem tn_hκ (hA : OLocated SA A) (hB : OLocated SB B) (κ : Nat → Nat → Term signature)
    (Cu0 : ∀ k p t, A.rayRef k p = some (ray false u0 t) →
      Term.subst (κ (2 * 0)) X = Term.subst (κ (2 * (2 * k) + 1)) t)
    (Cu1 : ∀ k p t, A.rayRef k p = some (ray false u1 t) →
      Term.subst (κ (2 * 1)) X = Term.subst (κ (2 * (2 * k) + 1)) t)
    (Cu2 : ∀ k p t, A.rayRef k p = some (ray false u2 t) →
      Term.subst (κ (2 * 2)) X = Term.subst (κ (2 * (2 * k) + 1)) t)
    (Cv0 : ∀ k p s, B.rayRef k p = some (ray true v0 s) →
      Term.subst (κ (2 * 0)) X = Term.subst (κ (2 * (2 * k + 1) + 1)) s)
    (Cv1 : ∀ k p s, B.rayRef k p = some (ray true v1 s) →
      Term.subst (κ (2 * 1)) X = Term.subst (κ (2 * (2 * k + 1) + 1)) s)
    (Cv2 : ∀ k p s, B.rayRef k p = some (ray true v2 s) →
      Term.subst (κ (2 * 2)) X = Term.subst (κ (2 * (2 * k + 1) + 1)) s) :
    ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      typedN.rayRef k p = some (ray (σN ℓ) ℓ w) →
      (A.disjointUnion B).rayRef k' p' = some (ray (!σN ℓ) ℓ t) → Unif w t →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t := by
  intro ℓ k p k' p' w t h1 h2 _
  have side : ∀ {b : Bool} {ℓ' : StableSite} {t' : Term signature},
      (A.disjointUnion B).rayRef k' p' = some (ray b ℓ' t') →
      (SA ℓ' → k' % 2 = 0 ∧ A.rayRef (k' / 2) p' = some (ray b ℓ' t')) ∧
      (SB ℓ' → k' % 2 = 1 ∧ B.rayRef (k' / 2) p' = some (ray b ℓ' t')) := by
    intro b ℓ' t' h
    rcases gl_ref (V := A) (T := B) h with ⟨hk, h⟩ | ⟨hk, h⟩
    · exact ⟨fun _ => ⟨hk, h⟩, fun h' => (sa_sb (loc_ray hA h).2 h').elim⟩
    · exact ⟨fun h' => (sa_sb h' (loc_ray hB h).2).elim, fun _ => ⟨hk, h⟩⟩
  rcases typedN_ref h1 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ |
      ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
    obtain ⟨-, rfl, rfl⟩ := ray_inj e
  · obtain ⟨hk, h⟩ := (side h2).1 (sa_of (.inl rfl))
    rw [show k' = 2 * (k' / 2) by omega]; exact Cu0 _ _ _ h
  · obtain ⟨hk, h⟩ := (side h2).2 (sb_of (.inl rfl))
    rw [show k' = 2 * (k' / 2) + 1 by omega]; exact Cv0 _ _ _ h
  · obtain ⟨hk, h⟩ := (side h2).1 (sa_of (.inr (.inl rfl)))
    rw [show k' = 2 * (k' / 2) by omega]; exact Cu1 _ _ _ h
  · obtain ⟨hk, h⟩ := (side h2).2 (sb_of (.inr (.inl rfl)))
    rw [show k' = 2 * (k' / 2) + 1 by omega]; exact Cv1 _ _ _ h
  · obtain ⟨hk, h⟩ := (side h2).1 (sa_of (.inr (.inr rfl)))
    rw [show k' = 2 * (k' / 2) by omega]; exact Cu2 _ _ _ h
  · obtain ⟨hk, h⟩ := (side h2).2 (sb_of (.inr (.inr rfl)))
    rw [show k' = 2 * (k' / 2) + 1 by omega]; exact Cv2 _ _ _ h

end Final

/-! ## The gluing at the nested sequent -/

section Glue

variable {A B : RawConstellation signature}

/-- **The links of the typed union**: a wire's `+uᵢ(X)` with `A`'s `−uᵢ`, a wire's `−vᵢ(X)` with
`B`'s `+vᵢ`. -/
theorem tn_vt (hA : OLocated SA A) (hB : OLocated SB B) {a b : Nat × Nat}
    (h : VT typedN (A.disjointUnion B) σN a b) :
    ∃ k' p' t, b = (2 * k' + 1, p') ∧
      ((a = (0, 0) ∧ k' % 2 = 0 ∧ A.rayRef (k' / 2) p' = some (ray false u0 t)) ∨
        (a = (2, 0) ∧ k' % 2 = 0 ∧ A.rayRef (k' / 2) p' = some (ray false u1 t)) ∨
        (a = (4, 0) ∧ k' % 2 = 0 ∧ A.rayRef (k' / 2) p' = some (ray false u2 t)) ∨
        (a = (0, 1) ∧ k' % 2 = 1 ∧ B.rayRef (k' / 2) p' = some (ray true v0 t)) ∨
        (a = (2, 1) ∧ k' % 2 = 1 ∧ B.rayRef (k' / 2) p' = some (ray true v1 t)) ∨
        (a = (4, 1) ∧ k' % 2 = 1 ∧ B.rayRef (k' / 2) p' = some (ray true v2 t))) := by
  obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩ := h
  refine ⟨k', p', t, rfl, ?_⟩
  have side : ∀ {b : Bool} {ℓ' : StableSite} {t' : Term signature},
      (A.disjointUnion B).rayRef k' p' = some (ray b ℓ' t') →
      (SA ℓ' → k' % 2 = 0 ∧ A.rayRef (k' / 2) p' = some (ray b ℓ' t')) ∧
      (SB ℓ' → k' % 2 = 1 ∧ B.rayRef (k' / 2) p' = some (ray b ℓ' t')) := by
    intro b ℓ' t' h
    rcases gl_ref (V := A) (T := B) h with ⟨hk, h⟩ | ⟨hk, h⟩
    · exact ⟨fun _ => ⟨hk, h⟩, fun h' => (sa_sb (loc_ray hA h).2 h').elim⟩
    · exact ⟨fun h' => (sa_sb h' (loc_ray hB h).2).elim, fun _ => ⟨hk, h⟩⟩
  rcases typedN_ref h1 with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ |
      ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
    obtain ⟨-, rfl, rfl⟩ := ray_inj e
  · exact .inl ⟨rfl, (side h2).1 (sa_of (.inl rfl))⟩
  · exact .inr (.inr (.inr (.inl ⟨rfl, (side h2).2 (sb_of (.inl rfl))⟩)))
  · exact .inr (.inl ⟨rfl, (side h2).1 (sa_of (.inr (.inl rfl)))⟩)
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, (side h2).2 (sb_of (.inr (.inl rfl)))⟩))))
  · exact .inr (.inr (.inl ⟨rfl, (side h2).1 (sa_of (.inr (.inr rfl)))⟩))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, (side h2).2 (sb_of (.inr (.inr rfl)))⟩))))

/-- The ranks: `A`'s main star `0`; the wires at `u₀`, `u₁` `1`; `B`'s stars `2`; the wire at
`u₂` `3`; `A`'s other star `4`. -/
def ρN (ka n : Nat) : Nat :=
  if n = 0 then 1 else if n = 2 then 1 else if n = 4 then 3
  else if n % 4 = 1 then (if n / 4 = ka then 0 else 4) else 2

theorem ρN_W0 (ka : Nat) : ρN ka 0 = 1 := rfl
theorem ρN_W1 (ka : Nat) : ρN ka 2 = 1 := rfl
theorem ρN_W2 (ka : Nat) : ρN ka 4 = 3 := rfl

theorem ρN_A (ka k : Nat) : ρN ka (2 * (2 * k) + 1) = if k = ka then 0 else 4 := by
  simp only [ρN, show 2 * (2 * k) + 1 ≠ 0 by omega, show 2 * (2 * k) + 1 ≠ 2 by omega,
    show 2 * (2 * k) + 1 ≠ 4 by omega, show (2 * (2 * k) + 1) % 4 = 1 by omega,
    show (2 * (2 * k) + 1) / 4 = k by omega, ↓reduceIte]

theorem ρN_B (ka k : Nat) : ρN ka (2 * (2 * k + 1) + 1) = 2 := by
  simp only [ρN, show 2 * (2 * k + 1) + 1 ≠ 0 by omega, show 2 * (2 * k + 1) + 1 ≠ 2 by omega,
    show 2 * (2 * k + 1) + 1 ≠ 4 by omega, show ¬ (2 * (2 * k + 1) + 1) % 4 = 1 by omega,
    ↓reduceIte]

/-- **The gluing at the nested sequent.** The typed vehicle with a test `A` of
`(X₀ ⊗ X₁) ⅋ X₂` (`left_shape`) and a test `B` of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥` (`right_shape`) is in
`𝒰ᵒ` at the sequent's sites, with exactly one class.

The joint solution: `A`'s main star's solution made plain (`strip`) and ground, giving `0·g₀`,
`1·g₁` on the wires at `u₀`, `u₁`; each star of `B` solved against
`[−v₀(0·g₀), −v₁(1·g₁)] ⊎ [−v₂(t₂)]`, where `t₂` is `A`'s `−u₂` payload moved to `v₂`
(`right_shape`); the wire at `u₂` takes the value of `B`'s `+v₂` payload, which is an instance of
`t₂`, and `A`'s second star the matching instance. The tree:
`a — W₀ — b₀`, `a — W₁ — b₁`, `b₂ — W₂ — a₂` with `b₂ ∈ {b₀, b₁}` (ranks `ρN`). -/
theorem nested_glue (hA : oitests FL r₀ A) (hB : oitests FR r₁ B) :
    OOneAt SN typedN (A.disjointUnion B) := by
  obtain ⟨hPA, ka, q0, q1, t₀, t₁, h0, h1, hno2, hcovA, ⟨α, β₀', β₁', hj₀, hj₁⟩, hA2⟩ :=
    left_shape hA
  obtain ⟨hPB, ⟨kb₂, q2, S2, h2⟩, split, covB, hsol⟩ := right_shape hB
  have pt₀ := (loc_ray hPA.loc h0).1
  have pt₁ := (loc_ray hPA.loc h1).1
  -- the main star's solution, made plain and ground
  let c : Term signature := idxTerm 0
  have gc : Ground c := fun θ => subst_idxTerm θ 0
  let α' : Nat → Term signature := fun x => Term.subst (fun _ => c) (strip (α x))
  have key : ∀ (i : Nat) (t : Term signature) (β : Nat → Term signature), PlainTerm t →
      Term.subst α t = Term.subst β (dot (idxTerm i) X) →
      Term.subst α' t = dot (idxTerm i) (Term.subst (fun _ => c) (strip (β 0))) := by
    intro i t β ht e
    have : Term.subst α' t = Term.subst (fun _ => c) (strip (Term.subst α t)) := by
      rw [strip_subst ht, SourceDualDescent.subst_subst]
    rw [this, e, strip_subst (plainTerm_idxX i), subst_idx, subst_dot, subst_idxTerm]
  let g₀ : Term signature := Term.subst (fun _ => c) (strip (β₀' 0))
  let g₁ : Term signature := Term.subst (fun _ => c) (strip (β₁' 0))
  have hα₀ : Term.subst α' t₀ = dot (idxTerm 0) g₀ := key 0 t₀ β₀' pt₀ hj₀
  have hα₁ : Term.subst α' t₁ = dot (idxTerm 1) g₁ := key 1 t₁ β₁' pt₁ hj₁
  have pg : ∀ β : Nat → Term signature, PlainTerm (Term.subst (fun _ => c) (strip (β 0))) :=
    fun β => PlainTerm.subst_closed (strip_plain _) _ fun _ => plainTerm_idxTerm 0
  -- `A`'s `−u₂` payload (or `X` if there is none)
  obtain ⟨q₂, pq₂, uq₂, hq₂⟩ : ∃ q₂ : Term signature, PlainTerm q₂ ∧
      Unif q₂ (dot (idxTerm 2) X) ∧
      ∀ k q t, A.rayRef k q = some (ray false u2 t) → t = q₂ := by
    by_cases hex : ∃ k q t, A.rayRef k q = some (ray false u2 t)
    · obtain ⟨k, q, t, h⟩ := hex
      refine ⟨t, (loc_ray hPA.loc h).1, (hA2 _ _ _ h).symm, fun k' q' t' h' => ?_⟩
      have e := hPA.uniq h' h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h] at h'
      exact (ray_inj (Option.some.inj h')).2.2.symm
    · exact ⟨X, plainTerm_X, unif_X _, fun k q t h => absurd ⟨k, q, t, h⟩ hex⟩
  -- `B`'s stars, solved against `[−v₀(0·g₀), −v₁(1·g₁)] ⊎ [−v₂(q₂)]`
  have hs := hsol g₀ g₁ q₂ (ground_const gc _) (ground_const gc _) (pg β₀') (pg β₁') pq₂ uq₂
  open Classical in
  let βf : Nat → Nat → Term signature := fun kb =>
    if h : (B kb).isSome then (hs kb h).choose else Term.var
  open Classical in
  let γf : Nat → Nat → Term signature := fun kb =>
    if h : (B kb).isSome then (hs kb h).choose_spec.choose else Term.var
  have hβ : ∀ kb, (B kb).isSome →
      (∀ q s, B.rayRef kb q = some (ray true v0 s) → Term.subst (βf kb) s = dot (idxTerm 0) g₀) ∧
      (∀ q s, B.rayRef kb q = some (ray true v1 s) → Term.subst (βf kb) s = dot (idxTerm 1) g₁) ∧
      (∀ q s, B.rayRef kb q = some (ray true v2 s) →
        Term.subst (βf kb) s = Term.subst (γf kb) q₂) := by
    intro kb h
    have e1 : βf kb = (hs kb h).choose := by simp only [βf, h, dite_true]
    have e2 : γf kb = (hs kb h).choose_spec.choose := by simp only [γf, h, dite_true]
    rw [e1, e2]
    exact (hs kb h).choose_spec.choose_spec
  let c₂ : Term signature := Term.subst (βf kb₂) S2
  let κ : Nat → Nat → Term signature := fun n =>
    if n = 0 then (fun _ => dot (idxTerm 0) g₀) else if n = 2 then (fun _ => dot (idxTerm 1) g₁)
    else if n = 4 then (fun _ => c₂)
    else if n % 4 = 1 then (if n / 4 = ka then α' else γf kb₂) else βf (n / 4)
  have κ0 : κ (2 * 0) = fun _ => dot (idxTerm 0) g₀ := rfl
  have κ2 : κ (2 * 1) = fun _ => dot (idxTerm 1) g₁ := rfl
  have κ4 : κ (2 * 2) = fun _ => c₂ := rfl
  have κA : ∀ k, κ (2 * (2 * k) + 1) = if k = ka then α' else γf kb₂ := fun k => by
    simp only [κ, show 2 * (2 * k) + 1 ≠ 0 by omega, show 2 * (2 * k) + 1 ≠ 2 by omega,
      show 2 * (2 * k) + 1 ≠ 4 by omega, show (2 * (2 * k) + 1) % 4 = 1 by omega,
      show (2 * (2 * k) + 1) / 4 = k by omega, ↓reduceIte]
  have κB : ∀ k, κ (2 * (2 * k + 1) + 1) = βf k := fun k => by
    simp only [κ, show 2 * (2 * k + 1) + 1 ≠ 0 by omega, show 2 * (2 * k + 1) + 1 ≠ 2 by omega,
      show 2 * (2 * k + 1) + 1 ≠ 4 by omega, show ¬ (2 * (2 * k + 1) + 1) % 4 = 1 by omega,
      show (2 * (2 * k + 1) + 1) / 4 = k by omega, ↓reduceIte]
  have uA : ∀ {ℓ k q k' q' t t'}, A.rayRef k q = some (ray false ℓ t) →
      A.rayRef k' q' = some (ray false ℓ t') → k = k' ∧ q = q' ∧ t = t' := fun h h' => by
    have e := hPA.uniq h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [h] at h'
    exact ⟨rfl, rfl, (ray_inj (Option.some.inj h')).2.2⟩
  have uB : ∀ {ℓ k q k' q' s s'}, B.rayRef k q = some (ray true ℓ s) →
      B.rayRef k' q' = some (ray true ℓ s') → k = k' ∧ q = q' ∧ s = s' := fun h h' => by
    have e := hPB.uniq h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [h] at h'
    exact ⟨rfl, rfl, (ray_inj (Option.some.inj h')).2.2⟩
  have hκ := tn_hκ hPA.loc hPB.loc κ
    (fun k p t h => by
      obtain ⟨rfl, -, rfl⟩ := uA h h0
      rw [κA, ite_eq_left rfl, hα₀]; rfl)
    (fun k p t h => by
      obtain ⟨rfl, -, rfl⟩ := uA h h1
      rw [κA, ite_eq_left rfl, hα₁]; rfl)
    (fun k p t h => by
      have hk : k ≠ ka := fun e => by subst e; exact hno2 _ _ h
      rw [κA, ite_eq_right hk, hq₂ _ _ _ h, κ4, ← (hβ kb₂ (occ_of_rayRef h2)).2.2 _ _ h2]; rfl)
    (fun k p s h => by rw [κB, (hβ k (occ_of_rayRef h)).1 _ _ h]; rfl)
    (fun k p s h => by rw [κB, (hβ k (occ_of_rayRef h)).2.1 _ _ h]; rfl)
    (fun k p s h => by
      obtain ⟨rfl, -, rfl⟩ := uB h h2
      rw [κB, κ4]; rfl)
  -- the union
  have hV := typedN_vside
  have hP : PreTest (A.disjointUnion B) SN σN :=
    (preTest_congr hPA fun _ h => σN_a h).union (preTest_congr hPB fun _ h => σN_b h)
      (fun _ h h' => sa_sb h h') (fun _ h => h.elim sn_of_a sn_of_b)
  have hN : (Gl typedN (A.disjointUnion B)).SupportBelow _ :=
    typedN_support.disjointUnion (hA.1.1.1.choose_spec.disjointUnion hB.1.1.1.choose_spec)
  -- ranks
  have hstep : ∀ a b, VT typedN (A.disjointUnion B) σN a b →
      ρN ka b.1 = ρN ka a.1 + 1 ∨ ρN ka a.1 = ρN ka b.1 + 1 := by
    intro a b H
    obtain ⟨k', p', t, eb, HH⟩ := tn_vt hPA.loc hPB.loc H
    subst eb
    rcases HH with ⟨ea, hk, h⟩ | ⟨ea, hk, h⟩ | ⟨ea, hk, h⟩ | ⟨ea, hk, h⟩ | ⟨ea, hk, h⟩ |
        ⟨ea, hk, h⟩
    all_goals subst ea
    all_goals dsimp only
    · obtain ⟨e, -, -⟩ := uA h h0
      rw [show 2 * k' + 1 = 2 * (2 * (k' / 2)) + 1 by omega, ρN_A, ite_eq_left e, ρN_W0]; omega
    · obtain ⟨e, -, -⟩ := uA h h1
      rw [show 2 * k' + 1 = 2 * (2 * (k' / 2)) + 1 by omega, ρN_A, ite_eq_left e, ρN_W1]; omega
    · have hk' : k' / 2 ≠ ka := fun e => by rw [e] at h; exact hno2 _ _ h
      rw [show 2 * k' + 1 = 2 * (2 * (k' / 2)) + 1 by omega, ρN_A, ite_eq_right hk', ρN_W2]; omega
    · rw [show 2 * k' + 1 = 2 * (2 * (k' / 2) + 1) + 1 by omega, ρN_B, ρN_W0]; omega
    · rw [show 2 * k' + 1 = 2 * (2 * (k' / 2) + 1) + 1 by omega, ρN_B, ρN_W1]; omega
    · rw [show 2 * k' + 1 = 2 * (2 * (k' / 2) + 1) + 1 by omega, ρN_B, ρN_W2]; omega
  have hdown : ∀ i p q b c, (VT typedN (A.disjointUnion B) σN (i, p) b ∨
      VT typedN (A.disjointUnion B) σN b (i, p)) →
      (VT typedN (A.disjointUnion B) σN (i, q) c ∨ VT typedN (A.disjointUnion B) σN c (i, q)) →
      ρN ka b.1 < ρN ka i → ρN ka c.1 < ρN ka i → p = q := by
    intro i p q b c H H' hb hc
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · -- a wire: its one link towards a lower rank
      have side : ∀ {p' : Nat} {b' : Nat × Nat},
          (VT typedN (A.disjointUnion B) σN (i, p') b' ∨
            VT typedN (A.disjointUnion B) σN b' (i, p')) → ρN ka b'.1 < ρN ka i →
            p' = if i = 4 then 1 else 0 := by
        intro p' b' H hb
        rcases H with H | H
        · obtain ⟨k', p'', t, rfl, HH⟩ := tn_vt hPA.loc hPB.loc H
          rcases HH with ⟨e, hk, h⟩ | ⟨e, hk, h⟩ | ⟨e, hk, h⟩ | ⟨e, hk, h⟩ | ⟨e, hk, h⟩ |
              ⟨e, hk, h⟩ <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;>
            dsimp only at hb ⊢
          · rfl
          · rfl
          · have hk' : k' / 2 ≠ ka := fun e => by rw [e] at h; exact hno2 _ _ h
            rw [show 2 * k' + 1 = 2 * (2 * (k' / 2)) + 1 by omega, ρN_A, ite_eq_right hk'] at hb
            rw [ρN_W2] at hb; omega
          · rw [show 2 * k' + 1 = 2 * (2 * (k' / 2) + 1) + 1 by omega, ρN_B] at hb
            rw [ρN_W0] at hb; omega
          · rw [show 2 * k' + 1 = 2 * (2 * (k' / 2) + 1) + 1 by omega, ρN_B] at hb
            rw [ρN_W1] at hb; omega
          · rfl
        · obtain ⟨k', p'', t, e, -⟩ := tn_vt hPA.loc hPB.loc H
          simp only [Prod.mk.injEq] at e; omega
      rw [side H hb, side H' hc]
    · -- a test star: its links towards lower ranks leave by one position
      have side : ∀ {p' : Nat} {b' : Nat × Nat},
          (VT typedN (A.disjointUnion B) σN (i, p') b' ∨
            VT typedN (A.disjointUnion B) σN b' (i, p')) → ρN ka b'.1 < ρN ka i →
            (i % 4 = 1 ∧ ∃ t, A.rayRef (i / 4) p' = some (ray false u2 t)) ∨
            (i % 4 = 3 ∧ ((∃ s, B.rayRef (i / 4) p' = some (ray true v0 s)) ∨
              (∃ s, B.rayRef (i / 4) p' = some (ray true v1 s)))) := by
        intro p' b' H hb
        rcases H with H | H
        · obtain ⟨k', p'', t, -, HH⟩ := tn_vt hPA.loc hPB.loc H
          rcases HH with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
            simp only [Prod.mk.injEq] at e <;> omega
        · obtain ⟨k', p'', t, e, HH⟩ := tn_vt hPA.loc hPB.loc H
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rcases HH with ⟨rfl, hk, h⟩ | ⟨rfl, hk, h⟩ | ⟨rfl, hk, h⟩ | ⟨rfl, hk, h⟩ | ⟨rfl, hk, h⟩ |
              ⟨rfl, hk, h⟩ <;> dsimp only at hb ⊢
          · obtain ⟨e, -, -⟩ := uA h h0
            rw [show 2 * k' + 1 = 2 * (2 * (k' / 2)) + 1 by omega, ρN_A, ite_eq_left e] at hb
            rw [ρN_W0] at hb; omega
          · obtain ⟨e, -, -⟩ := uA h h1
            rw [show 2 * k' + 1 = 2 * (2 * (k' / 2)) + 1 by omega, ρN_A, ite_eq_left e] at hb
            rw [ρN_W1] at hb; omega
          · exact .inl ⟨by omega, t, by rw [show (2 * k' + 1) / 4 = k' / 2 by omega]; exact h⟩
          · exact .inr ⟨by omega, .inl ⟨t, by rw [show (2 * k' + 1) / 4 = k' / 2 by omega]; exact h⟩⟩
          · exact .inr ⟨by omega, .inr ⟨t, by rw [show (2 * k' + 1) / 4 = k' / 2 by omega]; exact h⟩⟩
          · rw [show 2 * k' + 1 = 2 * (2 * (k' / 2) + 1) + 1 by omega, ρN_B] at hb
            rw [ρN_W2] at hb; omega
      rcases side H hb with ⟨h4, t, h⟩ | ⟨h4, (⟨s, h⟩ | ⟨s, h⟩)⟩ <;>
        rcases side H' hc with ⟨h4', t', h'⟩ | ⟨h4', (⟨s', h'⟩ | ⟨s', h'⟩)⟩
      all_goals first | omega | skip
      · exact (uA h h').2.1
      · exact (uB h h').2.1
      · exact (split _ _ _ _ _ h h').elim
      · exact (split _ _ _ _ _ h' h).elim
      · exact (uB h h').2.1
  -- the main star reaches every star
  have occB2 := occ_of_rayRef h2
  have lW0 : (Gl typedN (A.disjointUnion B)).Linked selectStable (2 * (2 * ka) + 1) (2 * 0) :=
    gl_link' hV hP (k := 0) (p := 0) typedN_r00 ((gl_refV (V := A) (T := B) ka q0).trans h0)
      (unif_X t₀)
  have lW1 : (Gl typedN (A.disjointUnion B)).Linked selectStable (2 * (2 * ka) + 1) (2 * 1) :=
    gl_link' hV hP (k := 1) (p := 0) typedN_r10 ((gl_refV (V := A) (T := B) ka q1).trans h1)
      (unif_X t₁)
  have toB : ∀ k, (B k).isSome → (Gl typedN (A.disjointUnion B)).LinkReach selectStable
      (2 * (2 * ka) + 1) (2 * (2 * k + 1) + 1) := by
    intro k hk
    rcases covB k hk with ⟨q, s, h⟩ | ⟨q, s, h⟩
    · exact (RawConstellation.LinkReach.single lW0).tail
        (gl_link hV hP (k := 0) (p := 1) typedN_r01 ((gl_refT (V := A) (T := B) k q).trans h)
          (unif_X s))
    · exact (RawConstellation.LinkReach.single lW1).tail
        (gl_link hV hP (k := 1) (p := 1) typedN_r11 ((gl_refT (V := A) (T := B) k q).trans h)
          (unif_X s))
  have toW2 : (Gl typedN (A.disjointUnion B)).LinkReach selectStable (2 * (2 * ka) + 1) (2 * 2) :=
    (toB _ occB2).tail (gl_link' hV hP (k := 2) (p := 1) typedN_r21
      ((gl_refT (V := A) (T := B) kb₂ q2).trans h2) (unif_X S2))
  have hreach : ∀ o' : (Gl typedN (A.disjointUnion B)).Occurrence,
      (Gl typedN (A.disjointUnion B)).LinkReach selectStable (2 * (2 * ka) + 1) o'.val := by
    intro o'
    rcases gl_occ o'.property with ⟨e, h⟩ | ⟨e, h⟩
    · rcases typedN_occ h with h | h | h
      · rw [show o'.val = 2 * 0 by omega]; exact .single lW0
      · rw [show o'.val = 2 * 1 by omega]; exact .single lW1
      · rw [show o'.val = 2 * 2 by omega]; exact toW2
    · rcases gl_occ (V := A) (T := B) h with ⟨e', h'⟩ | ⟨e', h'⟩
      · rcases hcovA _ h' with hk | ⟨q, t, hq⟩
        · rw [show o'.val = 2 * (2 * ka) + 1 by omega]; exact .refl
        · rw [show o'.val = 2 * (2 * (o'.val / 2 / 2)) + 1 by omega]
          exact toW2.tail (gl_link hV hP (k := 2) (p := 0) typedN_r20
            ((gl_refV (V := A) (T := B) _ q).trans hq) (unif_X t))
      · rw [show o'.val = 2 * (2 * (o'.val / 2 / 2) + 1) + 1 by omega]
        exact toB _ h'
  have ho : ((Gl typedN (A.disjointUnion B)) (2 * (2 * ka) + 1)).isSome :=
    gl_occT (gl_occV (V := A) (T := B) (occ_of_rayRef h0))
  exact gl_glue hV hP hN (ρN ka) hstep hdown κ hκ ho hreach

/-- **Universal compound soundness for the nested identity sequent, in `𝒰ᵒ`.** For
`Γ = ⊢ (X₀ ⊗ X₁) ⅋ X₂, (X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`, the typed vehicle
`[+u₀(X), −v₀(X)] ⊎ [+u₁(X), −v₁(X)] ⊎ [+u₂(X), −v₂(X)]` is in `⟦⊢ Γ⟧ᵒ` (`osequent`): it is one
class with **every** test `A ⊎ (B ⊎ ∅)`, `A` any test of `(X₀ ⊗ X₁) ⅋ X₂` at `r₀` and `B` any
test of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥` at `r₁`, all in the reconstructed objective-instance universe
`𝒰ᵒ`. Counting classes, the library's ray-injective execution, stable sites; a reconstruction,
not ES2022 Thm 6.14. -/
theorem nested_osequent : osequent Γn typedN := by
  refine ⟨typedN_OU, ?_⟩
  rintro _ ⟨A, _, hA, ⟨B, _, hB, rfl, rfl⟩, rfl⟩
  exact (nested_glue hA hB).of_equiv
    ((RawConstellation.disjointUnion_comm typedN (A.disjointUnion B)).trans
      (((RawConstellation.PresentationEquiv.refl A).disjointUnion
          (RawConstellation.disjointUnion_empty_right B).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl typedN))) fun _ h => h

end Glue

/-! ## Question 3: a jointly inconsistent typed interaction, outside the admissible tests -/

section Joint

/-- `A₃ = [−u₀(0·(0·X)), −u₁(1·X)] ⊎ [−u₂(2·(1·X))]`, an admissible test (`A3_test`). -/
abbrev A3 : RawConstellation signature :=
  (mid false u0 (dot (idxTerm 0) (dot (idxTerm 0) X)) false u1 (dot (idxTerm 1) X)).disjointUnion
    (one false u2 (dot (idxTerm 2) (dot (idxTerm 1) X)))

/-- `B₃ = [+v₀(0·X), +v₂(2·X)] ⊎ [+v₁(1·X)]`: its first star ties `v₀` to `v₂` through `X`. Not
an admissible test (`B3_not_test`). -/
abbrev B3 : RawConstellation signature :=
  (mid true v0 (dot (idxTerm 0) X) true v2 (dot (idxTerm 2) X)).disjointUnion
    (one true v1 (dot (idxTerm 1) X))

/-- The typed vehicle with `A₃` and `B₃`. -/
abbrev U3 : RawConstellation signature := Gl typedN (A3.disjointUnion B3)

theorem A3_ref {k p : Nat} {x : Term signature} (h : A3.rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray false u0 (dot (idxTerm 0) (dot (idxTerm 0) X))) ∨
      (k = 0 ∧ p = 1 ∧ x = ray false u1 (dot (idxTerm 1) X)) ∨
      (k = 1 ∧ p = 0 ∧ x = ray false u2 (dot (idxTerm 2) (dot (idxTerm 1) X))) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mid_ref h
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inr (.inr ⟨by omega, rfl, rfl⟩)

theorem B3_ref {k p : Nat} {x : Term signature} (h : B3.rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray true v0 (dot (idxTerm 0) X)) ∨
      (k = 0 ∧ p = 1 ∧ x = ray true v2 (dot (idxTerm 2) X)) ∨
      (k = 1 ∧ p = 0 ∧ x = ray true v1 (dot (idxTerm 1) X)) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mid_ref h
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h0, rfl, rfl⟩ := unary_rayRef h
    exact .inr (.inr ⟨by omega, rfl, rfl⟩)

theorem A3_occ {k : Nat} (h : (A3 k).isSome) : k = 0 ∨ k = 1 := by
  change ((mid false u0 (dot (idxTerm 0) (dot (idxTerm 0) X)) false u1
    (dot (idxTerm 1) X)).disjointUnion (one false u2 (dot (idxTerm 2) (dot (idxTerm 1) X))) k).isSome
      = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega

theorem B3_occ {k : Nat} (h : (B3 k).isSome) : k = 0 ∨ k = 1 := by
  change ((mid true v0 (dot (idxTerm 0) X) true v2 (dot (idxTerm 2) X)).disjointUnion
    (one true v1 (dot (idxTerm 1) X)) k).isSome = true at h
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega
  · simp only [hk, ↓reduceIte] at h
    have := RawConstellation.ofList_isSome_iff.mp h; simp at this; omega

theorem A3_pre : PreTest A3 SA (fun _ => true) := by
  refine ⟨fun k p x hx => ?_, fun {ℓ k p k' p' t t'} h h' => ?_, fun {ℓ k p k' p' t s} h h' => ?_⟩
  · rcases A3_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨_, _, _, sa_of (.inl rfl), (oneVar_idx2 0 0).1, rfl⟩
    · exact .inl ⟨_, _, _, sa_of (.inr (.inl rfl)), plainTerm_idxX 1, rfl⟩
    · exact .inl ⟨_, _, _, sa_of (.inr (.inr rfl)), (oneVar_idx2 2 1).1, rfl⟩
  · rcases A3_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases A3_ref h' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
      obtain ⟨-, h1, -⟩ := ray_inj e <;> obtain ⟨-, h2, -⟩ := ray_inj e' <;>
      first
        | rfl
        | exact absurd (h1.symm.trans h2) (by decide)
  · rcases A3_ref h' with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
      exact absurd (ray_inj e).1 (by decide)

theorem B3_pre : PreTest B3 SB (fun _ => false) := by
  refine ⟨fun k p x hx => ?_, fun {ℓ k p k' p' t t'} h h' => ?_, fun {ℓ k p k' p' t s} h h' => ?_⟩
  · rcases B3_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨_, _, _, sb_of (.inl rfl), plainTerm_idxX 0, rfl⟩
    · exact .inl ⟨_, _, _, sb_of (.inr (.inr rfl)), plainTerm_idxX 2, rfl⟩
    · exact .inl ⟨_, _, _, sb_of (.inr (.inl rfl)), plainTerm_idxX 1, rfl⟩
  · rcases B3_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases B3_ref h' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
      obtain ⟨-, h1, -⟩ := ray_inj e <;> obtain ⟨-, h2, -⟩ := ray_inj e' <;>
      first
        | rfl
        | exact absurd (h1.symm.trans h2) (by decide)
  · rcases B3_ref h' with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
      exact absurd (ray_inj e).1 (by decide)

theorem U3_pre : PreTest (A3.disjointUnion B3) SN σN :=
  (preTest_congr A3_pre fun _ h => σN_a h).union (preTest_congr B3_pre fun _ h => σN_b h)
    (fun _ h h' => sa_sb h h') (fun _ h => h.elim sn_of_a sn_of_b)

/-- **The path `A₃`'s main star — `W₀` — `B₃`'s first star — `W₂` — `A₃`'s second star.** -/
def P3 : SourceStellar.LinkPath U3 selectStable where
  len := 4
  star := fun k => match k with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 4 | _ => 5
  out := fun k => match k with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 0
  inn := fun k => match k with | 1 => 0 | 2 => 0 | 3 => 1 | _ => 0
  outVal := fun k => match k with
    | 0 => ray false u0 (dot (idxTerm 0) (dot (idxTerm 0) X))
    | 1 => ray false v0 X
    | 2 => ray true v2 (dot (idxTerm 2) X)
    | _ => ray true u2 X
  inVal := fun k => match k with
    | 1 => ray true u0 X
    | 2 => ray true v0 (dot (idxTerm 0) X)
    | 3 => ray false v2 X
    | _ => ray false u2 (dot (idxTerm 2) (dot (idxTerm 1) X))
  out_ref := fun k hk => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  in_ref := fun k hk => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  dual := fun k hk => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact (dual_pn plainTerm_X (oneVar_idx2 0 0).1 (unif_X _)).symm
    · exact (dual_pn (plainTerm_idxX 0) plainTerm_X (unif_X _).symm).symm
    · exact dual_pn (plainTerm_idxX 2) plainTerm_X (unif_X _).symm
    · exact dual_pn plainTerm_X (oneVar_idx2 2 1).1 (unif_X _)

/-- **The path is jointly inconsistent**: it asks `0·(0·x₀) = 0·x₂` and `2·x₂ = 2·(1·x₄)`, so
`0·x₀ = 1·x₄`. -/
theorem P3_not_solvable : ¬ P3.Solvable := by
  rintro ⟨x, hx⟩
  have e0 := payload_eq (oneVar_idx2 0 0).1 plainTerm_X (hx 0 (by decide))
  have e1 := payload_eq plainTerm_X (plainTerm_idxX 0) (hx 1 (by decide))
  have e2 := payload_eq (plainTerm_idxX 2) plainTerm_X (hx 2 (by decide))
  have e3 := payload_eq plainTerm_X (oneVar_idx2 2 1).1 (hx 3 (by decide))
  rw [subst_dot, subst_idxTerm, subst_idx] at e0
  rw [subst_idx] at e1 e2
  rw [subst_dot, subst_idxTerm, subst_idx] at e3
  change _ = x 1 at e0
  change x 1 = _ at e1
  change _ = x 3 at e2
  change x 3 = _ at e3
  have f1 := (dot_inj (e0.trans e1)).2
  have f2 := (dot_inj (e2.trans e3)).2
  have f3 : dot (idxTerm 0) (x 0) = x 2 := f1
  exact absurd (idxTerm_injective (dot_inj (f3.trans f2)).1) (by decide)

/-- **Each wire alone is consistent.** The three test-star — wire — test-star paths of `U₃` are
solvable one at a time (by explicit witnesses). -/
theorem U3_wires_alone :
    (∃ x₀ x₁ x₂ : Term signature, dot (idxTerm 0) (dot (idxTerm 0) x₀) = x₁ ∧
      x₁ = dot (idxTerm 0) x₂) ∧
    (∃ x₀ x₁ x₂ : Term signature, dot (idxTerm 1) x₀ = x₁ ∧ x₁ = dot (idxTerm 1) x₂) ∧
    (∃ x₀ x₁ x₂ : Term signature, dot (idxTerm 2) x₀ = x₁ ∧
      x₁ = dot (idxTerm 2) (dot (idxTerm 1) x₂)) :=
  ⟨⟨X, _, dot (idxTerm 0) X, rfl, rfl⟩, ⟨X, _, X, rfl, rfl⟩,
    ⟨dot (idxTerm 1) X, _, X, rfl, rfl⟩⟩

theorem U3_oneVariable : U3.OneVariable := by
  intro i r
  have h := r.rayRef_eq
  rcases gl_ref h with ⟨-, h⟩ | ⟨-, h⟩
  · rcases typedN_ref h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ |
      ⟨-, -, e⟩ <;> rw [e] <;> exact ray_oneVar oneVar_X
  · rcases gl_ref (V := A3) (T := B3) h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases A3_ref h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
      · exact ray_oneVar (oneVar_idx2 0 0)
      · exact ray_oneVar (oneVar_idx 1)
      · exact ray_oneVar (oneVar_idx2 2 1)
    · rcases B3_ref h with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
      · exact ray_oneVar (oneVar_idx 0)
      · exact ray_oneVar (oneVar_idx 2)
      · exact ray_oneVar (oneVar_idx 1)

/-- **Compositional inconsistency exists, with an inadmissible test.** The typed vehicle with
`A₃` and `B₃` has no correct saturated class, although every link is pairwise unifiable and each
wire alone is consistent (`U3_wires_alone`): `B₃`'s first star shares `X` between `+v₀` and `+v₂`,
and `A₃` pins the two ends differently. (`ExecutionLinkPaths`' negative lemma.) -/
theorem U3_noClass : ¬ U3.SingleClass selectStable := by
  have hV := typedN_vside
  have hP := U3_pre
  have hone : U3.AtMostOnePartner selectStable := gl_partner hV hP
  have l01 : U3.Linked selectStable (2 * 0) (2 * 0 + 1) :=
    gl_link hV hP (k := 0) (p := 0) (k' := 0) (p' := 0) typedN_r00 rfl (unif_X _)
  have l21 : U3.Linked selectStable (2 * 1) (2 * 0 + 1) :=
    gl_link hV hP (k := 1) (p := 0) (k' := 0) (p' := 1) typedN_r10 rfl (unif_X _)
  have l30 : U3.Linked selectStable (2 * 1 + 1) (2 * 0) :=
    gl_link' hV hP (k := 0) (p := 1) (k' := 1) (p' := 0) typedN_r01 rfl (unif_X _)
  have l43 : U3.Linked selectStable (2 * 2) (2 * 1 + 1) :=
    gl_link hV hP (k := 2) (p := 1) (k' := 1) (p' := 1) typedN_r21 rfl (unif_X _)
  have l54 : U3.Linked selectStable (2 * 2 + 1) (2 * 2) :=
    gl_link' hV hP (k := 2) (p := 0) (k' := 2) (p' := 0) typedN_r20 rfl (unif_X _)
  have l72 : U3.Linked selectStable (2 * 3 + 1) (2 * 1) :=
    gl_link' hV hP (k := 1) (p := 1) (k' := 3) (p' := 0) typedN_r11 rfl (unif_X _)
  have r0 : U3.LinkReach selectStable 0 1 := .single l01
  have r3 : U3.LinkReach selectStable 3 1 := (RawConstellation.LinkReach.single l30).tail l01
  have r4 : U3.LinkReach selectStable 4 1 :=
    ((RawConstellation.LinkReach.single l43).tail l30).tail l01
  have hreach : ∀ o : U3.Occurrence, U3.LinkReach selectStable o.val (P3.star 0) := by
    intro o
    change U3.LinkReach selectStable o.val 1
    rcases gl_occ o.property with ⟨e, h⟩ | ⟨e, h⟩
    · rcases typedN_occ h with h | h | h
      · rw [show o.val = 0 by omega]; exact r0
      · rw [show o.val = 2 by omega]; exact .single l21
      · rw [show o.val = 4 by omega]; exact r4
    · rcases gl_occ (V := A3) (T := B3) h with ⟨e', h'⟩ | ⟨e', h'⟩
      · rcases A3_occ h' with h' | h'
        · rw [show o.val = 1 by omega]; exact .refl
        · rw [show o.val = 5 by omega]; exact (RawConstellation.LinkReach.single l54).trans r4
      · rcases B3_occ h' with h' | h'
        · rw [show o.val = 3 by omega]; exact r3
        · rw [show o.val = 7 by omega]
          exact (RawConstellation.LinkReach.single l72).tail l21
  exact (P3.not_singleClass U3_oneVariable hone hreach P3_not_solvable).1

/-- **`B₃` is not a test of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`**: `right_shape` asks its first star to send
`0·X` to `0·r` and `2·X` to an instance of `2·(1·X)` with one substitution. -/
theorem B3_not_test : ¬ oitests FR r₁ B3 := fun h => by
  obtain ⟨-, -, -, -, hsol⟩ := right_shape h
  have g0 : Ground (idxTerm 0 : Term signature) := fun θ => subst_idxTerm θ 0
  obtain ⟨β, γ, h0, -, h2⟩ := hsol (idxTerm 0) (idxTerm 0) (dot (idxTerm 2) (dot (idxTerm 1) X))
    g0 g0 (plainTerm_idxTerm 0) (plainTerm_idxTerm 0) (oneVar_idx2 2 1).1
    ⟨Term.var, fun _ => dot (idxTerm 1) X, by rw [subst_var_self, subst_idx]⟩ 0 rfl
  have e0 := h0 0 _ rfl
  have e2 := h2 1 _ rfl
  rw [subst_idx] at e0 e2
  rw [subst_dot, subst_idxTerm, subst_idx] at e2
  have f := ((dot_inj e0).2).symm.trans (dot_inj e2).2
  exact dot_ne_branchTerm _ _ .right f.symm

/-- **The main star of `A₃` is a test of `X₀ ⊗ X₁`** (as `ProbeV0Obj.hT_O`, with
`(0·(0·X), 1·X)`): against members `+u₀(s₀)`, `+u₁(s₁)`, the ground `X := r` solves both links. -/
theorem A3main_test : oitests (.tensor (.atom 0) (.atom 1)) wL
    (mid false u0 (dot (idxTerm 0) (dot (idxTerm 0) X)) false u1 (dot (idxTerm 1) X)) := by
  let L := formulaSites (.tensor (.atom 0) (.atom 1)) wL
  let T := mid false u0 (dot (idxTerm 0) (dot (idxTerm 0) X)) false u1
    (dot (idxTerm 1) (X : Term signature))
  have pt₀ : PlainTerm (dot (idxTerm 0) (dot (idxTerm 0) (X : Term signature))) :=
    (oneVar_idx2 0 0).1
  have hne : u0 ≠ u1 := by decide
  have hTOU : OU L T := by
    have hN : T.SupportBelow 1 := fun n hn => by
      have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
    refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx <;>
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hy
      all_goals
        exact mid_dual (c₁ := false) (c₂ := false) hne pt₀ (plainTerm_idxX 1)
          (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx
      · exact .inl ⟨_, _, _, .inl rfl, pt₀, rfl⟩
      · exact .inl ⟨_, _, _, .inr rfl, plainTerm_idxX 1, rfl⟩
  have core : oneg L ((OΩ 0 u0).pretensor (OΩ 1 u1)) T := by
    refine ⟨hTOU, ?_⟩
    rintro _ ⟨m₀, m₁, h₀, h₁, rfl⟩
    obtain ⟨s₀, q₀, hS₀, -, hu₀⟩ := member_sideΩ h₀
    obtain ⟨s₁, q₁, hS₁, hn₁, hu₁⟩ := member_sideΩ h₁
    let g : Term signature := idxTerm 0
    have gg : Ground g := fun θ => subst_idxTerm θ 0
    obtain ⟨α₀, β₀, e₀⟩ := hu₀ (dot (idxTerm 0) (dot (idxTerm 0) g))
      (plain_idx 0 (plain_idx 0 (plainTerm_idxTerm 0)))
      ⟨Term.var, fun _ => dot (idxTerm 0) g, by rw [subst_var_self, subst_idx]⟩
    obtain ⟨α₁, β₁, e₁⟩ := hu₁ (dot (idxTerm 1) g) (plain_idx 1 (plainTerm_idxTerm 0))
      ⟨Term.var, fun _ => g, by rw [subst_var_self, subst_idx]⟩
    rw [ground_idx 0 (ground_idx 0 gg)] at e₀
    rw [ground_idx 1 gg] at e₁
    have hj : Term.subst β₀ s₀ = Term.subst (fun _ => g)
          (dot (idxTerm 0) (dot (idxTerm 0) X)) ∧
        Term.subst (fun _ => g) (dot (idxTerm 1) X) = Term.subst β₁ s₁ := by
      rw [subst_dot, subst_idxTerm, subst_idx, subst_idx]
      exact ⟨e₀.symm, e₁⟩
    have hglue := glue_oneClass (c₁ := false) (c₂ := false) hS₀ hS₁ hn₁ hne pt₀
      (plainTerm_idxX 1) h₀.1.1.1.choose_spec h₁.1.1.1.choose_spec hj
    exact OOneAt.of_equiv (X := m₀) (Y := T.disjointUnion m₁)
      ((RawConstellation.disjointUnion_assoc m₀ m₁ T).trans
        ((RawConstellation.PresentationEquiv.refl m₀).disjointUnion
          (RawConstellation.disjointUnion_comm m₁ T))).symm (fun _ h => h) hglue
  exact PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) _ core

/-- **`A₃` is a test of `(X₀ ⊗ X₁) ⅋ X₂`**: it lies in `T_{X₀⊗X₁} ⊙ T_{X₂}`. -/
theorem A3_test : oitests FL r₀ A3 := by
  have hOU : OU SA A3 := by
    have hN : A3.SupportBelow 2 := fun n hn => by rcases A3_occ hn with rfl | rfl <;> omega
    refine ⟨(noLinks_facts hN fun a b x y hx hy hd => ?_).1, A3_pre.loc⟩
    rcases A3_ref hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      rcases A3_ref hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      exact not_dual_same_sign (loc_ray A3_pre.loc hx).1 (loc_ray A3_pre.loc hy).1 hd
  have h2 : oitests (.atom 2) (child r₀ .right)
      (one false u2 (dot (idxTerm 2) (dot (idxTerm 1) X))) :=
    negS_testO (oneVar_idx2 2 1).1 ⟨Term.var, fun _ => dot (idxTerm 1) X,
      by rw [subst_var_self, subst_idx]⟩
  exact ⟨hOU, fun m hm => (hm.2 A3 (mem_biorthO hOU ⟨_, _, A3main_test, h2, rfl⟩)).symm⟩

end Joint

end TranscendentalSyntax.MLL.ProbeV0Nested
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.nested_osequent
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.nested_glue
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.left_shape
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.right_shape
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.mm_mem
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.kk_ground
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.gl_glue
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.preTest_of
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.U3_noClass
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.B3_not_test
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.A3_test
#print axioms TranscendentalSyntax.MLL.ProbeV0Nested.P3_not_solvable
