import Probe.V0Ident

/-!
# Probe (experiment only, #58 C3): no new links, and wire elimination, in `𝒰ᵒ`

Work in progress.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Contraction

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic ProbeV0Transport ProbeV0Ident LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples

/-! ## A. One extra ray -/

section AddRay

/-- **`R` with the ray `x` appended to its star `k`** (nothing changes if `k` does not occur). -/
def addRay (R : RawConstellation signature) (k : Nat) (x : Term signature) :
    RawConstellation signature :=
  fun j => if j = k then (R j).map fun s =>
    ⟨s.1 + 1, fun i => if h : i.val < s.1 then s.2 ⟨i.val, h⟩ else x⟩ else R j

variable {R : RawConstellation signature} {k : Nat} {x : Term signature}

theorem addRay_occ (j : Nat) : ((addRay R k x) j).isSome = (R j).isSome := by
  unfold addRay
  split
  · cases R j <;> rfl
  · rfl

theorem addRay_ref_ne {j : Nat} (hj : j ≠ k) (p : Nat) :
    (addRay R k x).rayRef j p = R.rayRef j p := by
  unfold RawConstellation.rayRef addRay
  simp only [hj, ↓reduceIte]

/-- The size of the star `k` (`0` if it does not occur). -/
def starSize (R : RawConstellation signature) (k : Nat) : Nat :=
  match R k with
  | some s => s.1
  | none => 0

theorem addRay_ref_new (hk : (R k).isSome) : (addRay R k x).rayRef k (starSize R k) = some x := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  unfold RawConstellation.rayRef addRay starSize
  simp only [↓reduceIte, hs, Option.map_some]
  simp

theorem addRay_ref_of {j p : Nat} {y : Term signature} (h : R.rayRef j p = some y) :
    (addRay R k x).rayRef j p = some y := by
  by_cases hj : j = k
  · subst hj
    unfold RawConstellation.rayRef at h ⊢
    unfold addRay
    simp only [↓reduceIte]
    cases hs : R j with
    | none => rw [hs] at h; cases h
    | some s =>
      rw [hs] at h
      simp only [Option.map_some]
      by_cases hp : p < s.1
      · simp only [hp, ↓reduceDIte] at h
        simp only [show p < s.1 + 1 by omega, hp, ↓reduceDIte]
        exact h
      · simp only [hp, ↓reduceDIte] at h
        cases h
  · rw [addRay_ref_ne hj]; exact h

theorem addRay_ref_cases {j p : Nat} {y : Term signature} (h : (addRay R k x).rayRef j p = some y) :
    R.rayRef j p = some y ∨ (j = k ∧ p = starSize R k ∧ (R k).isSome ∧ y = x) := by
  by_cases hj : j = k
  · subst hj
    unfold RawConstellation.rayRef at h ⊢
    unfold addRay at h
    simp only [↓reduceIte] at h
    unfold starSize
    cases hs : R j with
    | none => rw [hs] at h; cases h
    | some s =>
      rw [hs] at h
      simp only [Option.map_some] at h
      by_cases hp : p < s.1
      · simp only [show p < s.1 + 1 by omega, hp, ↓reduceDIte] at h
        left
        simp only [hp, ↓reduceDIte]
        exact h
      · by_cases hp' : p < s.1 + 1
        · simp only [hp', hp, ↓reduceDIte] at h
          right
          exact ⟨rfl, show p = s.1 by omega, rfl, (Option.some.inj h).symm⟩
        · simp only [hp', ↓reduceDIte] at h
          cases h
  · rw [addRay_ref_ne hj] at h; exact .inl h

theorem ref_starSize_none : R.rayRef k (starSize R k) = none := by
  unfold RawConstellation.rayRef starSize
  cases R k with
  | none => rfl
  | some s => simp

/-- **Appending to an even star commutes with the union.** -/
theorem addRay_union (A B : RawConstellation signature) (k : Nat) (x : Term signature) :
    addRay (A.disjointUnion B) (2 * k) x = (addRay A k x).disjointUnion B := by
  funext n
  unfold addRay RawConstellation.disjointUnion
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte]
    by_cases e : n = 2 * k
    · subst e
      simp [show 2 * k / 2 = k by omega]
    · have : n / 2 ≠ k := fun h => e (by omega)
      simp [e, this]
  · have : n ≠ 2 * k := by omega
    simp [hn, this]

theorem starSize_union (A B : RawConstellation signature) (k : Nat) :
    starSize (A.disjointUnion B) (2 * k) = starSize A k := by
  unfold starSize
  rw [RawConstellation.disjointUnion_even]

/-- **Appending to an odd star commutes with the union.** -/
theorem addRay_union_odd (A B : RawConstellation signature) (k : Nat) (x : Term signature) :
    addRay (A.disjointUnion B) (2 * k + 1) x = A.disjointUnion (addRay B k x) := by
  funext n
  unfold addRay RawConstellation.disjointUnion
  by_cases hn : n % 2 = 0
  · have : n ≠ 2 * k + 1 := by omega
    simp [hn, this]
  · simp only [hn, ↓reduceIte]
    by_cases e : n = 2 * k + 1
    · subst e
      simp [show (2 * k + 1) / 2 = k by omega]
    · have : n / 2 ≠ k := fun h => e (by omega)
      simp [e, this]

end AddRay

/-! ## B. A free extra ray changes nothing -/

section Free

variable {W T : RawConstellation signature} {k : Nat} {x : Term signature}

theorem glAdd_ref {n p : Nat} {y : Term signature}
    (h : (Gl (addRay W k x) T).rayRef n p = some y) :
    (Gl W T).rayRef n p = some y ∨ (n = 2 * k ∧ p = starSize W k ∧ (W k).isSome ∧ y = x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h ⊢
    rcases addRay_ref_cases h with h | ⟨e1, e2, e3, e4⟩
    · exact .inl h
    · exact .inr ⟨by omega, e2, e3, e4⟩
  · simp only [hn, ↓reduceIte] at h ⊢
    exact .inl h

theorem glAdd_ref_of {n p : Nat} {y : Term signature} (h : (Gl W T).rayRef n p = some y) :
    (Gl (addRay W k x) T).rayRef n p = some y := by
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte] at h ⊢
    exact addRay_ref_of h
  · simp only [hn, ↓reduceIte] at h ⊢
    exact h

theorem glAdd_new (hk : (W k).isSome) :
    (Gl (addRay W k x) T).rayRef (2 * k) (starSize W k) = some x :=
  (gl_refV (V := addRay W k x) (T := T) k _).trans (addRay_ref_new hk)

theorem gl_new_none : (Gl W T).rayRef (2 * k) (starSize W k) = none :=
  (gl_refV (V := W) (T := T) k _).trans ref_starSize_none

theorem glAdd_occ (n : Nat) : ((Gl (addRay W k x) T) n).isSome ↔ ((Gl W T) n).isSome := by
  show ((RawConstellation.disjointUnion _ _) n).isSome ↔ ((RawConstellation.disjointUnion _ _) n).isSome
  unfold RawConstellation.disjointUnion
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte, addRay_occ]
  · simp only [hn, ↓reduceIte]

theorem linkedRefs_up {a b : Nat × Nat} (h : (Gl W T).LinkedRefs selectStable a b) :
    (Gl (addRay W k x) T).LinkedRefs selectStable a b := by
  obtain ⟨v, w, ha, hb, hd⟩ := h
  exact ⟨v, w, glAdd_ref_of ha, glAdd_ref_of hb, hd⟩

theorem linked_up {i j : Nat} (h : (Gl W T).Linked selectStable i j) :
    (Gl (addRay W k x) T).Linked selectStable i j := by
  obtain ⟨r, s, hd⟩ := h
  exact RawConstellation.linked_of_rayRef (a := (i, r.index.val)) (b := (j, s.index.val))
    (glAdd_ref_of r.rayRef_eq) (glAdd_ref_of s.rayRef_eq) hd

/-- **The new ray is free**: no ray of `addRay W k x ⊎ T` is dual to it. -/
def FreeNew (W T : RawConstellation signature) (k : Nat) (x : Term signature) : Prop :=
  ∀ (b : Nat × Nat) (y : Term signature), (Gl (addRay W k x) T).rayRef b.1 b.2 = some y →
    ¬ Dual selectStable x y

theorem FreeNew.linkedRefs (hf : FreeNew W T k x) {a b : Nat × Nat}
    (h : (Gl (addRay W k x) T).LinkedRefs selectStable a b) :
    (Gl W T).LinkedRefs selectStable a b := by
  obtain ⟨v, w, ha, hb, hd⟩ := h
  rcases glAdd_ref ha with ha' | ⟨-, -, -, rfl⟩
  · rcases glAdd_ref hb with hb' | ⟨-, -, -, rfl⟩
    · exact ⟨v, w, ha', hb', hd⟩
    · exact absurd hd.symm (hf a v ha)
  · exact absurd hd (hf b w hb)

theorem FreeNew.atMostOnePartner (hf : FreeNew W T k x)
    (h : (Gl W T).AtMostOnePartner selectStable) :
    (Gl (addRay W k x) T).AtMostOnePartner selectStable :=
  RawConstellation.atMostOnePartner_iff_linked.mpr fun a b c hb hc =>
    RawConstellation.atMostOnePartner_iff_linked.mp h a b c (hf.linkedRefs hb) (hf.linkedRefs hc)

theorem FreeNew.acyclic (hf : FreeNew W T k x) (h : DependencyAcyclic (Gl W T) selectStable) :
    DependencyAcyclic (Gl (addRay W k x) T) selectStable :=
  DependencyAcyclic.of_sameRefs (fun _ _ v w ha hb hd => hf.linkedRefs ⟨v, w, ha, hb, hd⟩) h

theorem FreeNew.solved (hf : FreeNew W T k x) {κ : Nat → Nat → Term signature}
    (h : LinksSolvedByS (Gl W T) selectStable κ) :
    LinksSolvedByS (Gl (addRay W k x) T) selectStable κ := by
  intro i j r s hd
  obtain ⟨v, w, ha, hb, hd'⟩ := hf.linkedRefs (a := (i, r.index.val)) (b := (j, s.index.val))
    ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩
  have ev : v = r.value := Option.some.inj ((glAdd_ref_of ha).symm.trans r.rayRef_eq)
  have ew : w = s.value := Option.some.inj ((glAdd_ref_of hb).symm.trans s.rayRef_eq)
  obtain ⟨r', -, hr'v⟩ := RawConstellation.exists_ray_of_rayRef ha
  obtain ⟨s', -, hs'v⟩ := RawConstellation.exists_ray_of_rayRef hb
  have := h r' s' (by rw [hr'v, hs'v]; exact hd')
  rw [hr'v, hs'v, ev, ew] at this
  exact this

end Free

/-! ## C. Closure: a free extra ray keeps orthogonality

`W` is a typed twin of a generic side `G`, orthogonal to a test side `Y`. Appending to a star of
`W` a ray `!σℓ ℓ(q)` that unifies neither with `W`'s ray at `ℓ` nor with any ray of `Y` of the
sign `σℓ` at `ℓ` keeps `W ⊎ Y` one class: the links do not change, and `bridge` solves them. -/

section Closure

variable {S : StableSite → Prop} {σ : StableSite → Bool}

theorem closure_add {W G Y : RawConstellation signature}
    (hW : VSide W S σ) (hG : GenSide G S σ) (tw : Twin W G) (hY : PreTest Y S σ)
    (hGY : OOneAt S G Y) (hty : Typed W Y σ) (hWY : OOneAt S W Y)
    {k : Nat} {ℓ : StableSite} (hℓ : S ℓ) {q : Term signature} (hq : PlainTerm q)
    (hint : ∀ k' p m, W.rayRef k' p = some (ray (σ ℓ) ℓ m) → ¬ Unif q m)
    (hext : ∀ k' p s, Y.rayRef k' p = some (ray (σ ℓ) ℓ s) → ¬ Unif q s) :
    OOneAt S (addRay W k (ray (!σ ℓ) ℓ q)) Y := by
  have hloc : OLocated S (Gl (addRay W k (ray (!σ ℓ) ℓ q)) Y) := fun n p y hy => by
    rcases glAdd_ref hy with hy | ⟨-, -, -, rfl⟩
    · exact gl_loc hW hY n p y hy
    · exact .inl ⟨_, _, _, hℓ, hq, rfl⟩
  have hf : FreeNew W Y k (ray (!σ ℓ) ℓ q) := by
    intro b y hy hd
    rcases glAdd_ref hy with hy' | ⟨-, -, -, rfl⟩
    · obtain ⟨c, ℓ', t, s, -, -, -, -, e1, e2, hu⟩ :=
        dual_obj (L := S) (L' := S) (.inl ⟨_, _, _, hℓ, hq, rfl⟩) (gl_loc hW hY _ _ _ hy') hd
      obtain ⟨hc, rfl, rfl⟩ := ray_inj e1
      subst e2
      rw [← hc, Bool.not_not] at hy'
      rcases gl_ref hy' with ⟨-, hy''⟩ | ⟨-, hy''⟩
      · exact hint _ _ _ hy'' hu
      · exact hext _ _ _ hy'' hu
    · exact not_dual_self _ _ hd
  obtain ⟨hacG, hreachG⟩ := gen_tree hG hY hGY
  have hac : DependencyAcyclic (Gl W Y) selectStable :=
    DependencyAcyclic.of_sameRefs (twin_sameRefs hW hG tw hY) hacG
  have hreach : ∀ o o' : (Gl W Y).Occurrence, (Gl W Y).LinkReach selectStable o.val o'.val :=
    fun o o' => reach_mono (twin_linked hW hG tw hY hty)
      (hreachG ⟨o.val, twin_occ tw o.property⟩ ⟨o'.val, twin_occ tw o'.property⟩)
  obtain ⟨κ, hκ⟩ := (bridge hW hG tw hY hGY hty).mp hWY
  have hsol : LinksSolvedByS (Gl W Y) selectStable κ := gl_solved hW hY κ (Cons.solves hκ)
  obtain ⟨N, hN⟩ := hWY.1.1.1
  have hN' : (Gl (addRay W k (ray (!σ ℓ) ℓ q)) Y).SupportBelow N :=
    fun n hn => hN n ((glAdd_occ n).mp hn)
  have hone : (Gl (addRay W k (ray (!σ ℓ) ℓ q)) Y).AtMostOnePartner selectStable :=
    hf.atMostOnePartner (gl_partner hW hY)
  obtain ⟨⟨o, ho⟩⟩ := hWY.2.nonempty
  obtain ⟨hsc, hfin⟩ := tree_singleClass hN' hone (hf.solved hsol) (hf.acyclic hac)
    ((glAdd_occ o).mpr ho) (fun o' => reach_mono (fun i j h => linked_up h)
      (hreach ⟨o, ho⟩ ⟨o'.val, (glAdd_occ o'.val).mp o'.property⟩))
  exact ⟨⟨⟨⟨N, hN'⟩, hone, hfin⟩, hloc⟩, hsc⟩

end Closure

/-! ## D. Forcing: no ray of the wrong sign -/

section Forcing

/-- **Plain and ground**: coloured subterms become `X`, then every variable the ground `r`. -/
def gs (u : Term signature) : Term signature := Term.subst (fun _ => idxTerm 0) (strip u)

theorem gs_ground (u : Term signature) : Ground (gs u) :=
  ground_const (fun θ => subst_idxTerm θ 0) _

theorem gs_plain (u : Term signature) : PlainTerm (gs u) :=
  PlainTerm.subst_closed (strip_plain u) _ fun _ => plainTerm_idxTerm 0

theorem strip_of_plain {t : Term signature} (ht : PlainTerm t) : strip t = t := by
  induction ht with
  | var x => rfl
  | app f args _ ih =>
      change Term.app (.plain f) (fun i => strip (args i)) = Term.app (.plain f) args
      exact congrArg _ (funext ih)

theorem gs_subst {t : Term signature} (ht : PlainTerm t) (θ : Nat → Term signature) :
    gs (Term.subst θ t) = Term.subst (fun x => gs (θ x)) t := by
  unfold gs
  rw [strip_subst ht, SourceDualDescent.subst_subst]

theorem gs_fix {m : Term signature} (hp : PlainTerm m) (hg : Ground m) : gs m = m := by
  unfold gs
  rw [strip_of_plain hp, hg]

theorem ground_subst {θ : Nat → Term signature} (hθ : ∀ x, Ground (θ x)) (t : Term signature) :
    Ground (Term.subst θ t) := fun μ => by
  rw [SourceDualDescent.subst_subst]
  exact congrArg (fun f => Term.subst f t) (funext fun x => hθ x μ)

variable {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **A generic side adapts to any substitutions of the test side's stars**: `gen_cons` with a
family `τ` on the test side in place of the identity. -/
theorem gen_solve {G T : RawConstellation signature} (hG : GenSide G S σ) (hT : PreTest T S σ)
    (τ : Nat → Nat → Term signature) :
    ∃ κ : Nat → Nat → Term signature, (∀ k', κ (2 * k' + 1) = τ k') ∧
      ∀ (ℓ : StableSite) (k p k' p' v : Nat) (t : Term signature),
        G.rayRef k p = some (ray (σ ℓ) ℓ (.var v)) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) →
          κ (2 * k) v = Term.subst (τ k') t := by
  classical
  let part : StableSite → Term signature := fun ℓ =>
    if h : ∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t) then
      Term.subst (τ h.choose) h.choose_spec.choose_spec.choose
    else X
  let κG : Nat → Nat → Term signature := fun k v =>
    if h : ∃ ℓ p, G.rayRef k p = some (ray (σ ℓ) ℓ (.var v)) then part h.choose else .var v
  refine ⟨fun n => if n % 2 = 0 then κG (n / 2) else τ (n / 2), fun k' => ?_, ?_⟩
  · simp only [show (2 * k' + 1) % 2 ≠ 0 by omega, ↓reduceIte,
      show (2 * k' + 1) / 2 = k' by omega]
  · intro ℓ k p k' p' v t hv ht
    simp only [show 2 * k % 2 = 0 by omega, ↓reduceIte, show 2 * k / 2 = k by omega]
    have h1 : ∃ ℓ p, G.rayRef k p = some (ray (σ ℓ) ℓ (.var v)) := ⟨ℓ, p, hv⟩
    simp only [κG, h1, ↓reduceDIte]
    obtain ⟨p₁, hp₁⟩ := h1.choose_spec
    have := hG.lin hp₁ hv
    subst this
    rw [hv] at hp₁
    obtain ⟨-, hℓ, -⟩ := ray_inj (Option.some.inj hp₁)
    rw [← hℓ]
    have h2 : ∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t) := ⟨k', p', t, ht⟩
    simp only [part, h2, ↓reduceDIte]
    have h3 := h2.choose_spec.choose_spec.choose_spec
    generalize h2.choose_spec.choose_spec.choose = t₀ at h3 ⊢
    generalize h2.choose_spec.choose = q₀ at h3
    generalize h2.choose = k₀ at h3 ⊢
    have e := hT.uniq h3 ht
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [ht] at h3
    rw [(ray_inj (Option.some.inj h3)).2.2]

/-- The family on the test side's stars: `β` at the star `j₁`, the identity elsewhere, then
`gs` (plain and ground). -/
def tau (j₁ : Nat) (β : Nat → Term signature) (j' : Nat) (x : Nat) : Term signature :=
  gs (if j' = j₁ then β x else .var x)

theorem tau_self (j₁ : Nat) (β : Nat → Term signature) : tau j₁ β j₁ = fun x => gs (β x) :=
  funext fun x => by simp [tau]

theorem tau_ne {j₁ j' : Nat} (β : Nat → Term signature) (h : j' ≠ j₁) :
    tau j₁ β j' = fun x => gs (.var x) :=
  funext fun x => by simp [tau, h]

/-- **The forcing core.** `W` is a one-off of the generic side `G`, with the ground payload `m` at
its ray at `ℓ`, and both are orthogonal to the test side `Φ`. Suppose `Φ` has a ray of the sign
`σ ℓ` at `ℓ` (the *wrong* sign for a test side), with payload `q`. Solve `W ⊎ Φ` with the family
`τ` on `Φ`'s stars (ground, plain), and append to `W`'s star `k₀` the ray `!σℓ ℓ(q')`,
`q' = q[τ j]`. If that is still orthogonal to `Φ`, its only partner is `Φ`'s ray `q`, the family
still solves every link, so the union is acyclic; but `W ⊎ Φ` already joins the two stars, and the
new link closes a cycle (`cut_edge`). -/
theorem fl_core {G W Φ : RawConstellation signature} (hG : GenSide G S σ) (hΦ : PreTest Φ S σ)
    (hW : VSide W S σ) {k₀ p₀ : Nat} {ℓ : StableSite} {m : Term signature}
    (hm : Ground m) (hO : OneOff W G σ k₀ p₀ ℓ m) (hWΦ : OOneAt S W Φ)
    (τ : Nat → Nat → Term signature) (τg : ∀ j x, Ground (τ j x))
    (τp : ∀ j x, PlainTerm (τ j x))
    (τm : ∀ j₁ p₁ t, Φ.rayRef j₁ p₁ = some (ray (!σ ℓ) ℓ t) → Term.subst (τ j₁) t = m)
    {j pq : Nat} {q : Term signature} (hq : Φ.rayRef j pq = some (ray (σ ℓ) ℓ q))
    (hplus : OOneAt S (addRay W k₀ (ray (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ) : False := by
  obtain ⟨κ, hκodd, hκ⟩ := gen_solve hG hΦ τ
  have hpq : PlainTerm q := (loc_ray hΦ.loc hq).1
  have gq' : Ground (Term.subst (τ j) q) := ground_subst (τg j) q
  have pq' : PlainTerm (Term.subst (τ j) q) := PlainTerm.subst_closed hpq _ (τp j)
  -- `κ` solves the links of `W ⊎ Φ`
  have hsolW : LinksSolvedByS (Gl W Φ) selectStable κ := by
    refine gl_solved hW hΦ κ fun ℓ' k p k' p' w t hv ht _ => ?_
    by_cases e : (k, p) = (k₀, p₀)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [hO.at₀] at hv
      obtain ⟨-, rfl, rfl⟩ := ray_inj (Option.some.inj hv)
      rw [hm, hκodd, τm _ _ _ ht]
    · rw [hO.other k p e] at hv
      obtain ⟨ℓ'', v, e2⟩ := hG.var hv
      obtain ⟨-, rfl, rfl⟩ := ray_inj e2
      rw [hκodd]
      exact hκ _ k p k' p' v t hv ht
  -- `W ⊎ Φ` joins `W`'s star `k₀` to `Φ`'s star `j`
  have hk₀ : (W k₀).isSome := occ_of_rayRef hO.at₀
  have hreach := allReach hWΦ.1.1.1.choose_spec (gl_partner hW hΦ) hsolW hWΦ.2
    ⟨2 * k₀, gl_occV hk₀⟩ ⟨2 * j + 1, gl_occT (occ_of_rayRef hq)⟩
  -- the new ray and its partner
  have hx : (Gl (addRay W k₀ (ray (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).rayRef (2 * k₀)
      (starSize W k₀) = some (ray (!σ ℓ) ℓ (Term.subst (τ j) q)) := glAdd_new hk₀
  have hy : (Gl (addRay W k₀ (ray (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).rayRef (2 * j + 1) pq =
      some (ray (σ ℓ) ℓ q) := glAdd_ref_of ((gl_refT j pq).trans hq)
  have hxy : Dual selectStable (ray (!σ ℓ) ℓ (Term.subst (τ j) q)) (ray (σ ℓ) ℓ q) :=
    (dual_ray_iff pq' hpq).mpr ⟨rfl, rfl, Term.var, τ j, by rw [gq']⟩
  have hone : (Gl (addRay W k₀ (ray (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).AtMostOnePartner
      selectStable := hplus.1.1.2.1
  have huniq : ∀ (b : Nat × Nat) (y : Term signature),
      (Gl (addRay W k₀ (ray (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).rayRef b.1 b.2 = some y →
        Dual selectStable (ray (!σ ℓ) ℓ (Term.subst (τ j) q)) y → b = (2 * j + 1, pq) :=
    fun b y hb hd => RawConstellation.atMostOnePartner_iff_refs.mp hone
      (2 * k₀, starSize W k₀) b (2 * j + 1, pq) _ _ _ hx hb hy hd hxy
  -- `κ` still solves every link
  have hsol : LinksSolvedByS (Gl (addRay W k₀ (ray (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ)
      selectStable κ := by
    have key : ∀ (a : Nat × Nat) (y : Term signature),
        (Gl (addRay W k₀ (ray (!σ ℓ) ℓ (Term.subst (τ j) q))) Φ).rayRef a.1 a.2 = some y →
          Dual selectStable (ray (!σ ℓ) ℓ (Term.subst (τ j) q)) y →
            Term.subst (κ (2 * k₀)) (Term.underlying (ray (!σ ℓ) ℓ (Term.subst (τ j) q))) =
              Term.subst (κ a.1) (Term.underlying y) := by
      intro a y ha hd
      have e := huniq a y ha hd
      subst e
      rw [hy] at ha
      cases ha
      rw [subst_underlying_ray _ _ _ pq', subst_underlying_ray _ _ _ hpq, gq', hκodd]
    intro i i' r s hd
    rcases glAdd_ref r.rayRef_eq with hr | ⟨hi, -, -, hrv⟩
    · rcases glAdd_ref s.rayRef_eq with hs | ⟨hi', -, -, hsv⟩
      · obtain ⟨r', -, hr'v⟩ := RawConstellation.exists_ray_of_rayRef hr
        obtain ⟨s', -, hs'v⟩ := RawConstellation.exists_ray_of_rayRef hs
        have := hsolW r' s' (by rw [hr'v, hs'v]; exact hd)
        rwa [hr'v, hs'v] at this
      · rw [hsv] at hd ⊢
        subst hi'
        exact (key (i, r.index.val) r.value r.rayRef_eq hd.symm).symm
    · rw [hrv] at hd ⊢
      subst hi
      exact key (i', s.index.val) s.value s.rayRef_eq hd
  have hac := acyclic_of_singleClassS hplus.1.1.1.choose_spec hone hsol hplus.2
  refine cut_edge hac (Φ := Gl W Φ) (ea := (2 * k₀, starSize W k₀)) (eb := (2 * j + 1, pq))
    (fun _ _ v w ha hb hd => ⟨v, w, glAdd_ref_of ha, glAdd_ref_of hb, hd⟩) hx hy hxy
    (by show 2 * k₀ ≠ 2 * j + 1; omega)
    (fun a b v w ha hb _ => ⟨fun ⟨ea, _⟩ => ?_, fun ⟨_, eb⟩ => ?_⟩) hreach
  · subst ea
    rw [gl_new_none] at ha
    cases ha
  · subst eb
    rw [gl_new_none] at hb
    cases hb

/-- **No ray of the wrong sign.** A test side `Φ` orthogonal, for two distinct ground payloads
`m₀ ≠ m₁`, to a generic side and its one-off `W` with that payload at `ℓ`, and to every `W` with a
ground ray `!σℓ ℓ(q')`, `q' ≠ m`, appended to the one-off's star, has no ray of the sign `σ ℓ` at
`ℓ`. The payload `m` is chosen so that `q' ≠ m`: through the test side's own ray at `ℓ` when it
shares the star (`PreTest.free`), otherwise by avoiding one ground term. -/
theorem no_wrong_ray {Φ : RawConstellation signature} (hΦ : PreTest Φ S σ) {ℓ : StableSite}
    {m₀ m₁ : Term signature} (g₀ : Ground m₀) (g₁ : Ground m₁) (p₀ : PlainTerm m₀)
    (p₁ : PlainTerm m₁) (hne : m₀ ≠ m₁)
    (hfam : ∀ m, m = m₀ ∨ m = m₁ → ∃ (G W : RawConstellation signature) (k₀ p₀ : Nat),
      GenSide G S σ ∧ OOneAt S G Φ ∧ VSide W S σ ∧ OneOff W G σ k₀ p₀ ℓ m ∧ OOneAt S W Φ ∧
      ∀ q', PlainTerm q' → Ground q' → q' ≠ m → OOneAt S (addRay W k₀ (ray (!σ ℓ) ℓ q')) Φ)
    {j pq : Nat} {q : Term signature} (hq : Φ.rayRef j pq = some (ray (σ ℓ) ℓ q)) : False := by
  classical
  have pq : PlainTerm q := (loc_ray hΦ.loc hq).1
  by_cases hA : ∃ p₁ t, Φ.rayRef j p₁ = some (ray (!σ ℓ) ℓ t)
  · -- `Φ`'s own ray at `ℓ` shares the star `j`: any payload will do
    obtain ⟨p₁', t, ht⟩ := hA
    have pt : PlainTerm t := (loc_ray hΦ.loc ht).1
    obtain ⟨G, W, k₀, p₀', hG, hGΦ, hW, hO, hWΦ, hplus⟩ := hfam m₀ (.inl rfl)
    obtain ⟨α, β, hαβ⟩ := oneoff_typed hG hΦ hGΦ hW hO hWΦ hO.at₀ ht
    rw [g₀ α] at hαβ
    refine fl_core hG hΦ hW g₀ hO hWΦ (tau j β) (fun _ _ => gs_ground _)
      (fun _ _ => gs_plain _) (fun j₁ p₂ t' ht' => ?_) hq
      (hplus _ (PlainTerm.subst_closed pq _ fun _ => gs_plain _)
        (ground_subst (fun _ => gs_ground _) _) fun h => ?_)
    · have e := hΦ.uniq ht' ht
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rw [e1, e2] at ht'
      rw [e1]
      rw [ht] at ht'
      obtain ⟨-, -, e3⟩ := ray_inj (Option.some.inj ht')
      rw [← e3, tau_self, ← gs_subst pt β, ← hαβ, gs_fix p₀ g₀]
    · apply hΦ.free ht hq
      refine ⟨fun x => gs (β x), fun x => gs (β x), ?_⟩
      rw [← gs_subst pt β, ← hαβ, gs_fix p₀ g₀, ← h, tau_self]
  · -- otherwise choose `m` away from the ground image of `q`
    have hm : (if gs q = m₀ then m₁ else m₀) = m₀ ∨ (if gs q = m₀ then m₁ else m₀) = m₁ := by
      by_cases h : gs q = m₀ <;> simp [h]
    have hmq : gs q ≠ (if gs q = m₀ then m₁ else m₀) := by
      by_cases h : gs q = m₀
      · simp only [h, ↓reduceIte]; exact hne
      · simp only [h, ↓reduceIte]; exact h
    generalize hmdef : (if gs q = m₀ then m₁ else m₀) = m at hm hmq
    have gm : Ground m := by rcases hm with h | h <;> rw [h] <;> assumption
    have pm : PlainTerm m := by rcases hm with h | h <;> rw [h] <;> assumption
    obtain ⟨G, W, k₀, p₀', hG, hGΦ, hW, hO, hWΦ, hplus⟩ := hfam m hm
    obtain ⟨j₁, β, hj₁, hβ⟩ : ∃ (j₁ : Nat) (β : Nat → Term signature), j₁ ≠ j ∧
        ∀ j₂ p t, Φ.rayRef j₂ p = some (ray (!σ ℓ) ℓ t) → j₂ = j₁ ∧ Term.subst β t = m := by
      by_cases hB : ∃ j₁ p₁ t, Φ.rayRef j₁ p₁ = some (ray (!σ ℓ) ℓ t)
      · obtain ⟨j₁, p₁, t, ht⟩ := hB
        obtain ⟨α, β, hαβ⟩ := oneoff_typed hG hΦ hGΦ hW hO hWΦ hO.at₀ ht
        rw [gm α] at hαβ
        refine ⟨j₁, β, fun e => hA ⟨p₁, t, e ▸ ht⟩, fun j₂ p₂ t' ht' => ?_⟩
        have e := hΦ.uniq ht' ht
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [ht] at ht'
        obtain ⟨-, -, e3⟩ := ray_inj (Option.some.inj ht')
        exact ⟨rfl, e3 ▸ hαβ.symm⟩
      · exact ⟨j + 1, Term.var, by omega, fun j₂ p t ht => (hB ⟨j₂, p, t, ht⟩).elim⟩
    have hq' : Term.subst (tau j₁ β j) q = gs q := by
      rw [tau_ne β (Ne.symm hj₁), ← gs_subst pq, subst_var_self]
    refine fl_core hG hΦ hW gm hO hWΦ (tau j₁ β) (fun _ _ => gs_ground _)
      (fun _ _ => gs_plain _) (fun j₂ p t ht => ?_) hq
      (hplus _ (by rw [hq']; exact gs_plain _) (by rw [hq']; exact gs_ground _)
        (by rw [hq']; exact hmq))
    obtain ⟨e1, hβt⟩ := hβ j₂ p t ht
    have pt : PlainTerm t := (loc_ray hΦ.loc ht).1
    rw [e1, tau_self, ← gs_subst pt β, hβt, gs_fix pm gm]

end Forcing

/-! ## E. Membership of the extended one-off -/

section Membership

variable {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **The extended constellation is in `𝒰ᵒ`**: it has no link. -/
theorem OU_addRay {W : RawConstellation signature} (hW : VSide W S σ) (hU : OU S W) {k : Nat}
    {ℓ : StableSite} (hℓ : S ℓ) {q : Term signature} (hq : PlainTerm q)
    (hint : ∀ k' p m, W.rayRef k' p = some (ray (σ ℓ) ℓ m) → ¬ Unif q m) :
    OU S (addRay W k (ray (!σ ℓ) ℓ q)) := by
  obtain ⟨N, hN⟩ := hU.1.1
  have hN' : (addRay W k (ray (!σ ℓ) ℓ q)).SupportBelow N := fun n hn => by
    rw [addRay_occ] at hn; exact hN n hn
  have side : ∀ {a b : Nat × Nat} {y z : Term signature}, W.rayRef a.1 a.2 = some y →
      (addRay W k (ray (!σ ℓ) ℓ q)).rayRef b.1 b.2 = some z → ¬ Dual selectStable y z := by
    intro a b y z ha hb hd
    obtain ⟨ℓ₁, w₁, -, hw₁, rfl⟩ := hW.isRay ha
    rcases addRay_ref_cases hb with hb | ⟨-, -, -, rfl⟩
    · obtain ⟨ℓ₂, w₂, -, hw₂, rfl⟩ := hW.isRay hb
      obtain ⟨hb', rfl, -⟩ := (dual_ray_iff hw₁ hw₂).mp hd
      exact bool_ne_not _ hb'
    · obtain ⟨-, rfl, hu⟩ := (dual_ray_iff hw₁ hq).mp hd
      exact hint _ _ _ ha hu.symm
  refine ⟨(noLinks_facts hN' fun a b y z ha hb hd => ?_).1, fun n p y hy => ?_⟩
  · rcases addRay_ref_cases ha with ha | ⟨-, -, -, rfl⟩
    · exact side ha hb hd
    · rcases addRay_ref_cases hb with hb | ⟨-, -, -, rfl⟩
      · exact side hb ha hd.symm
      · exact not_dual_self _ _ hd
  · rcases addRay_ref_cases hy with hy | ⟨-, -, -, rfl⟩
    · obtain ⟨ℓ', w, hℓ', hw, rfl⟩ := hW.isRay hy
      exact .inl ⟨_, _, _, hℓ', hw, rfl⟩
    · exact .inl ⟨_, _, _, hℓ, hq, rfl⟩

/-- **Closure of an orthogonal under the extension**: if every `Y ∈ Z` is a test side with no ray
of the sign `σ ℓ` at `ℓ`, typed against `W`, and the one-off `W` and its generic twin are in
`Z^⊥`, so is `W` with a ray `!σℓ ℓ(q)` appended, when `q` does not unify with `W`'s ray at `ℓ`. -/
theorem closure_mem {Z : PreBehaviour signature} {W G : RawConstellation signature}
    (hW : VSide W S σ) (hG : GenSide G S σ) (tw : Twin W G) (hGZ : oneg S Z G)
    (hWZ : oneg S Z W) {ℓ : StableSite}
    (hZ : ∀ Y, Z Y → PreTest Y S σ ∧ ∀ k p s, Y.rayRef k p ≠ some (ray (σ ℓ) ℓ s))
    (hty : ∀ Y, Z Y → Typed W Y σ) {k : Nat} (hℓ : S ℓ) {q : Term signature}
    (hq : PlainTerm q) (hint : ∀ k' p m, W.rayRef k' p = some (ray (σ ℓ) ℓ m) → ¬ Unif q m) :
    oneg S Z (addRay W k (ray (!σ ℓ) ℓ q)) :=
  ⟨OU_addRay hW hWZ.1 hℓ hq hint, fun Y hY =>
    (closure_add hW hG tw (hZ Y hY).1 (hGZ.2 Y hY).symm (hty Y hY) (hWZ.2 Y hY).symm hℓ hq hint
      fun k' p s h _ => (hZ Y hY).2 k' p s h).symm⟩

/-- A ground payload does not unify with a different ground payload. -/
theorem not_unif_ground {q m : Term signature} (hq : Ground q) (hm : Ground m) (h : q ≠ m) :
    ¬ Unif q m := fun ⟨α, β, e⟩ => h (by rw [hq α, hm β] at e; exact e)

end Membership

/-! ## F. Ground payloads at every negative leaf -/

section Rich

/-- **`ℓ` is a leaf of `C` at `w` with the negative literal `Xᵢ^⊥`.** -/
def NegAt : Formula → SequentVertex → StableSite → Nat → Prop
  | .atom _, _, _, _ => False
  | .negAtom i, w, ℓ, j => ℓ = .address w ∧ j = i
  | .tensor a b, w, ℓ, j => NegAt a (child w .left) ℓ j ∨ NegAt b (child w .right) ℓ j
  | .par a b, w, ℓ, j => NegAt a (child w .left) ℓ j ∨ NegAt b (child w .right) ℓ j

theorem negAt_of_negLeaf : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    negLeaf C w ℓ = true → ∃ i, NegAt C w ℓ i
  | .atom _, _, _, h => by simp [negLeaf] at h
  | .negAtom i, w, ℓ, h => ⟨i, by simpa [negLeaf] using h, rfl⟩
  | .tensor a b, w, ℓ, h => by
      simp only [negLeaf, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨i, hi⟩ := negAt_of_negLeaf a _ ℓ h; exact ⟨i, .inl hi⟩
      · obtain ⟨i, hi⟩ := negAt_of_negLeaf b _ ℓ h; exact ⟨i, .inr hi⟩
  | .par a b, w, ℓ, h => by
      simp only [negLeaf, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨i, hi⟩ := negAt_of_negLeaf a _ ℓ h; exact ⟨i, .inl hi⟩
      · obtain ⟨i, hi⟩ := negAt_of_negLeaf b _ ℓ h; exact ⟨i, .inr hi⟩

theorem polOK_negAt {σ : StableSite → Bool} : ∀ (C : Formula) (w : SequentVertex), PolOK σ C w →
    ∀ ℓ i, NegAt C w ℓ i → σ ℓ = false
  | .atom _, _, _, _, _, h => h.elim
  | .negAtom _, _, h, _, _, ⟨rfl, _⟩ => h
  | .tensor a b, _, ⟨ha, hb⟩, ℓ, i, h => h.elim (polOK_negAt a _ ha ℓ i) (polOK_negAt b _ hb ℓ i)
  | .par a b, _, ⟨ha, hb⟩, ℓ, i, h => h.elim (polOK_negAt a _ ha ℓ i) (polOK_negAt b _ hb ℓ i)

theorem ground_idxTerm (n : Nat) : Ground (idxTerm n : Term signature) := fun θ => subst_idxTerm θ n

/-- **Every negative leaf carries every ground payload `i·c` in some witness** of the explicit
family `WitF` (unions at `⊗`, fusions at `⅋`; a ground payload is not renamed by a fusion). -/
theorem rich {σ : StableSite → Bool} : ∀ (C : Formula) (w : SequentVertex), PolOK σ C w →
    ∀ ℓ i, NegAt C w ℓ i → ∀ c, Ground c → PlainTerm c →
      ∃ W G k p, WitF C w W G ∧ W.rayRef k p = some (ray false ℓ (dot (idxTerm i) c))
  | .atom _, _, _, _, _, h, _, _, _ => h.elim
  | .negAtom i, w, _, ℓ, j, ⟨hℓ, hj⟩, c, gc, pc => by
      rw [hℓ, hj]
      refine ⟨one false (.address w) (dot (idxTerm i) c), one false (.address w) X, 0, 0,
        ⟨rfl, dot (idxTerm i) c, plain_idx i pc, negS_testO (plain_idx i pc) ?_, rfl⟩,
        one_ref00 false _ _⟩
      exact ⟨Term.var, fun _ => c, by rw [ground_idx i gc, subst_idx]⟩
  | .tensor a b, w, ⟨ha, hb⟩, ℓ, i, h, c, gc, pc => by
      rcases h with h | h
      · obtain ⟨W₁, G₁, k, p, hw, hr⟩ := rich a _ ha ℓ i h c gc pc
        obtain ⟨G₂, h₂⟩ := (iface_allF b _ hb).base
        exact ⟨_, _, 2 * k, p, ⟨W₁, G₁, G₂, G₂, hw, h₂, rfl, rfl⟩, (gl_refV k p).trans hr⟩
      · obtain ⟨W₂, G₂, k, p, hw, hr⟩ := rich b _ hb ℓ i h c gc pc
        obtain ⟨G₁, h₁⟩ := (iface_allF a _ ha).base
        exact ⟨_, _, 2 * k + 1, p, ⟨G₁, G₁, W₂, G₂, h₁, hw, rfl, rfl⟩, (gl_refT k p).trans hr⟩
  | .par a b, w, ⟨ha, hb⟩, ℓ, i, h, c, gc, pc => by
      have gm : Ground (dot (idxTerm i) c : Term signature) := ground_idx i gc
      rcases h with h | h
      · obtain ⟨W₁, G₁, k, p, hw, hr⟩ := rich a _ ha ℓ i h c gc pc
        obtain ⟨G₂, h₂⟩ := (iface_allF b _ hb).base
        obtain ⟨b', hb'⟩ := ((iface_allF b _ hb).gen h₂).2.occ_of (sites_nonempty b _)
        have hk : (G₁ k).isSome := ((((iface_allF a _ ha).mem hw).2.2).occ k).mp (occ_of_rayRef hr)
        refine ⟨_, _, 2 * k, p, ⟨W₁, G₁, G₂, G₂, k, b', hw, h₂, hk, hb', rfl, rfl⟩, ?_⟩
        rw [fuse_refXa hb' hr, ren_ray, ren_ground gm]
      · obtain ⟨W₂, G₂, k, p, hw, hr⟩ := rich b _ hb ℓ i h c gc pc
        obtain ⟨G₁, h₁⟩ := (iface_allF a _ ha).base
        obtain ⟨a', ha'⟩ := ((iface_allF a _ ha).gen h₁).2.occ_of (sites_nonempty a _)
        have hk : (G₂ k).isSome := ((((iface_allF b _ hb).mem hw).2.2).occ k).mp (occ_of_rayRef hr)
        refine ⟨_, _, 2 * a', sz G₁ a' + p, ⟨G₁, G₁, W₂, G₂, a', k, h₁, hw, ha', hk, rfl, rfl⟩, ?_⟩
        rw [fuse_refYb ha' hr, ren_ray, ren_ground gm]

/-- **The one-off members with a ground payload at a negative leaf**, with their generic twin. -/
theorem oneoff_ground {σ : StableSite → Bool} (C : Formula) (w : SequentVertex) (hp : PolOK σ C w)
    {ℓ : StableSite} {i : Nat} (h : NegAt C w ℓ i) {c : Term signature} (gc : Ground c)
    (pc : PlainTerm c) :
    ∃ G W k p, ointerp C w G ∧ GenSide G (formulaSites C w) σ ∧ ointerp C w W ∧
      VSide W (formulaSites C w) σ ∧ OneOff W G σ k p ℓ (dot (idxTerm i) c) := by
  obtain ⟨W', G, k, p, hw, hr⟩ := rich C w hp ℓ i h c gc pc
  have I := iface_allF C w hp
  rw [← polOK_negAt C w hp ℓ i h] at hr
  obtain ⟨W, mW, vW, oW⟩ := I.oneoff hw hr
  exact ⟨G, W, k, p, (I.gen hw).1, (I.gen hw).2, mW, vW, oW⟩

end Rich

/-! ## G. No negative ray on the positive side

At a leaf `ℓ` of `C` with a positive literal, the members of `⟦C⟧` carry no ray `−ℓ(·)`; at a
leaf with a negative literal, the tests carry none. (The other side may: tests of `Xᵢ` carry rays
`+ℓ(·)` of the member sign, `twoTest_mem`.) By induction on `C`: the atoms and the `⊗` step by
forcing (`no_wrong_ray`), the `⅋` step by duality (`ointerp_dual`). -/

section NoNegative

/-- **No ray `−ℓ(·)` in any element of `X`.** -/
def NFAt (X : PreBehaviour signature) (ℓ : StableSite) : Prop :=
  ∀ Φ, X Φ → ∀ k p q, Φ.rayRef k p ≠ some (ray false ℓ q)

/-- **For a formula**: at a positive leaf its members, at a negative leaf its tests, carry no
negative ray. -/
def NF (C : Formula) : Prop :=
  ∀ w, (∀ ℓ, formulaSites C w ℓ → negLeaf C w ℓ = false → NFAt (ointerp C w) ℓ) ∧
    (∀ ℓ, formulaSites C w ℓ → negLeaf C w ℓ = true → NFAt (oitests C w) ℓ)

theorem negAt_sites : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {i : Nat},
    NegAt C w ℓ i → formulaSites C w ℓ
  | .atom _, _, _, _, h => h.elim
  | .negAtom _, _, _, _, ⟨h, _⟩ => h
  | .tensor _ _, _, _, _, h => h.elim (fun h => .inl (negAt_sites h)) (fun h => .inr (negAt_sites h))
  | .par _ _, _, _, _, h => h.elim (fun h => .inl (negAt_sites h)) (fun h => .inr (negAt_sites h))

theorem negLeaf_of_negAt : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {i : Nat},
    NegAt C w ℓ i → negLeaf C w ℓ = true
  | .atom _, _, _, _, h => h.elim
  | .negAtom _, _, _, _, ⟨h, _⟩ => by simp [negLeaf, h]
  | .tensor _ _, _, _, _, h => by
      simp only [negLeaf, Bool.or_eq_true]
      exact h.elim (fun h => .inl (negLeaf_of_negAt h)) (fun h => .inr (negLeaf_of_negAt h))
  | .par _ _, _, _, _, h => by
      simp only [negLeaf, Bool.or_eq_true]
      exact h.elim (fun h => .inl (negLeaf_of_negAt h)) (fun h => .inr (negLeaf_of_negAt h))

theorem negLeaf_off (C : Formula) (w : SequentVertex) (ℓ : StableSite)
    (h : ¬ formulaSites C w ℓ) : negLeaf C w ℓ = false := by
  cases e : negLeaf C w ℓ
  · rfl
  · exact (h (negLeaf_sites C w ℓ e)).elim

theorem negLeaf_dual : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    formulaSites C w ℓ → negLeaf C.dual w ℓ = !negLeaf C w ℓ
  | .atom _, _, _, h => by simp [Formula.dual, negLeaf]; exact h
  | .negAtom _, _, _, h => by simp [Formula.dual, negLeaf]; exact h
  | .tensor a b, w, ℓ, h => by
      simp only [Formula.dual, negLeaf]
      rcases h with h | h
      · have h' : ¬ formulaSites b (child w .right) ℓ := formulaSites_apart a b w ℓ h
        rw [negLeaf_dual a _ ℓ h, negLeaf_off b _ ℓ h',
          negLeaf_off b.dual _ ℓ (by rw [formulaSites_dual]; exact h')]
        simp
      · have h' : ¬ formulaSites a (child w .left) ℓ := fun h'' => formulaSites_apart a b w ℓ h'' h
        rw [negLeaf_dual b _ ℓ h, negLeaf_off a _ ℓ h',
          negLeaf_off a.dual _ ℓ (by rw [formulaSites_dual]; exact h')]
        simp
  | .par a b, w, ℓ, h => by
      simp only [Formula.dual, negLeaf]
      rcases h with h | h
      · have h' : ¬ formulaSites b (child w .right) ℓ := formulaSites_apart a b w ℓ h
        rw [negLeaf_dual a _ ℓ h, negLeaf_off b _ ℓ h',
          negLeaf_off b.dual _ ℓ (by rw [formulaSites_dual]; exact h')]
        simp
      · have h' : ¬ formulaSites a (child w .left) ℓ := fun h'' => formulaSites_apart a b w ℓ h'' h
        rw [negLeaf_dual b _ ℓ h, negLeaf_off a _ ℓ h',
          negLeaf_off a.dual _ ℓ (by rw [formulaSites_dual]; exact h')]
        simp

/-- **The tests of the dual are the members**: `oitests C^⊥ w = ⟦C⟧_w`. -/
theorem oitests_dual (C : Formula) (w : SequentVertex) : oitests C.dual w = ointerp C w := by
  unfold oitests
  rw [ointerp_dual, formulaSites_dual]
  unfold oitests
  rw [oneg_oneg_ointerp]

theorem nf_dual {C : Formula} (h : NF C) : NF C.dual := fun w => by
  refine ⟨fun ℓ hℓ hn => ?_, fun ℓ hℓ hn => ?_⟩
  · rw [formulaSites_dual] at hℓ
    rw [negLeaf_dual C w ℓ hℓ] at hn
    rw [ointerp_dual]
    exact (h w).2 ℓ hℓ (by cases e : negLeaf C w ℓ <;> simp_all)
  · rw [formulaSites_dual] at hℓ
    rw [negLeaf_dual C w ℓ hℓ] at hn
    rw [oitests_dual]
    exact (h w).1 ℓ hℓ (by cases e : negLeaf C w ℓ <;> simp_all)

/-- **A union of two members of `𝒰ᵒ` at apart sites is in `𝒰ᵒ`.** -/
theorem OU_disjointUnion {SA SB : StableSite → Prop} {X Y : RawConstellation signature}
    (hX : OU SA X) (hY : OU SB Y) (hdis : ∀ ℓ, SA ℓ → ¬ SB ℓ) :
    OU (sitesUnion SA SB) (X.disjointUnion Y) := by
  have across : X.NoLinkAcross Y selectStable := fun r s => by
    have h1 := hX.2 _ _ _ r.rayRef_eq
    have h2 := hY.2 _ _ _ s.rayRef_eq
    exact ⟨fun hd => by
      obtain ⟨-, ℓ, -, -, hℓ, hℓ', -, -, -, -, -⟩ := dual_obj h1 h2 hd
      exact hdis ℓ hℓ hℓ', fun hd => by
      obtain ⟨-, ℓ, -, -, hℓ, hℓ', -, -, -, -, -⟩ := dual_obj h2 h1 hd
      exact hdis ℓ hℓ' hℓ⟩
  refine ⟨(baseUniverse_linearConstellations selectStable).disjointUnion across hX.1 hY.1,
    fun n p x hx => ?_⟩
  rcases gl_ref (V := X) (T := Y) hx with ⟨-, hx⟩ | ⟨-, hx⟩
  · exact (hX.2 _ _ _ hx).mono fun _ h => .inl h
  · exact (hY.2 _ _ _ hx).mono fun _ h => .inr h

/-- Two distinct ground payloads at the index `i`. -/
theorem two_payloads (i : Nat) :
    (dot (idxTerm i) (idxTerm 0) : Term signature) ≠ dot (idxTerm i) (idxTerm 1) := fun h =>
  absurd (idxTerm_injective (dot_inj h).2) (by decide)

theorem payload_cases {i : Nat} {m : Term signature}
    (hm : m = dot (idxTerm i) (idxTerm 0) ∨ m = dot (idxTerm i) (idxTerm 1)) :
    ∃ c, Ground c ∧ PlainTerm c ∧ m = dot (idxTerm i) c := by
  rcases hm with rfl | rfl
  · exact ⟨_, ground_idxTerm 0, plainTerm_idxTerm 0, rfl⟩
  · exact ⟨_, ground_idxTerm 1, plainTerm_idxTerm 1, rfl⟩

/-- **The forcing step through the dual side.** `ℓ` is a negative leaf of `D` with literal
`Xᵢ^⊥`, and `⟦D⟧_w = Z^⊥` where every element of `Z` is in `𝒰ᵒ` and carries no negative ray at
`ℓ`. Then no test of `D` carries one. The generic member of `D` and its one-offs with the ground
payloads `i·r`, `i·(l·r)` (`oneoff_ground`) are the vehicle side; extending them stays in `Z^⊥`
(`closure_mem`); `no_wrong_ray` concludes. -/
theorem nf_force (D : Formula) (w : SequentVertex) {ℓ : StableSite} {i : Nat}
    (hi : NegAt D w ℓ i) {Z : PreBehaviour signature}
    (hXZ : ointerp D w = oneg (formulaSites D w) Z)
    (hZ : ∀ Y, Z Y → OU (formulaSites D w) Y ∧ ∀ k p s, Y.rayRef k p ≠ some (ray false ℓ s)) :
    NFAt (oitests D w) ℓ := by
  intro Φ hΦ j pq q hq
  have hpol : PolOK (sg D w) D w := polOK_aux _ D w fun _ _ => rfl
  have hσ : sg D w ℓ = false := polOK_negAt D w hpol ℓ i hi
  have I := ifaceC D w
  have hpre := (I.tests hΦ).1
  have hS : formulaSites D w ℓ := negAt_sites hi
  refine no_wrong_ray hpre (ground_idx i (ground_idxTerm 0)) (ground_idx i (ground_idxTerm 1))
    (plain_idx i (plainTerm_idxTerm 0)) (plain_idx i (plainTerm_idxTerm 1)) (two_payloads i)
    (fun m hm => ?_) (show Φ.rayRef j pq = some (ray (sg D w ℓ) ℓ q) by rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := payload_cases hm
  obtain ⟨G, W, k, p, mG, gG, mW, vW, oW⟩ := oneoff_ground D w hpol hi gc pc
  refine ⟨G, W, k, p, gG, hΦ.2 G mG, vW, oW, hΦ.2 W mW, fun q' pq' gq' hne' => hΦ.2 _ ?_⟩
  have mGZ : oneg (formulaSites D w) Z G := hXZ ▸ mG
  have mWZ : oneg (formulaSites D w) Z W := hXZ ▸ mW
  have hpreZ : ∀ Y, Z Y → PreTest Y (formulaSites D w) (sg D w) := fun Y hY =>
    (I.tests (show oneg (formulaSites D w) (ointerp D w) Y by
      rw [hXZ]; exact mem_biorthO (hZ Y hY).1 hY)).1
  rw [hXZ]
  refine closure_mem vW gG oW.twin mGZ mWZ (fun Y hY => ⟨hpreZ Y hY, ?_⟩)
    (fun Y hY => oneoff_typed gG (hpreZ Y hY) (mGZ.2 Y hY).symm vW oW (mWZ.2 Y hY).symm) hS pq'
    (fun k' p' m' h => ?_)
  · rw [hσ]; exact (hZ Y hY).2
  · have e := vW.uniq h oW.at₀
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [oW.at₀] at h
    obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h)
    exact not_unif_ground gq' (ground_idx i gc) hne'

/-- **The atoms**: no member of `Ωᵒ_i` carries a negative ray. `nf_force` at `Xᵢ^⊥`, whose
interpretation is the orthogonal of the generators `[+ℓ(X)]`, `[+ℓ(i·Y)]`. -/
theorem nf_atom (i : Nat) : NF (.atom i) := fun w => by
  refine ⟨fun ℓ hℓ _ => ?_, fun ℓ _ hn => by simp [negLeaf] at hn⟩
  have hℓ' : ℓ = .address w := hℓ
  subst hℓ'
  have hZ : ∀ Y, gens i (.address w) Y → OU (formulaSites (.negAtom i) w) Y ∧
      ∀ k p s, Y.rayRef k p ≠ some (ray false (.address w) s) := fun Y hY =>
    ⟨gens_OU Y hY, fun k p s h => by
      rcases hY with rfl | rfl <;>
        exact absurd (ray_inj (unary_rayRef h).2.2).1 (by decide)⟩
  have h := nf_force (.negAtom i) w ⟨rfl, rfl⟩ (Z := gens i (.address w))
    (show oneg (addressSite w) (oneg (addressSite w) (oneg (addressSite w) (gens i _))) = _ from
      oneg3 _ _ gens_OU) hZ
  rw [show oitests (.negAtom i) w = ointerp (.atom i) w from oitests_dual (.atom i) w] at h
  exact h

/-- **The tests of `a ⊗ b` at a negative leaf of `a`**, by forcing: the generic member of `a`
and its one-offs, beside a generic member of `b`. -/
theorem nf_tests_tensor_left (a b : Formula) (w : SequentVertex) {ℓ : StableSite} {i : Nat}
    (hi : NegAt a (child w .left) ℓ i) (ha : NFAt (oitests a (child w .left)) ℓ) :
    NFAt (oitests (.tensor a b) w) ℓ := by
  intro Φ hΦ j pq q hq
  obtain ⟨pa, pb⟩ : PolOK (sg (.tensor a b) w) (.tensor a b) w := polOK_aux _ _ w fun _ _ => rfl
  have hσ : sg (.tensor a b) w ℓ = false := polOK_negAt (.tensor a b) w ⟨pa, pb⟩ ℓ i (.inl hi)
  have hpre := ((ifaceC (.tensor a b) w).tests hΦ).1
  have IA := iface_allF a _ pa
  have IB := iface_allF b _ pb
  have hdis := formulaSites_apart a b w
  have hΦZ : oneg (formulaSites (.tensor a b) w)
      ((ointerp a (child w .left)).pretensor (ointerp b (child w .right))) Φ := by
    have e : oitests (.tensor a b) w = oneg (formulaSites (.tensor a b) w)
        ((ointerp a (child w .left)).pretensor (ointerp b (child w .right))) := by
      show oneg _ (oneg _ (oneg _ _)) = _
      exact oneg3 _ _ fun Y ⟨Y₁, Y₂, h₁, h₂, e⟩ =>
        e ▸ OU_disjointUnion (ointerp_sub a _ Y₁ h₁) (ointerp_sub b _ Y₂ h₂) hdis
    rw [← e]; exact hΦ
  refine no_wrong_ray hpre (ground_idx i (ground_idxTerm 0)) (ground_idx i (ground_idxTerm 1))
    (plain_idx i (plainTerm_idxTerm 0)) (plain_idx i (plainTerm_idxTerm 1)) (two_payloads i)
    (fun m hm => ?_) (show Φ.rayRef j pq = some (ray (sg (.tensor a b) w ℓ) ℓ q) by rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := payload_cases hm
  obtain ⟨GA, WA, k, p, mGA, gGA, mWA, vWA, oWA⟩ := oneoff_ground a _ pa hi gc pc
  obtain ⟨GB, hGB⟩ := IB.base
  obtain ⟨mGB, gGB⟩ := IB.gen hGB
  refine ⟨GA.disjointUnion GB, WA.disjointUnion GB, 2 * k, p, gGA.union gGB hdis,
    hΦZ.2 _ ⟨GA, GB, mGA, mGB, rfl⟩, vside_union vWA gGB.vside hdis, oWA.unionL,
    hΦZ.2 _ ⟨WA, GB, mWA, mGB, rfl⟩, fun q' pq' gq' hne' => ?_⟩
  rw [addRay_union]
  refine hΦZ.2 _ ⟨_, GB, ?_, mGB, rfl⟩
  have hXZ : ointerp a (child w .left) =
      oneg (formulaSites a (child w .left)) (oitests a (child w .left)) :=
    (oneg_oneg_ointerp a _).symm
  rw [hXZ] at mGA mWA ⊢
  refine closure_mem vWA gGA oWA.twin mGA mWA
    (fun Y hY => ⟨(IA.tests hY).1, by rw [hσ]; exact ha Y hY⟩)
    (fun Y hY => oneoff_typed gGA (IA.tests hY).1 (mGA.2 Y hY).symm vWA oWA (mWA.2 Y hY).symm)
    (negAt_sites hi) pq' (fun k' p' m' h => ?_)
  have e := vWA.uniq h oWA.at₀
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [oWA.at₀] at h
  obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h)
  exact not_unif_ground gq' (ground_idx i gc) hne'

/-- **The tests of `a ⊗ b` at a negative leaf of `b`**, symmetrically. -/
theorem nf_tests_tensor_right (a b : Formula) (w : SequentVertex) {ℓ : StableSite} {i : Nat}
    (hi : NegAt b (child w .right) ℓ i) (hb : NFAt (oitests b (child w .right)) ℓ) :
    NFAt (oitests (.tensor a b) w) ℓ := by
  intro Φ hΦ j pq q hq
  obtain ⟨pa, pb⟩ : PolOK (sg (.tensor a b) w) (.tensor a b) w := polOK_aux _ _ w fun _ _ => rfl
  have hσ : sg (.tensor a b) w ℓ = false := polOK_negAt (.tensor a b) w ⟨pa, pb⟩ ℓ i (.inr hi)
  have hpre := ((ifaceC (.tensor a b) w).tests hΦ).1
  have IA := iface_allF a _ pa
  have IB := iface_allF b _ pb
  have hdis := formulaSites_apart a b w
  have hΦZ : oneg (formulaSites (.tensor a b) w)
      ((ointerp a (child w .left)).pretensor (ointerp b (child w .right))) Φ := by
    have e : oitests (.tensor a b) w = oneg (formulaSites (.tensor a b) w)
        ((ointerp a (child w .left)).pretensor (ointerp b (child w .right))) := by
      show oneg _ (oneg _ (oneg _ _)) = _
      exact oneg3 _ _ fun Y ⟨Y₁, Y₂, h₁, h₂, e⟩ =>
        e ▸ OU_disjointUnion (ointerp_sub a _ Y₁ h₁) (ointerp_sub b _ Y₂ h₂) hdis
    rw [← e]; exact hΦ
  refine no_wrong_ray hpre (ground_idx i (ground_idxTerm 0)) (ground_idx i (ground_idxTerm 1))
    (plain_idx i (plainTerm_idxTerm 0)) (plain_idx i (plainTerm_idxTerm 1)) (two_payloads i)
    (fun m hm => ?_) (show Φ.rayRef j pq = some (ray (sg (.tensor a b) w ℓ) ℓ q) by rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := payload_cases hm
  obtain ⟨GB, WB, k, p, mGB, gGB, mWB, vWB, oWB⟩ := oneoff_ground b _ pb hi gc pc
  obtain ⟨GA, hGA⟩ := IA.base
  obtain ⟨mGA, gGA⟩ := IA.gen hGA
  refine ⟨GA.disjointUnion GB, GA.disjointUnion WB, 2 * k + 1, p, gGA.union gGB hdis,
    hΦZ.2 _ ⟨GA, GB, mGA, mGB, rfl⟩, vside_union gGA.vside vWB hdis, oWB.unionR,
    hΦZ.2 _ ⟨GA, WB, mGA, mWB, rfl⟩, fun q' pq' gq' hne' => ?_⟩
  rw [addRay_union_odd]
  refine hΦZ.2 _ ⟨GA, _, mGA, ?_, rfl⟩
  have hXZ : ointerp b (child w .right) =
      oneg (formulaSites b (child w .right)) (oitests b (child w .right)) :=
    (oneg_oneg_ointerp b _).symm
  rw [hXZ] at mGB mWB ⊢
  refine closure_mem vWB gGB oWB.twin mGB mWB
    (fun Y hY => ⟨(IB.tests hY).1, by rw [hσ]; exact hb Y hY⟩)
    (fun Y hY => oneoff_typed gGB (IB.tests hY).1 (mGB.2 Y hY).symm vWB oWB (mWB.2 Y hY).symm)
    (negAt_sites hi) pq' (fun k' p' m' h => ?_)
  have e := vWB.uniq h oWB.at₀
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [oWB.at₀] at h
  obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h)
  exact not_unif_ground gq' (ground_idx i gc) hne'

/-- **The `⊗` step.** Members at a positive leaf through the dual (`nf_force` on `(a ⊗ b)^⊥`,
whose interpretation is the orthogonal of `⟦a⟧ ⊙ ⟦b⟧`); tests at a negative leaf directly. -/
theorem nf_tensor {a b : Formula} (ha : NF a) (hb : NF b) : NF (.tensor a b) := fun w => by
  have hdis := formulaSites_apart a b w
  refine ⟨fun ℓ hℓ hpos => ?_, fun ℓ hℓ hneg => ?_⟩
  · have hd : negLeaf (Formula.tensor a b).dual w ℓ = true := by
      rw [negLeaf_dual _ w ℓ hℓ, hpos]; rfl
    obtain ⟨i, hi⟩ := negAt_of_negLeaf _ w ℓ hd
    have hpos' : negLeaf a (child w .left) ℓ = false ∧ negLeaf b (child w .right) ℓ = false := by
      simpa [negLeaf] using hpos
    rw [← oitests_dual]
    refine nf_force _ w hi (Z := (ointerp a (child w .left)).pretensor (ointerp b (child w .right)))
      ?_ ?_
    · rw [ointerp_dual, formulaSites_dual]
      show oneg _ (oneg _ (oneg _ _)) = _
      exact oneg3 _ _ fun Y ⟨Y₁, Y₂, h₁, h₂, e⟩ =>
        e ▸ OU_disjointUnion (ointerp_sub a _ Y₁ h₁) (ointerp_sub b _ Y₂ h₂) hdis
    · rintro Y ⟨Y₁, Y₂, h₁, h₂, rfl⟩
      refine ⟨by rw [formulaSites_dual]
                 exact OU_disjointUnion (ointerp_sub a _ Y₁ h₁) (ointerp_sub b _ Y₂ h₂) hdis,
        fun k p s h => ?_⟩
      rcases gl_ref (V := Y₁) (T := Y₂) h with ⟨-, h⟩ | ⟨-, h⟩
      · rcases hℓ with hℓ | hℓ
        · exact (ha _).1 ℓ hℓ hpos'.1 Y₁ h₁ _ _ _ h
        · exact hdis ℓ (loc_ray (ointerp_sub a _ Y₁ h₁).2 h).2 hℓ
      · rcases hℓ with hℓ | hℓ
        · exact hdis ℓ hℓ (loc_ray (ointerp_sub b _ Y₂ h₂).2 h).2
        · exact (hb _).1 ℓ hℓ hpos'.2 Y₂ h₂ _ _ _ h
  · obtain ⟨i, hi⟩ := negAt_of_negLeaf _ w ℓ hneg
    rcases hi with hi | hi
    · exact nf_tests_tensor_left a b w hi ((ha _).2 ℓ (negAt_sites hi) (negLeaf_of_negAt hi))
    · exact nf_tests_tensor_right a b w hi ((hb _).2 ℓ (negAt_sites hi) (negLeaf_of_negAt hi))

/-- **For every formula and its dual**, by induction on the formula: the `⅋` step is the `⊗`
step of the dual (`nf_dual`). -/
theorem nf_all : ∀ C : Formula, NF C ∧ NF C.dual
  | .atom i => ⟨nf_atom i, nf_dual (nf_atom i)⟩
  | .negAtom i => ⟨nf_dual (nf_atom i), nf_atom i⟩
  | .tensor a b =>
      have h := nf_tensor (nf_all a).1 (nf_all b).1
      ⟨h, nf_dual h⟩
  | .par a b => by
      have h := nf_tensor (nf_all a).2 (nf_all b).2
      refine ⟨?_, h⟩
      have h' := nf_dual h
      rwa [show (Formula.tensor a.dual b.dual).dual = .par a b by
        simp only [Formula.dual, Formula.dual_dual]] at h'

/-- **Part A: no new links.** For every formula `C`, address `w`, leaf `ℓ`, test `T` and member
`M` of `C` at `w`, no ray of `T` of the member sign at `ℓ` and ray of `M` of the test sign at `ℓ`
coexist; in particular no such pair unifies. At a positive leaf `M` has no negative ray, at a
negative leaf `T` has none (`nf_all`). -/
theorem no_new_links (C : Formula) (w : SequentVertex) {T M : RawConstellation signature}
    (hT : oitests C w T) (hM : ointerp C w M) {ℓ : StableSite} (hℓ : formulaSites C w ℓ)
    {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (ray (sg C w ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (ray (!sg C w ℓ) ℓ s)) : False := by
  cases e : negLeaf C w ℓ
  · have := ((nf_all C).1 w).1 ℓ hℓ e M hM k' p' s
    simp only [sg, e, Bool.not_false, Bool.not_true] at hs
    exact this hs
  · have := ((nf_all C).1 w).2 ℓ hℓ e T hT k p t
    simp only [sg, e, Bool.not_true] at ht
    exact this ht

end NoNegative

/-! ## H. Right-sign pairs unify

The companion of Part A that the wire contraction needs: a test's ray at a leaf and a member's
ray there, with their own signs, always unify (`right_links`). By `forcing` twice at a positive
leaf `Xᵢ`: the test's payload unifies with `i·Y` (one-off member `[+ℓ(i·Y)]`), so `[−ℓ(t)]` is a
test of the atom and the one-off test with payload `t` forces the member's payload. The negative
leaves follow by duality. -/

section RightLinks

/-- **`ℓ` is the leaf of `C` at `w` carrying the literal `L`, placed at `v`.** -/
def LitAt : Formula → SequentVertex → StableSite → Formula → SequentVertex → Prop
  | .atom i, w, ℓ, L, v => L = .atom i ∧ v = w ∧ ℓ = .address w
  | .negAtom i, w, ℓ, L, v => L = .negAtom i ∧ v = w ∧ ℓ = .address w
  | .tensor a b, w, ℓ, L, v => LitAt a (child w .left) ℓ L v ∨ LitAt b (child w .right) ℓ L v
  | .par a b, w, ℓ, L, v => LitAt a (child w .left) ℓ L v ∨ LitAt b (child w .right) ℓ L v

/-- The sign of a literal's members. -/
def litSign : Formula → Bool
  | .negAtom _ => false
  | _ => true

theorem litAt_exists : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    formulaSites C w ℓ → ∃ L v, LitAt C w ℓ L v
  | .atom _, w, _, h => ⟨_, w, rfl, rfl, h⟩
  | .negAtom _, w, _, h => ⟨_, w, rfl, rfl, h⟩
  | .tensor a b, _, ℓ, h => h.elim
      (fun h => let ⟨L, v, h⟩ := litAt_exists a _ ℓ h; ⟨L, v, .inl h⟩)
      (fun h => let ⟨L, v, h⟩ := litAt_exists b _ ℓ h; ⟨L, v, .inr h⟩)
  | .par a b, _, ℓ, h => h.elim
      (fun h => let ⟨L, v, h⟩ := litAt_exists a _ ℓ h; ⟨L, v, .inl h⟩)
      (fun h => let ⟨L, v, h⟩ := litAt_exists b _ ℓ h; ⟨L, v, .inr h⟩)

theorem litAt_sites : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L : Formula}
    {v : SequentVertex}, LitAt C w ℓ L v → formulaSites C w ℓ
  | .atom _, _, _, _, _, ⟨_, _, h⟩ => h
  | .negAtom _, _, _, _, _, ⟨_, _, h⟩ => h
  | .tensor _ _, _, _, _, _, h => h.elim (fun h => .inl (litAt_sites h)) (fun h => .inr (litAt_sites h))
  | .par _ _, _, _, _, _, h => h.elim (fun h => .inl (litAt_sites h)) (fun h => .inr (litAt_sites h))

theorem litAt_negLeaf : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L : Formula}
    {v : SequentVertex}, LitAt C w ℓ L v → negLeaf C w ℓ = !litSign L
  | .atom _, _, _, _, _, ⟨rfl, _, _⟩ => rfl
  | .negAtom _, _, _, _, _, ⟨rfl, _, h⟩ => by simp [negLeaf, h, litSign]
  | .tensor a b, w, ℓ, _, _, h => by
      simp only [negLeaf]
      rcases h with h | h
      · rw [litAt_negLeaf h, negLeaf_off b _ ℓ (formulaSites_apart a b w ℓ (litAt_sites h))]
        simp
      · rw [litAt_negLeaf h,
          negLeaf_off a _ ℓ (fun h' => formulaSites_apart a b w ℓ h' (litAt_sites h))]
        simp
  | .par a b, w, ℓ, _, _, h => by
      simp only [negLeaf]
      rcases h with h | h
      · rw [litAt_negLeaf h, negLeaf_off b _ ℓ (formulaSites_apart a b w ℓ (litAt_sites h))]
        simp
      · rw [litAt_negLeaf h,
          negLeaf_off a _ ℓ (fun h' => formulaSites_apart a b w ℓ h' (litAt_sites h))]
        simp

theorem litAt_literal : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L : Formula}
    {v : SequentVertex}, LitAt C w ℓ L v → (∃ i, L = .atom i) ∨ ∃ i, L = .negAtom i
  | .atom _, _, _, _, _, ⟨rfl, _, _⟩ => .inl ⟨_, rfl⟩
  | .negAtom _, _, _, _, _, ⟨rfl, _, _⟩ => .inr ⟨_, rfl⟩
  | .tensor _ _, _, _, _, _, h => h.elim litAt_literal litAt_literal
  | .par _ _, _, _, _, _, h => h.elim litAt_literal litAt_literal

theorem litAt_dual : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L : Formula}
    {v : SequentVertex}, LitAt C w ℓ L v → LitAt C.dual w ℓ L.dual v
  | .atom _, _, _, _, _, ⟨rfl, h₁, h₂⟩ => ⟨rfl, h₁, h₂⟩
  | .negAtom _, _, _, _, _, ⟨rfl, h₁, h₂⟩ => ⟨rfl, h₁, h₂⟩
  | .tensor _ _, _, _, _, _, h => h.elim (fun h => .inl (litAt_dual h)) (fun h => .inr (litAt_dual h))
  | .par _ _, _, _, _, _, h => h.elim (fun h => .inl (litAt_dual h)) (fun h => .inr (litAt_dual h))

theorem polOK_litAt {σ : StableSite → Bool} : ∀ {C : Formula} {w : SequentVertex}, PolOK σ C w →
    ∀ {ℓ : StableSite} {L : Formula} {v : SequentVertex}, LitAt C w ℓ L v → σ ℓ = litSign L
  | .atom _, _, h, _, _, _, ⟨rfl, _, rfl⟩ => h
  | .negAtom _, _, h, _, _, _, ⟨rfl, _, rfl⟩ => h
  | .tensor _ _, _, ⟨ha, hb⟩, _, _, _, h => h.elim (polOK_litAt ha) (polOK_litAt hb)
  | .par _ _, _, ⟨ha, hb⟩, _, _, _, h => h.elim (polOK_litAt ha) (polOK_litAt hb)

theorem ren_ren (f g : Nat → Nat) (t : Term signature) : ren g (ren f t) = ren (fun x => g (f x)) t := by
  unfold ren
  rw [SourceDualDescent.subst_subst]
  rfl

theorem ren_id' (t : Term signature) : ren (fun x => x) t = t := subst_var_self t

/-- **Every payload of the leaf's literal appears in some witness**, up to a renaming of its
variables (fusions rename the two sides apart). -/
theorem rich_lit {σ : StableSite → Bool} : ∀ (C : Formula) (w : SequentVertex), PolOK σ C w →
    ∀ {ℓ : StableSite} {L : Formula} {v : SequentVertex}, LitAt C w ℓ L v →
      ∀ w', PlainTerm w' → ointerp L v (one (litSign L) ℓ w') →
        ∃ W G k p f, WitF C w W G ∧ W.rayRef k p = some (ray (litSign L) ℓ (ren f w'))
  | .atom i, w, _, _, _, _, ⟨rfl, rfl, rfl⟩, w', pw, mw =>
      ⟨_, _, 0, 0, fun x => x, ⟨rfl, w', pw, mw, rfl⟩, by rw [ren_id']; rfl⟩
  | .negAtom i, w, _, _, _, _, ⟨rfl, rfl, rfl⟩, w', pw, mw =>
      ⟨_, _, 0, 0, fun x => x, ⟨rfl, w', pw, mw, rfl⟩, by rw [ren_id']; rfl⟩
  | .tensor a b, w, ⟨ha, hb⟩, _, _, _, h, w', pw, mw => by
      rcases h with h | h
      · obtain ⟨W₁, G₁, k, p, f, hw, hr⟩ := rich_lit a _ ha h w' pw mw
        obtain ⟨G₂, h₂⟩ := (iface_allF b _ hb).base
        exact ⟨_, _, 2 * k, p, f, ⟨W₁, G₁, G₂, G₂, hw, h₂, rfl, rfl⟩, (gl_refV k p).trans hr⟩
      · obtain ⟨W₂, G₂, k, p, f, hw, hr⟩ := rich_lit b _ hb h w' pw mw
        obtain ⟨G₁, h₁⟩ := (iface_allF a _ ha).base
        exact ⟨_, _, 2 * k + 1, p, f, ⟨G₁, G₁, W₂, G₂, h₁, hw, rfl, rfl⟩, (gl_refT k p).trans hr⟩
  | .par a b, w, ⟨ha, hb⟩, _, _, _, h, w', pw, mw => by
      rcases h with h | h
      · obtain ⟨W₁, G₁, k, p, f, hw, hr⟩ := rich_lit a _ ha h w' pw mw
        obtain ⟨G₂, h₂⟩ := (iface_allF b _ hb).base
        obtain ⟨b', hb'⟩ := ((iface_allF b _ hb).gen h₂).2.occ_of (sites_nonempty b _)
        have hk : (G₁ k).isSome := ((((iface_allF a _ ha).mem hw).2.2).occ k).mp (occ_of_rayRef hr)
        refine ⟨_, _, 2 * k, p, fun x => evn (f x),
          ⟨W₁, G₁, G₂, G₂, k, b', hw, h₂, hk, hb', rfl, rfl⟩, ?_⟩
        rw [fuse_refXa hb' hr, ren_ray, ren_ren]
      · obtain ⟨W₂, G₂, k, p, f, hw, hr⟩ := rich_lit b _ hb h w' pw mw
        obtain ⟨G₁, h₁⟩ := (iface_allF a _ ha).base
        obtain ⟨a', ha'⟩ := ((iface_allF a _ ha).gen h₁).2.occ_of (sites_nonempty a _)
        have hk : (G₂ k).isSome := ((((iface_allF b _ hb).mem hw).2.2).occ k).mp (occ_of_rayRef hr)
        refine ⟨_, _, 2 * a', sz G₁ a' + p, fun x => odd (f x),
          ⟨G₁, G₁, W₂, G₂, a', k, h₁, hw, ha', hk, rfl, rfl⟩, ?_⟩
        rw [fuse_refYb ha' hr, ren_ray, ren_ren]

/-- **Forcing at a leaf**: a test's ray at `ℓ` unifies with every payload that the leaf's literal
admits for its members. -/
theorem force_leaf (C : Formula) (w : SequentVertex) {T : RawConstellation signature}
    (hT : oitests C w T) {ℓ : StableSite} {L : Formula} {v : SequentVertex} (h : LitAt C w ℓ L v)
    {w' : Term signature} (pw : PlainTerm w') (mw : ointerp L v (one (litSign L) ℓ w'))
    {k p : Nat} {t : Term signature} (ht : T.rayRef k p = some (ray (!sg C w ℓ) ℓ t)) :
    Unif w' t := by
  have hp : PolOK (sg C w) C w := polOK_aux _ C w fun _ _ => rfl
  have I := ifaceC C w
  have hpre := (I.tests hT).1
  obtain ⟨W', G, k₀, p₀, f, hw, hr⟩ := rich_lit C w hp h w' pw mw
  rw [← polOK_litAt hp h] at hr
  obtain ⟨W, mW, vW, oW⟩ := I.oneoff hw hr
  obtain ⟨mG, gG⟩ := I.gen hw
  exact unif_of_ren (forcing gG hpre (hT.2 G mG) vW oW (hT.2 W mW) ht)

theorem sg_dual (C : Formula) (w : SequentVertex) {ℓ : StableSite} (h : formulaSites C w ℓ) :
    sg C.dual w ℓ = !sg C w ℓ := by
  simp only [sg, negLeaf_dual C w ℓ h]

/-- **At a positive leaf, right-sign pairs unify.** -/
theorem right_links_pos (C : Formula) (w : SequentVertex) {T M : RawConstellation signature}
    (hT : oitests C w T) (hM : ointerp C w M) {ℓ : StableSite} {i : Nat} {v : SequentVertex}
    (h : LitAt C w ℓ (.atom i) v) {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (ray false ℓ t)) (hs : M.rayRef k' p' = some (ray true ℓ s)) :
    Unif t s := by
  have hσ : sg C w ℓ = true := by
    rw [sg, litAt_negLeaf h]; rfl
  have hℓv : ℓ = .address v := by
    clear hT hM ht hs hσ
    induction C generalizing w with
    | atom j => obtain ⟨-, rfl, rfl⟩ := h; rfl
    | negAtom j => obtain ⟨e, -, -⟩ := h; cases e
    | tensor a b iha ihb => exact h.elim (iha _) (ihb _)
    | par a b iha ihb => exact h.elim (iha _) (ihb _)
  -- the test's payload is a test payload of `Xᵢ`
  have hti : Unif (dot (idxTerm i) X) t :=
    force_leaf C w hT h (plainTerm_idxX i)
      (show OΩ i (.address v) (posS ℓ (dot (idxTerm i) X)) by rw [hℓv]; exact gens_memO _ (.inr rfl))
      (show T.rayRef k p = some (ray (!sg C w ℓ) ℓ t) by rw [hσ]; exact ht)
  have pt : PlainTerm t := (loc_ray hT.1.2 ht).1
  -- so the one-off test with payload `t` forces the member's payload
  have hM' : oitests C.dual w M := by rw [oitests_dual]; exact hM
  have hd := litAt_dual h
  have := force_leaf C.dual w hM' hd pt
    (show oneg (addressSite v) (OΩ i (.address v)) (one false ℓ t) by
      rw [hℓv]; exact negS_testO pt hti.symm)
    (show M.rayRef k' p' = some (ray (!sg C.dual w ℓ) ℓ s) by
      rw [sg_dual C w (litAt_sites h), hσ]; exact hs)
  exact this

/-- **Right-sign pairs unify**: for every test `T` and member `M` of `C` at `w` and every leaf
`ℓ`, `T`'s ray of the test sign and `M`'s ray of the member sign at `ℓ` unify. -/
theorem right_links (C : Formula) (w : SequentVertex) {T M : RawConstellation signature}
    (hT : oitests C w T) (hM : ointerp C w M) {ℓ : StableSite} (hℓ : formulaSites C w ℓ)
    {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (ray (!sg C w ℓ) ℓ t))
    (hs : M.rayRef k' p' = some (ray (sg C w ℓ) ℓ s)) : Unif t s := by
  obtain ⟨L, v, h⟩ := litAt_exists C w ℓ hℓ
  rcases litAt_literal h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hσ : sg C w ℓ = true := by rw [sg, litAt_negLeaf h]; rfl
    rw [hσ] at ht hs
    exact right_links_pos C w hT hM h ht hs
  · have hσ : sg C w ℓ = false := by rw [sg, litAt_negLeaf h]; rfl
    rw [hσ] at ht hs
    have hT' : ointerp C.dual w T := by rw [ointerp_dual]; exact hT
    have hM' : oitests C.dual w M := by rw [oitests_dual]; exact hM
    exact (right_links_pos C.dual w hM' hT' (litAt_dual h) hs ht).symm

end RightLinks

end TranscendentalSyntax.MLL.ProbeV0Contraction
