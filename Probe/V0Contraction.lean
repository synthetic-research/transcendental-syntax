import Probe.V0Coverage

/-!
# Probe (experiment only, #58 C3): no new links, and wire elimination, in `𝒰ᵒ`

The identity vehicle `V_C` of `⊢ C, C^⊥` has one wire `[σℓ ℓ(X), !σℓ ρℓ(X)]` per leaf `ℓ` of `C`
(`idVehicle`). For a test `T` of `C` and a test `B = ρ(M)` of `C^⊥` (`M` a member of `C`,
`V0Ident`'s `oitests_dual_reloc`), contracting the wires should turn `V_C ⊎ T ⊎ B` into `M ⊎ T`.

- **Part A, no new links** (`nf_all`, `no_new_links`). At a positive leaf the members of `⟦C⟧`
  carry no negative ray, at a negative leaf the tests carry none; so a test's member-sign ray and
  a member's test-sign ray never coexist at a leaf, and `M ⊎ T` has no link that the wires lose.
  By induction on `C`: the atoms and the `⊗` step by forcing (`no_wrong_ray`: a ray of the wrong
  sign, appended to a one-off generic member with a ground payload, `closure_add`,
  `oneoff_ground`, closes a cycle, `cut_edge`), the `⅋` step by duality.
- **Right-sign pairs unify** (`right_links`), by `forcing` twice (`force_leaf`, `rich_lit`).
- **Wire elimination, given per-star substitutions** (`wire_glue`). If `M ⊎ T` is one class
  with a family solving its links, `V ⊎ (T ⊎ B)` is one class: the wires' values extend the
  family (`wire_solved`), links become paths through wires (`lift_reach`), and closed walks
  project back (`wire_pair`, `wire_walk`, `wire_acyclic`).
- **Without the identification it fails** (`contraction_needs_identification`): a wire whose
  rays each have one partner, between `[−a(0·X)]` and `[+b(1·X)]`, beside a padding star, is one
  class, and three once contracted.
- **Part C, identity soundness given joint solvability** (`identity_osequent`): `V_C` is in
  `⟦⊢ C, C^⊥⟧ᵒ` for every `C` when the orthogonal test/member pairs of `C` are jointly solved
  (`JointlySolved`, not proved). Coverage is `V0Coverage`'s `identity_coverage`. For `Γn`,
  `idVehicle FL r₀ (swapRel 0 1) = typedN` (`idVehicle_FL`).

Scope: the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`), narrower than
ES2022's objective fragment after Def 2.2; counting classes, the library's ray-injective
execution, #292's linear base, stable sites. A reconstruction, not ES2022 Def 6.1, Def 6.13 or
Thm 6.14 as printed. The diagram-level wire contraction (without per-star substitutions) is not
proved here.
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

/-! ## I. Wires between two test sides

The vehicle `V` is a family of wires `[σℓ ℓ(X), !σℓ (r ℓ)(X)]`, one for each site `ℓ ∈ S₁`. On one
side a test side `T` at `S₁`; on the other `B` at `S₂ = r(S₁)`, which is a constellation `M` at
`S₁` relocated along `r`. Contracting the wires turns `V ⊎ (T ⊎ B)` into `M ⊎ T`. -/

section Wires

variable {S₁ S₂ : StableSite → Prop} {σ : StableSite → Bool} {r : StableSite → StableSite}

/-- **The star `k` of `V` is the wire at `ℓ`.** -/
def WireStar (V : RawConstellation signature) (S₁ : StableSite → Prop) (σ : StableSite → Bool)
    (r : StableSite → StableSite) (k : Nat) (ℓ : StableSite) : Prop :=
  S₁ ℓ ∧ V.rayRef k 0 = some (ray (σ ℓ) ℓ X) ∧ V.rayRef k 1 = some (ray (!σ ℓ) (r ℓ) X) ∧
    ∀ p, 2 ≤ p → V.rayRef k p = none

/-- **The wire frame.** -/
structure WireFrame (V T B M : RawConstellation signature) (S₁ S₂ : StableSite → Prop)
    (σ : StableSite → Bool) (r : StableSite → StableSite) : Prop where
  apart : ∀ ℓ, S₁ ℓ → ¬ S₂ ℓ
  rS : ∀ ℓ, S₁ ℓ → S₂ (r ℓ)
  rinj : ∀ ℓ ℓ', S₁ ℓ → S₁ ℓ' → r ℓ = r ℓ' → ℓ = ℓ'
  σr : ∀ ℓ, S₁ ℓ → σ (r ℓ) = !σ ℓ
  vside : VSide V (sitesUnion S₁ S₂) σ
  wires : ∀ k, (V k).isSome → ∃ ℓ, WireStar V S₁ σ r k ℓ
  cover : ∀ ℓ, S₁ ℓ → ∃ k, WireStar V S₁ σ r k ℓ
  test : PreTest T S₁ σ
  btest : PreTest B S₂ σ
  member : PreTest M S₁ (fun ℓ => !σ ℓ)
  occ : ∀ j, (B j).isSome ↔ (M j).isSome
  reloc : ∀ j q b ℓ t, S₁ ℓ →
    (B.rayRef j q = some (ray b (r ℓ) t) ↔ M.rayRef j q = some (ray b ℓ t))
  bsite : ∀ ℓ', S₂ ℓ' → ∃ ℓ, S₁ ℓ ∧ ℓ' = r ℓ

variable {V T B M : RawConstellation signature}

theorem WireStar.site {k : Nat} {ℓ ℓ' : StableSite} (h : WireStar V S₁ σ r k ℓ)
    (h' : WireStar V S₁ σ r k ℓ') : ℓ = ℓ' := by
  have e := h.2.1.symm.trans h'.2.1
  exact (ray_inj (Option.some.inj e)).2.1

/-- **The links of `M ⊎ T`**: a ray of `T` of its own sign `!σℓ` with a ray of `M` of its own sign
`σℓ`, at one site of `S₁` (`M ⊎ T` has `M` at even stars, `T` at odd ones). The wrong-sign
pairs are excluded by `hA` (Part A), the internal ones by `PreTest.free`. -/
theorem mt_link (F : WireFrame V T B M S₁ S₂ σ r) (hU : OLocated S₁ (M.disjointUnion T))
    (hA : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (!σ ℓ) ℓ s) → False)
    {a b : Nat × Nat} (h : (M.disjointUnion T).LinkedRefs selectStable a b) :
    ∃ ℓ j q t j' q' s, S₁ ℓ ∧ T.rayRef j q = some (ray (!σ ℓ) ℓ t) ∧
      M.rayRef j' q' = some (ray (σ ℓ) ℓ s) ∧
        ((a = (2 * j + 1, q) ∧ b = (2 * j', q')) ∨ (a = (2 * j', q') ∧ b = (2 * j + 1, q))) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  obtain ⟨c, ℓ, t₁, t₂, hℓ, -, -, -, rfl, rfl, hu⟩ := dual_obj (hU _ _ _ hx) (hU _ _ _ hy) hd
  have Mfree : ∀ {k p k' p' : Nat} {t s : Term signature},
      M.rayRef k p = some (ray (σ ℓ) ℓ t) → M.rayRef k' p' = some (ray (!σ ℓ) ℓ s) →
        ¬ Unif t s := fun h1 h2 => F.member.free (by rw [Bool.not_not]; exact h1) h2
  have hc : c = σ ℓ ∨ c = !σ ℓ := by cases c <;> cases σ ℓ <;> simp
  rcases gl_ref (V := M) (T := T) hx with ⟨ha, hx⟩ | ⟨ha, hx⟩ <;>
    rcases gl_ref (V := M) (T := T) hy with ⟨hb, hy⟩ | ⟨hb, hy⟩ <;>
    rcases hc with rfl | rfl
  · exact (Mfree hx hy hu).elim
  · rw [Bool.not_not] at hy
    exact (Mfree hy hx hu.symm).elim
  · exact ⟨ℓ, _, _, _, _, _, _, hℓ, hy, hx, .inr ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · rw [Bool.not_not] at hy
    exact (hA ℓ _ _ _ _ _ _ hℓ hy hx).elim
  · exact (hA ℓ _ _ _ _ _ _ hℓ hx hy).elim
  · rw [Bool.not_not] at hy
    exact ⟨ℓ, _, _, _, _, _, _, hℓ, hx, hy, .inl ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · exact (F.test.free hy hx hu.symm).elim
  · rw [Bool.not_not] at hy
    exact (F.test.free hx hy hu).elim

/-- **The site of the wire `k`.** -/
noncomputable def wsite (V : RawConstellation signature) (S₁ : StableSite → Prop)
    (σ : StableSite → Bool) (r : StableSite → StableSite) (k : Nat) : StableSite := by
  classical
  exact if h : ∃ ℓ, WireStar V S₁ σ r k ℓ then h.choose else .address (0, [])

theorem wsite_eq {k : Nat} {ℓ : StableSite} (h : WireStar V S₁ σ r k ℓ) :
    wsite V S₁ σ r k = ℓ := by
  have h' : ∃ ℓ, WireStar V S₁ σ r k ℓ := ⟨ℓ, h⟩
  unfold wsite
  simp only [h', ↓reduceDIte]
  exact h'.choose_spec.site h

/-- **The value of a wire's variable**: the payload of `T`'s ray at its site under `κ`, or else
`M`'s. -/
noncomputable def siteVal (T M : RawConstellation signature) (σ : StableSite → Bool)
    (κ : Nat → Nat → Term signature) (ℓ : StableSite) : Term signature := by
  classical
  exact if h : ∃ j q t, T.rayRef j q = some (ray (!σ ℓ) ℓ t) then
      Term.subst (κ (2 * h.choose + 1)) h.choose_spec.choose_spec.choose
    else if h' : ∃ j q s, M.rayRef j q = some (ray (σ ℓ) ℓ s) then
      Term.subst (κ (2 * h'.choose)) h'.choose_spec.choose_spec.choose
    else X

theorem siteVal_T {κ : Nat → Nat → Term signature} (hT : PreTest T S₁ σ) {j q : Nat}
    {ℓ : StableSite} {t : Term signature} (h : T.rayRef j q = some (ray (!σ ℓ) ℓ t)) :
    siteVal T M σ κ ℓ = Term.subst (κ (2 * j + 1)) t := by
  have h1 : ∃ j q t, T.rayRef j q = some (ray (!σ ℓ) ℓ t) := ⟨j, q, t, h⟩
  unfold siteVal
  simp only [h1, ↓reduceDIte]
  have h3 := h1.choose_spec.choose_spec.choose_spec
  generalize h1.choose_spec.choose_spec.choose = t₀ at h3 ⊢
  generalize h1.choose_spec.choose = q₀ at h3
  generalize h1.choose = j₀ at h3 ⊢
  have e := hT.uniq h3 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [h] at h3
  rw [(ray_inj (Option.some.inj h3)).2.2]

theorem siteVal_M (F : WireFrame V T B M S₁ S₂ σ r) {κ : Nat → Nat → Term signature}
    (hκ : LinksSolvedByS (M.disjointUnion T) selectStable κ)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s)
    {j q : Nat} {ℓ : StableSite} {s : Term signature} (hℓ : S₁ ℓ)
    (h : M.rayRef j q = some (ray (σ ℓ) ℓ s)) :
    siteVal T M σ κ ℓ = Term.subst (κ (2 * j)) s := by
  have ps : PlainTerm s := (loc_ray F.member.loc h).1
  by_cases hT1 : ∃ j q t, T.rayRef j q = some (ray (!σ ℓ) ℓ t)
  · obtain ⟨j₀, q₀, t₀, ht⟩ := hT1
    have pt : PlainTerm t₀ := (loc_ray F.test.loc ht).1
    rw [siteVal_T F.test ht]
    have hd : Dual selectStable (ray (!σ ℓ) ℓ t₀) (ray (σ ℓ) ℓ s) :=
      (dual_ray_iff pt ps).mpr ⟨rfl, rfl, hA' ℓ _ _ _ _ _ _ hℓ ht h⟩
    obtain ⟨r1, -, hv1⟩ := RawConstellation.exists_ray_of_rayRef
      ((gl_refT (V := M) (T := T) j₀ q₀).trans ht)
    obtain ⟨r2, -, hv2⟩ := RawConstellation.exists_ray_of_rayRef
      ((gl_refV (V := M) (T := T) j q).trans h)
    have := hκ r1 r2 (by rw [hv1, hv2]; exact hd)
    rw [hv1, hv2] at this
    exact payload_eq pt ps this
  · have h1 : ∃ j q s, M.rayRef j q = some (ray (σ ℓ) ℓ s) := ⟨j, q, s, h⟩
    unfold siteVal
    simp only [hT1, h1, ↓reduceDIte]
    have h3 := h1.choose_spec.choose_spec.choose_spec
    generalize h1.choose_spec.choose_spec.choose = s₀ at h3 ⊢
    generalize h1.choose_spec.choose = q₀ at h3
    generalize h1.choose = j₀ at h3 ⊢
    have e := F.member.uniq (ℓ := ℓ) (by rw [Bool.not_not]; exact h3)
      (by rw [Bool.not_not]; exact h)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [h] at h3
    rw [(ray_inj (Option.some.inj h3)).2.2]

/-- **The family on `V ⊎ (T ⊎ B)`**: the wire `k` takes the value of its site; `T`'s star `j`
(index `4j+1`) and `B`'s star `j` (index `4j+3`) take `κ` at `T`'s and `M`'s star `j` in `M ⊎ T`. -/
noncomputable def wireκ (V T M : RawConstellation signature) (S₁ : StableSite → Prop)
    (σ : StableSite → Bool) (r : StableSite → StableSite) (κ : Nat → Nat → Term signature) :
    Nat → Nat → Term signature :=
  fun n => if n % 2 = 0 then fun _ => siteVal T M σ κ (wsite V S₁ σ r (n / 2))
    else if (n / 2) % 2 = 0 then κ (2 * (n / 4) + 1) else κ (2 * (n / 4))

theorem wireStar_cases (F : WireFrame V T B M S₁ S₂ σ r) {k p : Nat}
    {w : Term signature} {ℓ' : StableSite} (hv : V.rayRef k p = some (ray (σ ℓ') ℓ' w)) :
    ∃ ℓ, WireStar V S₁ σ r k ℓ ∧ w = X ∧
      ((p = 0 ∧ ℓ' = ℓ) ∨ (p = 1 ∧ ℓ' = r ℓ)) := by
  obtain ⟨ℓ, hw⟩ := F.wires k (occ_of_rayRef hv)
  refine ⟨ℓ, hw, ?_⟩
  obtain ⟨-, h0, h1, h2⟩ := hw
  rcases Nat.lt_or_ge p 2 with hp | hp
  · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · rw [h0] at hv
      obtain ⟨-, rfl, rfl⟩ := ray_inj (Option.some.inj hv)
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · rw [h1] at hv
      obtain ⟨-, rfl, rfl⟩ := ray_inj (Option.some.inj hv)
      exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  · rw [h2 p hp] at hv; cases hv

/-- **`κ` on `M ⊎ T` solves the wired union**, through the wires' values. -/
theorem wire_solved (F : WireFrame V T B M S₁ S₂ σ r) {κ : Nat → Nat → Term signature}
    (hκ : LinksSolvedByS (M.disjointUnion T) selectStable κ)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s) :
    LinksSolvedByS (Gl V (T.disjointUnion B)) selectStable (wireκ V T M S₁ σ r κ) := by
  have hY : PreTest (T.disjointUnion B) (sitesUnion S₁ S₂) σ :=
    PreTest.union F.test F.btest (fun ℓ h₁ h₂ => F.apart ℓ h₁ h₂) fun _ h => h
  have key : ∀ (s : StableSite) (k p k' p' : Nat) (w t : Term signature),
      V.rayRef k p = some (ray (σ s) s w) →
        (T.disjointUnion B).rayRef k' p' = some (ray (!σ s) s t) → Unif w t →
          Term.subst (wireκ V T M S₁ σ r κ (2 * k)) w =
            Term.subst (wireκ V T M S₁ σ r κ (2 * k' + 1)) t := by
    intro s k p k' p' w t hv ht _
    obtain ⟨ℓ, hw, rfl, hp⟩ := wireStar_cases F hv
    have hl : wireκ V T M S₁ σ r κ (2 * k) = fun _ => siteVal T M σ κ ℓ := by
      unfold wireκ
      simp only [show 2 * k % 2 = 0 by omega, ↓reduceIte, show 2 * k / 2 = k by omega, wsite_eq hw]
    rw [hl]
    show siteVal T M σ κ ℓ = _
    rcases gl_ref (V := T) (T := B) ((gl_refT (V := V) (T := T.disjointUnion B) k' p').symm.trans
        ((gl_refT k' p').trans ht)) with ⟨hk', ht'⟩ | ⟨hk', ht'⟩
    · -- a ray of `T`: the wire's first end
      rcases hp with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
      · rw [hs] at ht'
        rw [siteVal_T F.test ht']
        unfold wireκ
        simp only [show (2 * k' + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * k' + 1) / 2 % 2 = 0 by omega, show (2 * k' + 1) / 4 = k' / 2 by omega]
      · rw [hs] at ht'
        exact (F.apart _ (loc_ray F.test.loc ht').2 (F.rS ℓ hw.1)).elim
    · -- a ray of `B`: the wire's second end
      rcases hp with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
      · rw [hs] at ht'
        exact (F.apart ℓ hw.1 (loc_ray F.btest.loc ht').2).elim
      · rw [hs, F.σr ℓ hw.1, Bool.not_not] at ht'
        rw [siteVal_M F hκ hA' hw.1 ((F.reloc _ _ _ _ _ hw.1).mp ht')]
        unfold wireκ
        simp only [show (2 * k' + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show ¬ ((2 * k' + 1) / 2 % 2 = 0) by omega, show (2 * k' + 1) / 4 = k' / 2 by omega]
  intro i j r₁ r₂ hd
  exact gl_solved F.vside hY _ key r₁ r₂ hd

/-- **`M ⊎ T`'s stars in the wired union**: `M`'s star `j` (at `2j`) is `B`'s star `j` (at
`4j+3`), `T`'s star `j` (at `2j+1`) is at `4j+1`. -/
def upIdx (n : Nat) : Nat := if n % 2 = 0 then 4 * (n / 2) + 3 else 4 * (n / 2) + 1

/-- **And back**, for the stars of `T ⊎ B` in the wired union. -/
def downIdx (n : Nat) : Nat := if n % 4 = 1 then 2 * (n / 4) + 1 else 2 * (n / 4)

theorem refT (j q : Nat) :
    (Gl V (T.disjointUnion B)).rayRef (4 * j + 1) q = T.rayRef j q := by
  rw [show 4 * j + 1 = 2 * (2 * j) + 1 by omega, gl_refT, gl_refV]

theorem refB (j q : Nat) :
    (Gl V (T.disjointUnion B)).rayRef (4 * j + 3) q = B.rayRef j q := by
  rw [show 4 * j + 3 = 2 * (2 * j + 1) + 1 by omega, gl_refT, gl_refT]

/-- **A link of `M ⊎ T` is a path through its wire** in `V ⊎ (T ⊎ B)`. -/
theorem lift_link (F : WireFrame V T B M S₁ S₂ σ r) (hU : OLocated S₁ (M.disjointUnion T))
    (hA : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (!σ ℓ) ℓ s) → False)
    {a b : Nat × Nat} (h : (M.disjointUnion T).LinkedRefs selectStable a b) :
    (Gl V (T.disjointUnion B)).LinkReach selectStable (upIdx a.1) (upIdx b.1) := by
  have hY : PreTest (T.disjointUnion B) (sitesUnion S₁ S₂) σ :=
    PreTest.union F.test F.btest (fun ℓ h₁ h₂ => F.apart ℓ h₁ h₂) fun _ h => h
  obtain ⟨ℓ, j, q, t, j', q', s, hℓ, ht, hs, hab⟩ := mt_link F hU hA h
  obtain ⟨k, -, h0, h1, -⟩ := F.cover ℓ hℓ
  have pt := (loc_ray F.test.loc ht).1
  have ps := (loc_ray F.member.loc hs).1
  have hB : B.rayRef j' q' = some (ray (σ ℓ) (r ℓ) s) := (F.reloc _ _ _ _ _ hℓ).mpr hs
  have l1 : (Gl V (T.disjointUnion B)).Linked selectStable (2 * (2 * j) + 1) (2 * k) :=
    gl_link' F.vside hY h0 ((gl_refV (V := T) (T := B) j q).trans ht) (unif_X t)
  have l2 : (Gl V (T.disjointUnion B)).Linked selectStable (2 * k) (2 * (2 * j' + 1) + 1) :=
    gl_link F.vside hY (ℓ := r ℓ) (by rw [F.σr ℓ hℓ]; exact h1)
      ((gl_refT (V := T) (T := B) j' q').trans (by rw [F.σr ℓ hℓ, Bool.not_not]; exact hB))
      (unif_X s)
  have path : (Gl V (T.disjointUnion B)).LinkReach selectStable (4 * j + 1) (4 * j' + 3) := by
    have := (RawConstellation.LinkReach.single l1).tail l2
    rwa [show 2 * (2 * j) + 1 = 4 * j + 1 by omega,
      show 2 * (2 * j' + 1) + 1 = 4 * j' + 3 by omega] at this
  have u1 : upIdx (2 * j + 1) = 4 * j + 1 := by
    unfold upIdx; simp only [show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte]; omega
  have u2 : upIdx (2 * j') = 4 * j' + 3 := by
    unfold upIdx; simp only [show 2 * j' % 2 = 0 by omega, ↓reduceIte]; omega
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [u1, u2]; exact path
  · rw [u1, u2]; exact path.symm

/-- **Reaching in `M ⊎ T` lifts to the wired union.** -/
theorem lift_reach (F : WireFrame V T B M S₁ S₂ σ r) (hU : OLocated S₁ (M.disjointUnion T))
    (hA : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (!σ ℓ) ℓ s) → False)
    {o o' : Nat} (h : (M.disjointUnion T).LinkReach selectStable o o') :
    (Gl V (T.disjointUnion B)).LinkReach selectStable (upIdx o) (upIdx o') := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih =>
      obtain ⟨r₁, s₁, hd⟩ := hl
      exact ih.trans (lift_link F hU hA (a := (_, r₁.index.val)) (b := (_, s₁.index.val))
        ⟨_, _, r₁.rayRef_eq, s₁.rayRef_eq, hd⟩)

/-- **Every star of the wired union reaches a star of `M ⊎ T`**: a star of `T ⊎ B` is one, and a
wire is linked to one by coverage. -/
theorem reach_base (F : WireFrame V T B M S₁ S₂ σ r)
    (hcov : ∀ ℓ, S₁ ℓ → (∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t)) ∨
      ∃ k p s, M.rayRef k p = some (ray (σ ℓ) ℓ s))
    (o : (Gl V (T.disjointUnion B)).Occurrence) :
    ∃ o₀ : (M.disjointUnion T).Occurrence,
      (Gl V (T.disjointUnion B)).LinkReach selectStable o.val (upIdx o₀.val) := by
  have hY : PreTest (T.disjointUnion B) (sitesUnion S₁ S₂) σ :=
    PreTest.union F.test F.btest (fun ℓ h₁ h₂ => F.apart ℓ h₁ h₂) fun _ h => h
  have u1 : ∀ j, upIdx (2 * j + 1) = 4 * j + 1 := fun j => by
    unfold upIdx; simp only [show (2 * j + 1) % 2 ≠ 0 by omega, ↓reduceIte]; omega
  have u2 : ∀ j, upIdx (2 * j) = 4 * j + 3 := fun j => by
    unfold upIdx; simp only [show 2 * j % 2 = 0 by omega, ↓reduceIte]; omega
  obtain ⟨n, hn⟩ := o
  rcases gl_occ (V := V) (T := T.disjointUnion B) hn with ⟨e, hk⟩ | ⟨e, hk⟩
  · -- a wire
    obtain ⟨ℓ, hℓ, h0, h1, -⟩ := F.wires _ hk
    rcases hcov ℓ hℓ with ⟨j, q, t, ht⟩ | ⟨j, q, s, hs⟩
    · refine ⟨⟨2 * j + 1, by rw [occ_odd]; exact occ_of_rayRef ht⟩, ?_⟩
      have := gl_link F.vside hY h0 ((gl_refV (V := T) (T := B) j q).trans ht) (unif_X t)
      rw [show 2 * (n / 2) = n by omega] at this
      rw [u1]
      rw [show 2 * (2 * j) + 1 = 4 * j + 1 by omega] at this
      exact .single this
    · have hB : B.rayRef j q = some (ray (σ ℓ) (r ℓ) s) := (F.reloc _ _ _ _ _ hℓ).mpr hs
      refine ⟨⟨2 * j, by rw [occ_even]; exact occ_of_rayRef hs⟩, ?_⟩
      have := gl_link F.vside hY (ℓ := r ℓ) (by rw [F.σr ℓ hℓ]; exact h1)
        ((gl_refT (V := T) (T := B) j q).trans (by rw [F.σr ℓ hℓ, Bool.not_not]; exact hB))
        (unif_X s)
      rw [show 2 * (n / 2) = n by omega, show 2 * (2 * j + 1) + 1 = 4 * j + 3 by omega] at this
      rw [u2]
      exact .single this
  · -- a star of `T ⊎ B`
    rcases gl_occ (V := T) (T := B) hk with ⟨e', hk'⟩ | ⟨e', hk'⟩
    · refine ⟨⟨2 * (n / 2 / 2) + 1, by rw [occ_odd]; exact hk'⟩, ?_⟩
      rw [u1, show 4 * (n / 2 / 2) + 1 = n by omega]
      exact .refl
    · refine ⟨⟨2 * (n / 2 / 2), by rw [occ_even]; exact (F.occ _).mp hk'⟩, ?_⟩
      rw [u2, show 4 * (n / 2 / 2) + 3 = n by omega]
      exact .refl

/-- **The wired union is bipartite**: every traversal joins a wire (even) and a star of `T ⊎ B`
(odd). -/
theorem wire_bip (F : WireFrame V T B M S₁ S₂ σ r)
    (d : DependencyDart (Gl V (T.disjointUnion B)) selectStable) :
    (d.tail % 2 = 0 ∧ d.head % 2 = 1) ∨ (d.tail % 2 = 1 ∧ d.head % 2 = 0) := by
  have hY : PreTest (T.disjointUnion B) (sitesUnion S₁ S₂) σ :=
    PreTest.union F.test F.btest (fun ℓ h₁ h₂ => F.apart ℓ h₁ h₂) fun _ h => h
  rcases gl_links F.vside hY d.linkedRefs with H | H
  · exact .inl (vt_parity H)
  · exact .inr ⟨(vt_parity H).2, (vt_parity H).1⟩

/-- **The second traversal leaves by the ray the first arrived by only to go back**, with at most
one partner. -/
theorem back_of_ref {R : RawConstellation signature} (hone : R.AtMostOnePartner selectStable)
    {u v : DependencyDart R selectStable} (h : v.tailRef = u.headRef) : v.headRef = u.tailRef := by
  obtain ⟨x, y, hx, hy, hd⟩ := u.linkedRefs
  obtain ⟨y', z, hy', hz, hd'⟩ := v.linkedRefs
  rw [h, hy] at hy'
  cases hy'
  exact (RawConstellation.atMostOnePartner_iff_refs.mp hone u.headRef u.tailRef v.headRef _ _ _
    hy hx hz hd.symm hd').symm

/-- **A wire passed through projects to a link of `M ⊎ T`**: entering it from a star of `T ⊎ B`
and leaving by its other end is a link of `T`'s ray with `M`'s ray at the wire's site. -/
theorem wire_pair (F : WireFrame V T B M S₁ S₂ σ r)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s)
    {t u : DependencyDart (Gl V (T.disjointUnion B)) selectStable} (ht : t.tail % 2 = 1)
    (chain : u.tail = t.head) (fwd : ¬ t.Reverses u) :
    ∃ e : DependencyDart (M.disjointUnion T) selectStable,
      e.tailRef = (downIdx t.tail, t.tailPosition) ∧ e.headRef = (downIdx u.head, u.headPosition) := by
  have hY : PreTest (T.disjointUnion B) (sitesUnion S₁ S₂) σ :=
    PreTest.union F.test F.btest (fun ℓ h₁ h₂ => F.apart ℓ h₁ h₂) fun _ h => h
  have hone : (Gl V (T.disjointUnion B)).AtMostOnePartner selectStable := gl_partner F.vside hY
  have H := (gl_links F.vside hY t.linkedRefs).resolve_left fun H =>
    absurd (vt_parity H).1 (by rw [show t.tailRef.1 = t.tail from rfl]; omega)
  obtain ⟨s₁, k, p, k', p', w, x, hv, hx, -, eh, et⟩ := H
  have hu : u.tailRef.1 % 2 = 0 := by
    show u.tail % 2 = 0
    rw [chain, show t.head = t.headRef.1 from rfl, eh]; simp only; omega
  have H' := (gl_links F.vside hY u.linkedRefs).resolve_right fun H' =>
    absurd (vt_parity H').2 (by omega)
  obtain ⟨s₂, k₂, p₂, k'', p'', w₂, x₂, hv₂, hx₂, -, et', eh'⟩ := H'
  have hk : k₂ = k := by
    have h1 : u.tail = 2 * k₂ := congrArg Prod.fst et'
    have h2 : t.head = 2 * k := congrArg Prod.fst eh
    omega
  subst hk
  have hp : p₂ ≠ p := by
    intro e
    subst e
    apply fwd
    have hr : u.tailRef = t.headRef := et'.trans eh.symm
    exact DependencyDart.reverses_iff.mpr ⟨hr, back_of_ref hone hr⟩
  obtain ⟨ℓ, hw, rfl, hpℓ⟩ := wireStar_cases F hv
  obtain ⟨ℓ', hw', rfl, hpℓ'⟩ := wireStar_cases F hv₂
  have eℓ := hw.site hw'
  rw [← eℓ] at hpℓ'
  have tl : t.tail = 2 * k' + 1 := congrArg Prod.fst et
  have tp : t.tailPosition = p' := congrArg Prod.snd et
  have ul : u.head = 2 * k'' + 1 := congrArg Prod.fst eh'
  have up : u.headPosition = p'' := congrArg Prod.snd eh'
  rw [tl, tp, ul, up]
  rcases hpℓ with ⟨rfl, hs₁⟩ | ⟨rfl, hs₁⟩ <;> rcases hpℓ' with ⟨rfl, hs₂⟩ | ⟨rfl, hs₂⟩ <;>
    rw [hs₁] at hx <;> rw [hs₂] at hx₂
  · exact absurd rfl hp
  · -- in from `T` at `ℓ`, out to `B` at `r ℓ`
    obtain ⟨ek, hx⟩ := (gl_ref (V := T) (T := B) hx).resolve_right fun ⟨_, hx⟩ =>
      F.apart ℓ hw.1 (loc_ray F.btest.loc hx).2
    obtain ⟨ek', hx₂⟩ := (gl_ref (V := T) (T := B) hx₂).resolve_left fun ⟨_, hx₂⟩ =>
      F.apart _ (loc_ray F.test.loc hx₂).2 (F.rS ℓ hw.1)
    rw [F.σr ℓ hw.1, Bool.not_not] at hx₂
    have hM := (F.reloc _ _ _ _ _ hw.1).mp hx₂
    have px := (loc_ray F.test.loc hx).1
    have px₂ := (loc_ray F.member.loc hM).1
    obtain ⟨e, e1, e2⟩ := DependencyDart.exists_of_linked (S := selectStable)
      (a := (2 * (k' / 2) + 1, p')) (b := (2 * (k'' / 2), p''))
      ((gl_refT (V := M) (T := T) _ _).trans hx) ((gl_refV (V := M) (T := T) _ _).trans hM)
      ((dual_ray_iff px px₂).mpr ⟨rfl, rfl, hA' ℓ _ _ _ _ _ _ hw.1 hx hM⟩)
    refine ⟨e, e1.trans ?_, e2.trans ?_⟩
    · unfold downIdx; simp only [show (2 * k' + 1) % 4 = 1 by omega, ↓reduceIte]
      exact Prod.ext (by simp only; omega) rfl
    · unfold downIdx; simp only [show ¬ ((2 * k'' + 1) % 4 = 1) by omega, ↓reduceIte]
      exact Prod.ext (by simp only; omega) rfl
  · -- in from `B` at `r ℓ`, out to `T` at `ℓ`
    obtain ⟨ek, hx⟩ := (gl_ref (V := T) (T := B) hx).resolve_left fun ⟨_, hx⟩ =>
      F.apart _ (loc_ray F.test.loc hx).2 (F.rS ℓ hw.1)
    obtain ⟨ek', hx₂⟩ := (gl_ref (V := T) (T := B) hx₂).resolve_right fun ⟨_, hx₂⟩ =>
      F.apart ℓ hw.1 (loc_ray F.btest.loc hx₂).2
    rw [F.σr ℓ hw.1, Bool.not_not] at hx
    have hM := (F.reloc _ _ _ _ _ hw.1).mp hx
    have px := (loc_ray F.member.loc hM).1
    have px₂ := (loc_ray F.test.loc hx₂).1
    obtain ⟨e, e1, e2⟩ := DependencyDart.exists_of_linked (S := selectStable)
      (a := (2 * (k' / 2), p')) (b := (2 * (k'' / 2) + 1, p''))
      ((gl_refV (V := M) (T := T) _ _).trans hM) ((gl_refT (V := M) (T := T) _ _).trans hx₂)
      ((dual_ray_iff px₂ px).mpr ⟨rfl, rfl, hA' ℓ _ _ _ _ _ _ hw.1 hx₂ hM⟩).symm
    refine ⟨e, e1.trans ?_, e2.trans ?_⟩
    · unfold downIdx; simp only [show ¬ ((2 * k' + 1) % 4 = 1) by omega, ↓reduceIte]
      exact Prod.ext (by simp only; omega) rfl
    · unfold downIdx; simp only [show (2 * k'' + 1) % 4 = 1 by omega, ↓reduceIte]
      exact Prod.ext (by simp only; omega) rfl
  · exact absurd rfl hp

theorem downIdx_inj {n n' : Nat} (hn : n % 2 = 1) (hn' : n' % 2 = 1)
    (h : downIdx n = downIdx n') : n = n' := by
  unfold downIdx at h
  by_cases h1 : n % 4 = 1 <;> by_cases h2 : n' % 4 = 1 <;> simp only [h1, h2, ↓reduceIte] at h <;>
    omega

/-- **Walks project**: a walk of the wired union between stars of `T ⊎ B` passes through wires
pairwise, and the pairs make a walk of `M ⊎ T` (`wire_pair`), which does not go back since the
wired union has at most one partner per ray. -/
theorem wire_walk (F : WireFrame V T B M S₁ S₂ σ r)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s)
    {t l : DependencyDart (Gl V (T.disjointUnion B)) selectStable} (w : DependencyWalk t l) :
    (t.tail % 2 = 1 → l.head % 2 = 1 → ∃ e₁ e₂ : DependencyDart (M.disjointUnion T) selectStable,
        DependencyWalk e₁ e₂ ∧ e₁.tailRef = (downIdx t.tail, t.tailPosition) ∧
          e₂.head = downIdx l.head) ∧
    (t.tail % 2 = 0 → l.head % 2 = 1 → t = l ∨
      ∃ u : DependencyDart (Gl V (T.disjointUnion B)) selectStable, u.tail = t.head ∧
        ¬ t.Reverses u ∧ ∃ e₁ e₂ : DependencyDart (M.disjointUnion T) selectStable,
          DependencyWalk e₁ e₂ ∧ e₁.tailRef = (downIdx u.tail, u.tailPosition) ∧
            e₂.head = downIdx l.head) := by
  have hY : PreTest (T.disjointUnion B) (sitesUnion S₁ S₂) σ :=
    PreTest.union F.test F.btest (fun ℓ h₁ h₂ => F.apart ℓ h₁ h₂) fun _ h => h
  have hone : (Gl V (T.disjointUnion B)).AtMostOnePartner selectStable := gl_partner F.vside hY
  induction w with
  | single t =>
      refine ⟨fun h1 h2 => ?_, fun _ _ => .inl rfl⟩
      rcases wire_bip F t with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
  | @cons t u l chain fwd rest ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨fun h1 h2 => ?_, fun h1 h2 => .inr ⟨u, chain, fwd, ?_⟩⟩
      · have hu : u.tail % 2 = 0 := by
          rw [chain]; rcases wire_bip F t with ⟨h, -⟩ | ⟨-, h⟩ <;> omega
        obtain ⟨e₀, e₀t, e₀h⟩ := wire_pair F hA' h1 chain fwd
        rcases ih2 hu h2 with rfl | ⟨v, hv, hvf, e₁, e₂, we, e₁t, e₂h⟩
        · exact ⟨e₀, e₀, .single _, e₀t, congrArg Prod.fst e₀h⟩
        · refine ⟨e₀, e₂, .cons ?_ ?_ we, e₀t, e₂h⟩
          · show e₁.tailRef.1 = e₀.headRef.1
            rw [e₁t, e₀h, hv]
          · intro hrev
            rw [DependencyDart.reverses_iff, e₁t, e₀h] at hrev
            obtain ⟨hr1, -⟩ := hrev
            have hpos : v.tailPosition = u.headPosition := congrArg Prod.snd hr1
            have href : v.tailRef = u.headRef := Prod.ext hv hpos
            exact hvf (DependencyDart.reverses_iff.mpr ⟨href, back_of_ref hone href⟩)
      · have hu : u.tail % 2 = 1 := by
          rw [chain]; rcases wire_bip F t with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
        exact ih1 hu h2

theorem walk_last {R : RawConstellation signature} {t l : DependencyDart R selectStable}
    (w : DependencyWalk t l) : t = l ∨ ∃ l', DependencyWalk t l' ∧ l.tail = l'.head := by
  induction w with
  | single => exact .inl rfl
  | @cons t u l chain fwd rest ih =>
      rcases ih with rfl | ⟨l', w', hl'⟩
      · exact .inr ⟨t, .single t, chain⟩
      · exact .inr ⟨l', .cons chain fwd w', hl'⟩

/-- **The wired union is acyclic when `M ⊎ T` is**: a closed walk at a star of `T ⊎ B` projects
to one of `M ⊎ T`; a closed walk at a wire is turned into one at a star of `T ⊎ B`. -/
theorem wire_acyclic (F : WireFrame V T B M S₁ S₂ σ r)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s)
    (hac : DependencyAcyclic (M.disjointUnion T) selectStable) :
    DependencyAcyclic (Gl V (T.disjointUnion B)) selectStable := by
  have odd : ∀ {t l : DependencyDart (Gl V (T.disjointUnion B)) selectStable},
      DependencyWalk t l → t.tail % 2 = 1 → l.head = t.tail → False := fun w ht hcl => by
    obtain ⟨e₁, e₂, we, e₁t, e₂h⟩ := (wire_walk F hA' w).1 ht (hcl ▸ ht)
    exact hac e₁ e₂ we (by rw [e₂h, hcl]; exact (congrArg Prod.fst e₁t).symm)
  intro t l w hcl
  rcases wire_bip F t with ⟨h0, h1⟩ | ⟨h1, -⟩
  · cases w with
    | single => omega
    | @cons _ u _ chain fwd rest =>
        have hu : u.tail % 2 = 1 := by rw [chain]; exact h1
        by_cases hrev : l.Reverses t
        · rw [DependencyDart.reverses_iff] at hrev
          obtain ⟨hr1, hr2⟩ := hrev
          rcases walk_last rest with rfl | ⟨l', w', hl'⟩
          · exact fwd (DependencyDart.reverses_iff.mpr ⟨hr2.symm, hr1.symm⟩)
          · refine odd w' hu ?_
            rw [← hl', show u.tail = t.head from chain]
            exact (congrArg Prod.fst hr2).symm
        · exact odd (rest.snoc hcl.symm hrev) hu (by rw [chain])
  · exact odd w h1 hcl

/-- **Wire elimination keeps one class, given per-star substitutions** (the identity's gluing).
With the wires as above, `T` a test side at `S₁` and `B` the relocation of `M` at `S₂`: if
`M ⊎ T` is in `𝒰ᵒ` with one class and a family `κ` solving its links, no wrong-sign pair
coexists (`hA`, Part A), the right-sign pairs unify (`hA'`, `right_links`) and every wire has a
partner (`hcov`, coverage), then `V ⊎ (T ⊎ B)` is in `𝒰ᵒ` with one class. The classes are the
components on both sides (`singleClass_iffS`); the wires' values extend `κ` (`wire_solved`);
links of `M ⊎ T` become paths through the wires (`lift_reach`); cycles project back
(`wire_acyclic`). -/
theorem wire_glue (F : WireFrame V T B M S₁ S₂ σ r) {NV : Nat} (hNV : V.SupportBelow NV)
    (hUT : OU S₁ T) (hUB : OU S₂ B) (hMT : OOneAt S₁ M T) {κ : Nat → Nat → Term signature}
    (hκ : LinksSolvedByS (M.disjointUnion T) selectStable κ)
    (hA : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (!σ ℓ) ℓ s) → False)
    (hA' : ∀ ℓ k p t k' p' s, S₁ ℓ → T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      M.rayRef k' p' = some (ray (σ ℓ) ℓ s) → Unif t s)
    (hcov : ∀ ℓ, S₁ ℓ → (∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t)) ∨
      ∃ k p s, M.rayRef k p = some (ray (σ ℓ) ℓ s)) :
    OU (sitesUnion S₁ S₂) (Gl V (T.disjointUnion B)) ∧
      (Gl V (T.disjointUnion B)).SingleClass selectStable := by
  have hY : PreTest (T.disjointUnion B) (sitesUnion S₁ S₂) σ :=
    PreTest.union F.test F.btest (fun ℓ h₁ h₂ => F.apart ℓ h₁ h₂) fun _ h => h
  have hone : (Gl V (T.disjointUnion B)).AtMostOnePartner selectStable := gl_partner F.vside hY
  have hsol : LinksSolvedByS (Gl V (T.disjointUnion B)) selectStable (wireκ V T M S₁ σ r κ) :=
    wire_solved F hκ hA'
  obtain ⟨NMT, hNMT⟩ := hMT.1.1.1
  have honeMT : (M.disjointUnion T).AtMostOnePartner selectStable := hMT.1.1.2.1
  have hac := wire_acyclic F hA' (acyclic_of_singleClassS hNMT honeMT hκ hMT.2)
  have hreachMT := allReach hNMT honeMT hκ hMT.2
  obtain ⟨⟨o₀, ho₀⟩⟩ := hMT.2.nonempty
  have hreach : ∀ o' : (Gl V (T.disjointUnion B)).Occurrence,
      (Gl V (T.disjointUnion B)).LinkReach selectStable (upIdx o₀) o'.val := fun o' => by
    obtain ⟨o₁, h₁⟩ := reach_base F hcov o'
    exact (lift_reach F hMT.1.2 hA (hreachMT ⟨o₀, ho₀⟩ o₁)).trans h₁.symm
  have ho : ((Gl V (T.disjointUnion B)) (upIdx o₀)).isSome := by
    unfold upIdx
    by_cases e : o₀ % 2 = 0
    · simp only [e, ↓reduceIte]
      rw [show 4 * (o₀ / 2) + 3 = 2 * (2 * (o₀ / 2) + 1) + 1 by omega, occ_odd, occ_odd,
        F.occ]
      rw [show o₀ = 2 * (o₀ / 2) by omega, occ_even] at ho₀
      exact ho₀
    · simp only [e, ↓reduceIte]
      rw [show 4 * (o₀ / 2) + 1 = 2 * (2 * (o₀ / 2)) + 1 by omega, occ_odd, occ_even]
      rw [show o₀ = 2 * (o₀ / 2) + 1 by omega, occ_odd] at ho₀
      exact ho₀
  obtain ⟨NT, hNT⟩ := hUT.1.1
  obtain ⟨NB, hNB⟩ := hUB.1.1
  have hN := supp_union hNV (supp_union hNT hNB)
  obtain ⟨hsc, hfin⟩ := tree_singleClass hN hone hsol hac ho hreach
  exact ⟨⟨⟨⟨_, hN⟩, hone, hfin⟩, gl_loc F.vside hY⟩, hsc⟩

end Wires

/-! ## J. Identity soundness, given coverage and per-star solutions -/

section Identity

/-- **The leaves of `C` at `w`**, in order. -/
def leaves : Formula → SequentVertex → List StableSite
  | .atom _, w => [.address w]
  | .negAtom _, w => [.address w]
  | .tensor a b, w => leaves a (child w .left) ++ leaves b (child w .right)
  | .par a b, w => leaves a (child w .left) ++ leaves b (child w .right)

theorem mem_leaves : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    ℓ ∈ leaves C w ↔ formulaSites C w ℓ
  | .atom _, w, ℓ => by simp [leaves, formulaSites, addressSite]
  | .negAtom _, w, ℓ => by simp [leaves, formulaSites, addressSite]
  | .tensor a b, w, ℓ => by
      simp only [leaves, List.mem_append, mem_leaves a, mem_leaves b]; rfl
  | .par a b, w, ℓ => by
      simp only [leaves, List.mem_append, mem_leaves a, mem_leaves b]; rfl

theorem leaves_inj : ∀ (C : Formula) (w : SequentVertex) {k k' : Nat} {ℓ : StableSite},
    (leaves C w)[k]? = some ℓ → (leaves C w)[k']? = some ℓ → k = k'
  | .atom _, _, k, k', _, h, h' => by
      simp only [leaves] at h h'
      rcases k with _ | k <;> rcases k' with _ | k' <;> simp_all
  | .negAtom _, _, k, k', _, h, h' => by
      simp only [leaves] at h h'
      rcases k with _ | k <;> rcases k' with _ | k' <;> simp_all
  | .tensor a b, w, k, k', ℓ, h, h' => by
      simp only [leaves] at h h'
      have hab := formulaSites_apart a b w ℓ
      by_cases hk : k < (leaves a (child w .left)).length <;>
        by_cases hk' : k' < (leaves a (child w .left)).length
      · rw [List.getElem?_append_left hk] at h
        rw [List.getElem?_append_left hk'] at h'
        exact leaves_inj a _ h h'
      · rw [List.getElem?_append_left hk] at h
        rw [List.getElem?_append_right (by omega)] at h'
        exact absurd ((mem_leaves b _ ℓ).mp (List.mem_iff_getElem?.mpr ⟨_, h'⟩))
          (hab ((mem_leaves a _ ℓ).mp (List.mem_iff_getElem?.mpr ⟨_, h⟩)))
      · rw [List.getElem?_append_right (by omega)] at h
        rw [List.getElem?_append_left hk'] at h'
        exact absurd ((mem_leaves b _ ℓ).mp (List.mem_iff_getElem?.mpr ⟨_, h⟩))
          (hab ((mem_leaves a _ ℓ).mp (List.mem_iff_getElem?.mpr ⟨_, h'⟩)))
      · rw [List.getElem?_append_right (by omega)] at h h'
        have := leaves_inj b _ h h'
        omega
  | .par a b, w, k, k', ℓ, h, h' => by
      simp only [leaves] at h h'
      have hab := formulaSites_apart a b w ℓ
      by_cases hk : k < (leaves a (child w .left)).length <;>
        by_cases hk' : k' < (leaves a (child w .left)).length
      · rw [List.getElem?_append_left hk] at h
        rw [List.getElem?_append_left hk'] at h'
        exact leaves_inj a _ h h'
      · rw [List.getElem?_append_left hk] at h
        rw [List.getElem?_append_right (by omega)] at h'
        exact absurd ((mem_leaves b _ ℓ).mp (List.mem_iff_getElem?.mpr ⟨_, h'⟩))
          (hab ((mem_leaves a _ ℓ).mp (List.mem_iff_getElem?.mpr ⟨_, h⟩)))
      · rw [List.getElem?_append_right (by omega)] at h
        rw [List.getElem?_append_left hk'] at h'
        exact absurd ((mem_leaves b _ ℓ).mp (List.mem_iff_getElem?.mpr ⟨_, h⟩))
          (hab ((mem_leaves a _ ℓ).mp (List.mem_iff_getElem?.mpr ⟨_, h'⟩)))
      · rw [List.getElem?_append_right (by omega)] at h h'
        have := leaves_inj b _ h h'
        omega

/-- **The identity vehicle of `⊢ C, C^⊥`**: for each leaf `ℓ` of `C` at `w`, the wire
`[σℓ ℓ(X), !σℓ ρℓ(X)]`, `σ` the member signs of `C`. -/
def idVehicle (C : Formula) (w : SequentVertex) (ρ : SiteRelocation) :
    RawConstellation signature :=
  RawConstellation.ofList ((leaves C w).map fun ℓ =>
    binaryStar (ray (sg C w ℓ) ℓ X) (ray (!sg C w ℓ) (ρ.map ℓ) X))

theorem idVehicle_ref {C : Formula} {w : SequentVertex} {ρ : SiteRelocation} (k p : Nat) :
    (idVehicle C w ρ).rayRef k p = ((leaves C w)[k]?).bind fun ℓ =>
      if p = 0 then some (ray (sg C w ℓ) ℓ X)
      else if p = 1 then some (ray (!sg C w ℓ) (ρ.map ℓ) X) else none := by
  unfold RawConstellation.rayRef idVehicle RawConstellation.ofList
  rw [List.getElem?_map]
  cases (leaves C w)[k]? with
  | none => rfl
  | some ℓ =>
    simp only [Option.map_some, Option.bind_some, binaryStar]
    rcases Nat.lt_or_ge p 2 with hp | hp
    · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> simp
    · simp [show ¬ p < 2 by omega, show p ≠ 0 by omega, show p ≠ 1 by omega]

theorem idVehicle_occ {C : Formula} {w : SequentVertex} {ρ : SiteRelocation} (k : Nat) :
    ((idVehicle C w ρ) k).isSome ↔ ∃ ℓ, (leaves C w)[k]? = some ℓ := by
  unfold idVehicle RawConstellation.ofList
  rw [List.getElem?_map]
  cases (leaves C w)[k]? <;> simp

theorem idVehicle_support (C : Formula) (w : SequentVertex) (ρ : SiteRelocation) :
    (idVehicle C w ρ).SupportBelow (leaves C w).length := fun n hn => by
  obtain ⟨ℓ, h⟩ := (idVehicle_occ n).mp hn
  rcases Nat.lt_or_ge n (leaves C w).length with hlt | hge
  · exact hlt
  · rw [List.getElem?_eq_none hge] at h; cases h

/-- **The signs of the sequent `⊢ C, C^⊥`** at its two addresses. -/
noncomputable def idSign (C : Formula) (w w' : SequentVertex) : StableSite → Bool := by
  classical
  exact fun s => if formulaSites C w s then sg C w s else sg C.dual w' s

theorem idSign_left {C : Formula} {w w' : SequentVertex} {s : StableSite}
    (h : formulaSites C w s) : idSign C w w' s = sg C w s := by
  unfold idSign; simp [h]

theorem idSign_right {C : Formula} {w w' : SequentVertex} {s : StableSite}
    (h : ¬ formulaSites C w s) : idSign C w w' s = sg C.dual w' s := by
  unfold idSign; simp [h]

/-- **The rays of a relocated constellation at relocated sites.** -/
theorem relocate_ray_iff {ρ : SiteRelocation} {L : StableSite → Prop}
    {M : RawConstellation signature} (hM : OLocated L M) (j q : Nat) (b : Bool) (ℓ : StableSite)
    (t : Term signature) :
    (ρ.relocate M).rayRef j q = some (ray b (ρ.map ℓ) t) ↔ M.rayRef j q = some (ray b ℓ t) := by
  constructor
  · intro h
    rw [rayRef_mapRays] at h
    cases h0 : M.rayRef j q with
    | none => rw [h0] at h; cases h
    | some y =>
      rw [h0] at h
      have h' : ρ.ray y = ray b (ρ.map ℓ) t := Option.some.inj h
      rcases hM j q y h0 with ⟨b', ℓ', t', -, -, rfl⟩ | hp
      · rw [reloc_ray] at h'
        obtain ⟨eb, e, et⟩ := ray_inj h'
        rw [eb, ρ.injective e, et]
      · rw [ρ.ray_plain hp] at h'
        exact absurd (h' ▸ hp) ray_not_plain
  · intro h
    rw [rayRef_mapRays, h]
    exact congrArg some (reloc_ray ρ b ℓ t)

theorem relocate_occ {ρ : SiteRelocation} (M : RawConstellation signature) (j : Nat) :
    ((ρ.relocate M) j).isSome ↔ (M j).isSome := by
  show ((M j).map _).isSome ↔ _
  cases M j <;> simp

/-- **The identity vehicle is a vehicle side**: one ray per site of `⊢ C, C^⊥`, of its sign. -/
theorem idVehicle_vside (C : Formula) {w w' : SequentVertex} {ρ : SiteRelocation}
    (h : Moves ρ w w') (hww : ∀ ℓ, Below w ℓ → ¬ Below w' ℓ) :
    VSide (idVehicle C w ρ) (sitesUnion (formulaSites C w) (formulaSites C.dual w'))
      (idSign C w w') := by
  have apart : ∀ ℓ, formulaSites C w ℓ → ¬ formulaSites C.dual w' ℓ := fun ℓ h₁ h₂ =>
    hww ℓ (formulaSites_below C w h₁) (formulaSites_below C.dual w' h₂)
  have rS : ∀ ℓ, formulaSites C w ℓ → formulaSites C.dual w' (ρ.map ℓ) := fun ℓ hℓ => by
    rw [formulaSites_dual, ← imageSites_formulaSites C h]
    exact ⟨ℓ, hℓ, rfl⟩
  have σl : ∀ ℓ, formulaSites C w ℓ → idSign C w w' ℓ = sg C w ℓ := fun _ hℓ => idSign_left hℓ
  have σr : ∀ ℓ, formulaSites C w ℓ → idSign C w w' (ρ.map ℓ) = !idSign C w w' ℓ := fun ℓ hℓ => by
    rw [idSign_right (fun h₁ => apart _ h₁ (rS ℓ hℓ)), σl ℓ hℓ,
      ProbeV0Coverage.wire_signs h hℓ]
  have hl : ∀ {k : Nat} {ℓ : StableSite}, (leaves C w)[k]? = some ℓ → formulaSites C w ℓ :=
    fun h => (mem_leaves C w _).mp (List.mem_iff_getElem?.mpr ⟨_, h⟩)
  have wstar : ∀ {k : Nat} {ℓ : StableSite}, (leaves C w)[k]? = some ℓ →
      WireStar (idVehicle C w ρ) (formulaSites C w) (idSign C w w') ρ.map k ℓ := fun {k ℓ} e => by
    refine ⟨hl e, ?_, ?_, fun p hp => ?_⟩
    · rw [idVehicle_ref, e, σl ℓ (hl e)]; rfl
    · rw [idVehicle_ref, e, σl ℓ (hl e)]; rfl
    · rw [idVehicle_ref, e]
      simp [show p ≠ 0 by omega, show p ≠ 1 by omega]
  refine ⟨fun {k p x} hx => ?_, fun {s k p k' p' x x'} hx hx' => ?_⟩
  · -- the vehicle's rays
    rw [idVehicle_ref] at hx
    cases e : (leaves C w)[k]? with
    | none => rw [e] at hx; cases hx
    | some ℓ =>
      rw [e] at hx
      simp only [Option.bind_some] at hx
      by_cases p0 : p = 0
      · simp only [p0, ↓reduceIte] at hx
        cases hx
        exact ⟨ℓ, X, .inl (hl e), plainTerm_X, by rw [σl ℓ (hl e)]⟩
      · by_cases p1 : p = 1
        · simp only [p1, ↓reduceIte] at hx
          cases hx
          exact ⟨ρ.map ℓ, X, .inr (rS ℓ (hl e)), plainTerm_X, by rw [σr ℓ (hl e), σl ℓ (hl e)]⟩
        · simp only [p0, p1, ↓reduceIte] at hx; cases hx
  · -- one ray per site
    rw [idVehicle_ref] at hx hx'
    cases e : (leaves C w)[k]? with
    | none => rw [e] at hx; cases hx
    | some ℓ =>
    cases e' : (leaves C w)[k']? with
    | none => rw [e'] at hx'; cases hx'
    | some ℓ' =>
      rw [e] at hx
      rw [e'] at hx'
      simp only [Option.bind_some] at hx hx'
      by_cases p0 : p = 0 <;> by_cases p0' : p' = 0
      · simp only [p0, p0', ↓reduceIte] at hx hx'
        have e1 := (ray_inj (Option.some.inj hx)).2.1
        have e2 := (ray_inj (Option.some.inj hx')).2.1
        rw [e1] at e
        rw [e2] at e'
        exact Prod.ext (leaves_inj C w e e') (by simp only; omega)
      · by_cases p1' : p' = 1
        · simp only [p0, p1', ↓reduceIte] at hx hx'
          have e1 := (ray_inj (Option.some.inj hx)).2.1
          have e2 := (ray_inj (Option.some.inj hx')).2.1
          exact (apart s (e1 ▸ hl e) (e2 ▸ rS ℓ' (hl e'))).elim
        · simp only [p0', p1', ↓reduceIte] at hx'; cases hx'
      · by_cases p1 : p = 1
        · simp only [p1, p0', ↓reduceIte] at hx hx'
          have e1 := (ray_inj (Option.some.inj hx)).2.1
          have e2 := (ray_inj (Option.some.inj hx')).2.1
          exact (apart s (e2 ▸ hl e') (e1 ▸ rS ℓ (hl e))).elim
        · simp only [p0, p1, ↓reduceIte] at hx; cases hx
      · by_cases p1 : p = 1
        · by_cases p1' : p' = 1
          · simp only [p1, p1', ↓reduceIte] at hx hx'
            have e1 := (ray_inj (Option.some.inj hx)).2.1
            have e2 := (ray_inj (Option.some.inj hx')).2.1
            have := ρ.injective (e1.trans e2.symm)
            rw [this] at e
            exact Prod.ext (leaves_inj C w e e') (by simp only; omega)
          · simp only [p0', p1', ↓reduceIte] at hx'; cases hx'
        · simp only [p0, p1, ↓reduceIte] at hx; cases hx

/-- **The identity's wire frame.** -/
theorem id_frame (C : Formula) {w w' : SequentVertex} {ρ : SiteRelocation} (h : Moves ρ w w')
    (hww : ∀ ℓ, Below w ℓ → ¬ Below w' ℓ) {T M : RawConstellation signature}
    (hT : oitests C w T) (hM : ointerp C w M) (hB : oitests C.dual w' (ρ.relocate M)) :
    WireFrame (idVehicle C w ρ) T (ρ.relocate M) M (formulaSites C w) (formulaSites C.dual w')
      (idSign C w w') ρ.map := by
  have apart : ∀ ℓ, formulaSites C w ℓ → ¬ formulaSites C.dual w' ℓ := fun ℓ h₁ h₂ =>
    hww ℓ (formulaSites_below C w h₁) (formulaSites_below C.dual w' h₂)
  have rS : ∀ ℓ, formulaSites C w ℓ → formulaSites C.dual w' (ρ.map ℓ) := fun ℓ hℓ => by
    rw [formulaSites_dual, ← imageSites_formulaSites C h]
    exact ⟨ℓ, hℓ, rfl⟩
  have σl : ∀ ℓ, formulaSites C w ℓ → idSign C w w' ℓ = sg C w ℓ := fun _ hℓ => idSign_left hℓ
  have σr : ∀ ℓ, formulaSites C w ℓ → idSign C w w' (ρ.map ℓ) = !idSign C w w' ℓ := fun ℓ hℓ => by
    rw [idSign_right (fun h₁ => apart _ h₁ (rS ℓ hℓ)), σl ℓ hℓ,
      ProbeV0Coverage.wire_signs h hℓ]
  have hl : ∀ {k : Nat} {ℓ : StableSite}, (leaves C w)[k]? = some ℓ → formulaSites C w ℓ :=
    fun h => (mem_leaves C w _).mp (List.mem_iff_getElem?.mpr ⟨_, h⟩)
  have wstar : ∀ {k : Nat} {ℓ : StableSite}, (leaves C w)[k]? = some ℓ →
      WireStar (idVehicle C w ρ) (formulaSites C w) (idSign C w w') ρ.map k ℓ := fun {k ℓ} e => by
    refine ⟨hl e, ?_, ?_, fun p hp => ?_⟩
    · rw [idVehicle_ref, e, σl ℓ (hl e)]; rfl
    · rw [idVehicle_ref, e, σl ℓ (hl e)]; rfl
    · rw [idVehicle_ref, e]
      simp [show p ≠ 0 by omega, show p ≠ 1 by omega]
  have hpolC : PolOK (idSign C w w') C w := polOK_aux _ C w fun ℓ hℓ => by rw [σl ℓ hℓ]
  have hpolD : PolOK (idSign C w w') C.dual w' := polOK_aux _ C.dual w' fun s hs => by
    rw [idSign_right (fun h₁ => apart s h₁ hs)]
  have hpolM : PolOK (fun ℓ => !idSign C w w' ℓ) C.dual w := polOK_aux _ C.dual w fun s hs => by
    rw [formulaSites_dual] at hs
    show (!idSign C w w' s) = !negLeaf C.dual w s
    rw [σl s hs, ← ProbeV0Coverage.sg_dual hs, Bool.not_not]
  refine ⟨apart, rS, fun ℓ ℓ' _ _ e => ρ.injective e, σr, idVehicle_vside C h hww,
    fun k hk => ?_, fun ℓ hℓ => ?_,
    ((iface_allF C w hpolC).tests hT).1, ((iface_allF C.dual w' hpolD).tests hB).1, ?_,
    fun j => relocate_occ M j,
    fun j q b ℓ t _ => relocate_ray_iff (ointerp_sub C w M hM).2 j q b ℓ t,
    fun ℓ' hℓ' => ?_⟩
  · obtain ⟨ℓ, e⟩ := (idVehicle_occ k).mp hk
    exact ⟨ℓ, wstar e⟩
  · obtain ⟨k, e⟩ := List.mem_iff_getElem?.mp ((mem_leaves C w ℓ).mpr hℓ)
    exact ⟨k, wstar e⟩
  · have hM' : oneg (formulaSites C.dual w) (ointerp C.dual w) M := by
      rw [show oneg (formulaSites C.dual w) (ointerp C.dual w) = oitests C.dual w from rfl,
        oitests_dual]
      exact hM
    have := ((iface_allF C.dual w hpolM).tests hM').1
    rwa [formulaSites_dual] at this
  · rw [formulaSites_dual, ← imageSites_formulaSites C h] at hℓ'
    obtain ⟨ℓ, hℓ, e⟩ := hℓ'
    exact ⟨ℓ, hℓ, e.symm⟩


/-- **A vehicle side alone is in `𝒰ᵒ`**: it has no link. -/
theorem OU_vside {V : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}
    (hV : VSide V S σ) {N : Nat} (hN : V.SupportBelow N) : OU S V := by
  refine ⟨(noLinks_facts hN fun a b x y hx hy hd => ?_).1, fun n p x hx => ?_⟩
  · obtain ⟨ℓ, w, -, hw, rfl⟩ := hV.isRay hx
    obtain ⟨ℓ', w', -, hw', rfl⟩ := hV.isRay hy
    obtain ⟨hb, rfl, -⟩ := (dual_ray_iff hw hw').mp hd
    exact bool_ne_not _ hb
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hV.isRay hx
    exact .inl ⟨_, _, _, hℓ, hw, rfl⟩

/-- **Joint solvability of the orthogonal pairs of `C` at `w`**: for every test `T` and member `M`,
one family of substitutions, one per star, solves the links of `M ⊎ T`. Equivalently, `M ⊎ T` has
no component without a class. Not proved here. -/
def JointlySolved (C : Formula) (w : SequentVertex) : Prop :=
  ∀ T M, oitests C w T → ointerp C w M →
    ∃ κ : Nat → Nat → Term signature, LinksSolvedByS (M.disjointUnion T) selectStable κ

/-- **The identity's gluing against one test of each side.** `B` is a relocated member `M`
(`oitests_dual_reloc`); Part A (`no_new_links`), the unification of right-sign pairs
(`right_links`) and signed coverage (`ProbeV0Coverage.identity_coverage`) give the hypotheses of
`wire_glue`, and `JointlySolved` its family. -/
theorem identity_glue (C : Formula) {w w' : SequentVertex} {ρ : SiteRelocation} (h : Moves ρ w w')
    (hww : ∀ ℓ, Below w ℓ → ¬ Below w' ℓ) (hJ : JointlySolved C w)
    {T B : RawConstellation signature} (hT : oitests C w T) (hB : oitests C.dual w' B) :
    OU (sitesUnion (formulaSites C w) (formulaSites C.dual w'))
        (Gl (idVehicle C w ρ) (T.disjointUnion B)) ∧
      (Gl (idVehicle C w ρ) (T.disjointUnion B)).SingleClass selectStable := by
  have hB' := hB
  rw [oitests_dual_reloc C h] at hB'
  obtain ⟨M, hM, rfl⟩ := hB'
  have F := id_frame C h hww hT hM hB
  obtain ⟨κ, hκ⟩ := hJ T M hT hM
  refine wire_glue F (idVehicle_support C w ρ) hT.1 hB.1 (hT.2 M hM) hκ ?_ ?_ ?_
  · intro ℓ k p t k' p' s hℓ ht hs
    rw [idSign_left hℓ] at ht hs
    exact no_new_links C w hT hM hℓ ht hs
  · intro ℓ k p t k' p' s hℓ ht hs
    rw [idSign_left hℓ] at ht hs
    exact right_links C w hT hM hℓ ht hs
  · intro ℓ hℓ
    rw [idSign_left hℓ]
    rcases ProbeV0Coverage.identity_coverage C h hℓ hT hB with ⟨k, p, t, ht⟩ | hB2
    · exact .inl ⟨k, p, t, ht⟩
    · rw [ProbeV0Coverage.sg_dual_reloc h hℓ] at hB2
      obtain ⟨k, p, s, hs⟩ :=
        (ProbeV0Coverage.hasSignedRayAt_relocate (ρ := ρ) (ointerp_sub C w M hM).2 _ ℓ).mp hB2
      exact .inr ⟨k, p, s, hs⟩

theorem below_root_apart : ∀ ℓ, Below r₀ ℓ → ¬ Below r₁ ℓ := by
  rintro ℓ ⟨p, rfl⟩ ⟨q, e⟩
  simp at e

/-- **Part C: identity soundness for every `C`, given joint solvability.** The identity vehicle
`V_C` (one wire per leaf) is in `⟦⊢ C, C^⊥⟧ᵒ` (`osequent`), in the reconstructed universe `𝒰ᵒ`,
when the orthogonal test/member pairs of `C` at the root are jointly solvable
(`JointlySolved C r₀`). Signed coverage is the merged `ProbeV0Coverage.identity_coverage`. -/
theorem identity_osequent (C : Formula) (hJ : JointlySolved C r₀) :
    osequent [C, C.dual] (idVehicle C r₀ (swapRel 0 1)) := by
  have hS : ∀ ℓ, sitesUnion (formulaSites C r₀) (formulaSites C.dual r₁) ℓ →
      placedSites (rootPlacement [C, C.dual] 0) ℓ := fun ℓ h => h.elim
    (fun h => ⟨(C, r₀), List.mem_cons_self, h⟩)
    (fun h => ⟨(C.dual, r₁), List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  refine ⟨(OU_vside (idVehicle_vside C moves_swap below_root_apart)
    (idVehicle_support C r₀ (swapRel 0 1))).of_equiv hS (.refl _), ?_⟩
  rintro _ ⟨T, _, hT, ⟨B, _, hB, rfl, rfl⟩, rfl⟩
  have hg := identity_glue C moves_swap below_root_apart hJ hT hB
  exact (show OOneAt _ (idVehicle C r₀ (swapRel 0 1)) (T.disjointUnion B) from hg).of_equiv
    ((RawConstellation.disjointUnion_comm (idVehicle C r₀ (swapRel 0 1)) (T.disjointUnion B)).trans
      (((RawConstellation.PresentationEquiv.refl T).disjointUnion
          (RawConstellation.disjointUnion_empty_right B).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl _))) hS

/-- **The check against `V0Nested`**: the identity vehicle of `FL = (X₀ ⊗ X₁) ⅋ X₂` is `typedN`
(by `rfl`), so `nested_osequent` is `identity_osequent FL` once `JointlySolved FL r₀` is known. That
hypothesis is not proved here, so `nested_osequent` is not re-derived. -/
theorem idVehicle_FL : idVehicle FL r₀ (swapRel 0 1) = typedN := rfl

theorem nested_of_jointlySolved (hJ : JointlySolved FL r₀) : osequent Γn typedN :=
  idVehicle_FL ▸ identity_osequent FL hJ

end Identity

/-! ## K. Without identification, wire elimination changes the classes

The wire elimination of Part B, read for any constellation (a two-ray star `[+a(X), −b(X)]` whose
rays each have one partner, contracted by moving its `a`-partner to `b`), does not keep the
classes unless the two partners, so identified, unify. Here `[−a(0·X)] — [+a(X), −b(X)] —
[+b(1·X)]` is a path whose two links are each unifiable but jointly inconsistent (`0·x = 1·y`), so
it has no class; contracted, `[−b(0·X)]` and `[+b(1·X)]` have no link and are two classes. With a
padding star beside each, one class becomes three. In the identity setting `right_links` supplies
the missing hypothesis. -/

section Counterexample

/-- The two sites. -/
abbrev sa : StableSite := .address (0, [])
abbrev sb : StableSite := .address (1, [])

/-- The wire `[+a(X), −b(X)]`. -/
abbrev cwire : RawConstellation signature :=
  RawConstellation.ofList [binaryStar (ray true sa X) (ray false sb X)]

/-- Its partners, `[−a(0·X)]` and `[+b(1·X)]`. -/
abbrev cends : RawConstellation signature :=
  (one false sa (dot (idxTerm 0) X)).disjointUnion (one true sb (dot (idxTerm 1) X))

/-- **With the wire.** -/
abbrev cwired : RawConstellation signature := Gl cwire cends

/-- **Contracted**: the `a`-partner moved to `b`, the wire removed. -/
abbrev ccontracted : RawConstellation signature :=
  (one false sb (dot (idxTerm 0) X)).disjointUnion (one true sb (dot (idxTerm 1) X))

/-- A padding star. -/
abbrev cpad : RawConstellation signature := RawConstellation.ofList [unaryStar X]

abbrev csites : StableSite → Prop := fun ℓ => ℓ = sa ∨ ℓ = sb

abbrev csign : StableSite → Bool := fun ℓ => decide (ℓ = sa)

theorem sa_ne_sb : sa ≠ sb := by decide

theorem cwire_ref {k p : Nat} {x : Term signature} (h : cwire.rayRef k p = some x) :
    k = 0 ∧ ((p = 0 ∧ x = ray true sa X) ∨ (p = 1 ∧ x = ray false sb X)) := by
  rcases k with _ | k
  · have h0 : cwire.rayRef 0 p = if h : p < 2 then
        some ((binaryStar (ray true sa X) (ray false sb X)).2 ⟨p, h⟩) else none := rfl
    rw [h0] at h
    rcases Nat.lt_or_ge p 2 with hp | hp
    · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
      · exact ⟨rfl, .inl ⟨rfl, (Option.some.inj h).symm⟩⟩
      · exact ⟨rfl, .inr ⟨rfl, (Option.some.inj h).symm⟩⟩
    · simp only [show ¬ p < 2 by omega, ↓reduceDIte] at h; cases h
  · have h0 : cwire.rayRef (k + 1) p = none := rfl
    rw [h0] at h; cases h

theorem cwire_vside : VSide cwire csites csign := by
  refine ⟨fun {k p x} h => ?_, fun {ℓ k p k' p' w w'} h h' => ?_⟩
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := cwire_ref h
    · exact ⟨sa, X, .inl rfl, plainTerm_X, by simp [csign]⟩
    · exact ⟨sb, X, .inr rfl, plainTerm_X, by simp [csign]⟩
  · obtain ⟨rfl, hc⟩ := cwire_ref h
    obtain ⟨rfl, hc'⟩ := cwire_ref h'
    rcases hc with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rcases hc' with ⟨rfl, e'⟩ | ⟨rfl, e'⟩
    · rfl
    · exact absurd ((ray_inj e).2.1.symm.trans (ray_inj e').2.1) sa_ne_sb
    · exact absurd ((ray_inj e').2.1.symm.trans (ray_inj e).2.1) sa_ne_sb
    · rfl

theorem cends_ref {n p : Nat} {x : Term signature} (h : cends.rayRef n p = some x) :
    (n = 0 ∧ p = 0 ∧ x = ray false sa (dot (idxTerm 0) X)) ∨
      (n = 1 ∧ p = 0 ∧ x = ray true sb (dot (idxTerm 1) X)) := by
  rcases gl_ref (V := one false sa (dot (idxTerm 0) X)) (T := one true sb (dot (idxTerm 1) X)) h
    with ⟨e, h⟩ | ⟨e, h⟩
  · obtain ⟨hk, rfl, rfl⟩ := unary_rayRef h
    exact .inl ⟨by omega, rfl, rfl⟩
  · obtain ⟨hk, rfl, rfl⟩ := unary_rayRef h
    exact .inr ⟨by omega, rfl, rfl⟩

theorem cends_pre : PreTest cends csites csign := by
  refine ⟨fun n p x h => ?_, fun {ℓ k p k' p' t t'} h h' => ?_,
    fun {ℓ k p k' p' t s} h h' => ?_⟩
  · rcases cends_ref h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact .inl ⟨_, _, _, .inl rfl, plainTerm_idxX 0, rfl⟩
    · exact .inl ⟨_, _, _, .inr rfl, plainTerm_idxX 1, rfl⟩
  · rcases cends_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases cends_ref h' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩
    · rfl
    · exact absurd ((ray_inj e).2.1.symm.trans (ray_inj e').2.1) sa_ne_sb
    · exact absurd ((ray_inj e').2.1.symm.trans (ray_inj e).2.1) sa_ne_sb
    · rfl
  · rcases cends_ref h with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;>
      rcases cends_ref h' with ⟨-, -, e'⟩ | ⟨-, -, e'⟩
    · obtain ⟨hb, rfl, -⟩ := ray_inj e
      obtain ⟨hb', -, -⟩ := ray_inj e'
      exact absurd (hb.trans hb'.symm) (by cases csign sa <;> simp)
    · exact absurd ((ray_inj e).2.1.symm.trans (ray_inj e').2.1) sa_ne_sb
    · exact absurd ((ray_inj e').2.1.symm.trans (ray_inj e).2.1) sa_ne_sb
    · obtain ⟨hb, rfl, -⟩ := ray_inj e
      obtain ⟨hb', -, -⟩ := ray_inj e'
      exact absurd (hb.trans hb'.symm) (by cases csign sb <;> simp)

theorem cwired_partner : cwired.AtMostOnePartner selectStable := gl_partner cwire_vside cends_pre

theorem cwired_oneVariable : cwired.OneVariable := by
  intro i r
  have h := r.rayRef_eq
  rcases gl_ref h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨-, (⟨-, e⟩ | ⟨-, e⟩)⟩ := cwire_ref h <;> rw [e] <;> exact ray_oneVar oneVar_X
  · rcases cends_ref h with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
    · exact ray_oneVar (oneVar_idx 0)
    · exact ray_oneVar (oneVar_idx 1)

/-- **The path through the wire**: `[−a(0·X)]` (star `1`), the wire (star `0`), `[+b(1·X)]`
(star `3`). -/
def cpath : SourceStellar.LinkPath cwired selectStable where
  len := 2
  star := fun k => match k with | 0 => 1 | 1 => 0 | _ => 3
  out := fun k => match k with | 0 => 0 | _ => 1
  inn := fun _ => 0
  outVal := fun k => match k with | 0 => ray false sa (dot (idxTerm 0) X) | _ => ray false sb X
  inVal := fun k => match k with | 1 => ray true sa X | _ => ray true sb (dot (idxTerm 1) X)
  out_ref := fun k hk => by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  in_ref := fun k hk => by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  dual := fun k hk => by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact (dual_pn plainTerm_X (plainTerm_idxX 0) (unif_X _)).symm
    · exact (dual_pn (plainTerm_idxX 1) plainTerm_X (unif_X _).symm).symm

/-- **Jointly inconsistent**: the wire's variable would be `0·x` and `1·y`. -/
theorem cpath_not_solvable : ¬ cpath.Solvable := by
  rintro ⟨x, hx⟩
  have e0 := payload_eq (plainTerm_idxX 0) plainTerm_X (hx 0 (by decide))
  have e1 := payload_eq plainTerm_X (plainTerm_idxX 1) (hx 1 (by decide))
  rw [subst_idx] at e0 e1
  change dot (idxTerm 0) (x 0) = x 1 at e0
  change x 1 = dot (idxTerm 1) (x 2) at e1
  exact absurd (idxTerm_injective (dot_inj (e0.trans e1)).1) (by decide)

/-- **With the wire, no class.** Both of the wire's rays have their one partner, and the path
through it is jointly inconsistent (`LinkPath.no_class`). -/
theorem cwired_noClass : cwired.NoClass selectStable := by
  have l1 : cwired.Linked selectStable (2 * 0) (2 * 0 + 1) :=
    gl_link cwire_vside cends_pre (k := 0) (p := 0) (k' := 0) (p' := 0) (ℓ := sa) rfl rfl
      (unif_X _)
  have l2 : cwired.Linked selectStable (2 * 0) (2 * 1 + 1) :=
    gl_link cwire_vside cends_pre (k := 0) (p := 1) (k' := 1) (p' := 0) (ℓ := sb) rfl rfl
      (unif_X _)
  have hreach : ∀ o : cwired.Occurrence, cwired.LinkReach selectStable o.val (cpath.star 0) := by
    intro o
    change cwired.LinkReach selectStable o.val 1
    rcases gl_occ o.property with ⟨e, h⟩ | ⟨e, h⟩
    · have := one_star_occ _ h
      rw [show o.val = 0 by omega]
      exact .single l1
    · rcases gl_occ (V := one false sa (dot (idxTerm 0) X))
        (T := one true sb (dot (idxTerm 1) X)) h with ⟨e', h'⟩ | ⟨e', h'⟩
      · have := one_star_occ _ h'
        rw [show o.val = 1 by omega]
        exact .refl
      · have := one_star_occ _ h'
        rw [show o.val = 3 by omega]
        exact (RawConstellation.LinkReach.single l2.symm).tail l1
  exact cpath.no_class cwired_oneVariable cwired_partner hreach cpath_not_solvable

theorem cpad_ref {k p : Nat} {x : Term signature} (h : cpad.rayRef k p = some x) : x = X :=
  (unary_rayRef h).2.2

theorem noDual_cpad : cwired.NoLinkAcross cpad selectStable := fun r s => by
  have e := cpad_ref s.rayRef_eq
  rw [e]
  exact ⟨not_dual_plain_right plainTerm_X, not_dual_plain_left plainTerm_X⟩

theorem cpad_single : cpad.SingleClass selectStable := by
  have hN : cpad.SupportBelow 1 := fun n hn => by have := one_star_occ _ hn; omega
  refine ((noLinks_facts hN fun a b x y hx hy => ?_).2).mpr
    ⟨⟨⟨0, rfl⟩⟩, fun o o' => by rw [one_star_occ _ o.property, one_star_occ _ o'.property]⟩
  rw [cpad_ref hx]
  exact not_dual_plain_left plainTerm_X

/-- **Contracted, no link at all**: `[−b(0·X)]` and `[+b(1·X)]` do not unify. -/
theorem ccontracted_pad_noLink (a b : Nat × Nat) (x y : Term signature)
    (hx : (ccontracted.disjointUnion cpad).rayRef a.1 a.2 = some x)
    (hy : (ccontracted.disjointUnion cpad).rayRef b.1 b.2 = some y) :
    ¬ Dual selectStable x y := by
  have cases : ∀ {n p : Nat} {z : Term signature},
      (ccontracted.disjointUnion cpad).rayRef n p = some z →
        z = ray false sb (dot (idxTerm 0) X) ∨ z = ray true sb (dot (idxTerm 1) X) ∨ z = X := by
    intro n p z h
    rcases gl_ref (V := ccontracted) (T := cpad) h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases gl_ref (V := one false sb (dot (idxTerm 0) X))
        (T := one true sb (dot (idxTerm 1) X)) h with ⟨-, h⟩ | ⟨-, h⟩
      · exact .inl (unary_rayRef h).2.2
      · exact .inr (.inl (unary_rayRef h).2.2)
    · exact .inr (.inr (cpad_ref h))
  have nu : ¬ Unif (dot (idxTerm 0) X : Term signature) (dot (idxTerm 1) X) := fun ⟨α, β, e⟩ => by
    rw [subst_idx, subst_idx] at e
    exact absurd (idxTerm_injective (dot_inj e).1) (by decide)
  intro hd
  rcases cases hx with rfl | rfl | rfl <;> rcases cases hy with rfl | rfl | rfl
  all_goals first
    | exact not_dual_plain_left plainTerm_X hd
    | exact not_dual_plain_right plainTerm_X hd
    | exact absurd ((dual_ray_iff (plainTerm_idxX 0) (plainTerm_idxX 0)).mp hd).1 (by decide)
    | exact absurd ((dual_ray_iff (plainTerm_idxX 1) (plainTerm_idxX 1)).mp hd).1 (by decide)
    | exact nu ((dual_ray_iff (plainTerm_idxX 0) (plainTerm_idxX 1)).mp hd).2.2
    | exact nu ((dual_ray_iff (plainTerm_idxX 1) (plainTerm_idxX 0)).mp hd).2.2.symm

/-- **Part B needs the identification: a counterexample.** A wire `[+a(X), −b(X)]` both of whose
rays have exactly one partner (`cwired_partner`; neither end is free), between `[−a(0·X)]` and
`[+b(1·X)]`, beside a padding star: the union has exactly one class (the padding star; the path
through the wire is jointly inconsistent), but with the wire contracted (its `a`-partner moved to
`b`) it does not, having three. So contraction does not keep the correct saturated classes
unless the wire's two partners, identified, are dual; in the identity setting they are
(`right_links`). -/
theorem contraction_needs_identification :
    cwired.AtMostOnePartner selectStable ∧
      cwired.Linked selectStable 0 1 ∧ cwired.Linked selectStable 0 3 ∧
      (cwired.disjointUnion cpad).SingleClass selectStable ∧
      ¬ (ccontracted.disjointUnion cpad).SingleClass selectStable := by
  refine ⟨cwired_partner,
    gl_link cwire_vside cends_pre (k := 0) (p := 0) (k' := 0) (p' := 0) (ℓ := sa) rfl rfl
      (unif_X _),
    gl_link cwire_vside cends_pre (k := 0) (p := 1) (k' := 1) (p' := 0) (ℓ := sb) rfl rfl
      (unif_X _),
    (singleClass_disjointUnion_iff noDual_cpad).mpr (.inr ⟨cwired_noClass, cpad_single⟩), ?_⟩
  have hN : (ccontracted.disjointUnion cpad).SupportBelow 3 := fun n hn => by
    rcases gl_occ (V := ccontracted) (T := cpad) hn with ⟨e, h⟩ | ⟨e, h⟩
    · rcases gl_occ (V := one false sb (dot (idxTerm 0) X))
        (T := one true sb (dot (idxTerm 1) X)) h with ⟨e', h'⟩ | ⟨e', h'⟩
      · have := one_star_occ _ h'; omega
      · have := one_star_occ _ h'; omega
    · have := one_star_occ _ h; omega
  intro hsc
  obtain ⟨-, h⟩ := ((noLinks_facts hN ccontracted_pad_noLink).2).mp hsc
  have := h ⟨0, rfl⟩ ⟨1, rfl⟩
  simp at this

end Counterexample

end TranscendentalSyntax.MLL.ProbeV0Contraction
