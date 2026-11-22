import Probe.V0Generic

/-!
# Probe (experiment only, #58 C3): relational transport of tests to dual witnesses in `𝒰ᵒ`

`Compat ρ σ T W f θ` (`CompatibleInterface`): a test `T` of `C` and a witness `W` of `C^⊥`
related through the wires `ρ`: each located ray of `T`'s star `k` reappears in `W`'s star `f k`
with a per-star instance `θ k` of its payload; `W`'s other stars are one-ray completions.

- Step 1, atoms (`transport_atom`, `transport_negAtom`): every test transports, by equality of
  payloads, or to the completion `[∓v(X)]` when the test is `∅`. The positive one-ray members are
  exactly the payloads that tests of `Xᵢ^⊥` carry (`posS_memO_iff`); other payloads are not
  members (`posS_not_memO`). The literal form fails: `∅` is a test, no witness is empty
  (`literal_fails`).
- Step 2, `⅋`: tests of `A ⅋ B` never mix the sites of `A` and `B` in a star (`par_test_split`),
  and the relation passes to unions `tA ⊎ tB` (`transport_par_union`).
- Step 2, `⊗`: `Tx = [−u₀(X), −u₂(Y)] ⊎ [−u₁(X), −u₃(Y)]` is a test of
  `(X₀ ⊗ X₁) ⊗ (X₂ ⅋ X₃)` (`tx_test`), but no witness of the dual is compatible with it, for any
  instances (`tx_no_compat`): the witness families carry only partitions built by unions and
  fusions.
- Instances: `A₃` (`V0Nested`) has no compatible witness by equality (`A3_no_equality`) and one
  with its main star grounded (`A3_instance`).

Scope: the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`), narrower than
ES2022's objective fragment after Def 2.2; counting classes, the library's ray-injective
execution, #292's linear base, stable sites. A reconstruction, not ES2022 Def 6.1, Def 6.13 or
Thm 6.14 as printed. No proof-net (vehicle) gluing is proved here.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Transport

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples

/-! ## A. The explicit witness families -/

section Families

/-- **The witness family of `C` at `w`**, explicit (`iface_all` hides it behind `∃`): one-ray
members at the atoms, unions at `⊗`, fusions at `⅋`. -/
def WitF : Formula → SequentVertex → RawConstellation signature → RawConstellation signature → Prop
  | .atom i, w => WitAtom (ointerp (.atom i) w) true (.address w)
  | .negAtom i, w => WitAtom (ointerp (.negAtom i) w) false (.address w)
  | .tensor a b, w => WitT (WitF a (child w .left)) (WitF b (child w .right))
  | .par a b, w => WitP (WitF a (child w .left)) (WitF b (child w .right))

/-- **`iface_all` with the family named.** -/
theorem iface_allF {σ : StableSite → Bool} : ∀ (C : Formula) (w : SequentVertex), PolOK σ C w →
    Iface (ointerp C w) (formulaSites C w) σ (WitF C w)
  | .atom i, w, h => iface_atom i w h
  | .negAtom i, w, h => iface_negAtom i w h
  | .tensor a b, w, ⟨ha, hb⟩ =>
      Iface.tensor (iface_allF a _ ha) (iface_allF b _ hb) (formulaSites_apart a b w)
  | .par a b, w, ⟨ha, hb⟩ =>
      Iface.par (iface_allF a _ ha) (iface_allF b _ hb) (formulaSites_apart a b w)
        (sites_nonempty a _) (sites_nonempty b _)

/-- The signs of `C`'s members. -/
abbrev sg (C : Formula) (w : SequentVertex) : StableSite → Bool := fun ℓ => !negLeaf C w ℓ

theorem ifaceC (C : Formula) (w : SequentVertex) :
    Iface (ointerp C w) (formulaSites C w) (sg C w) (WitF C w) :=
  iface_allF C w (polOK_aux _ C w fun _ _ => rfl)

/-- **Every witness has a ray at every site** (a twin of a generic member). -/
theorem Iface.wit_ray {M : PreBehaviour signature} {S : StableSite → Prop} {σ : StableSite → Bool}
    {Wit : RawConstellation signature → RawConstellation signature → Prop}
    (hI : Iface M S σ Wit) {W G : RawConstellation signature} (hw : Wit W G) {ℓ : StableSite}
    (hℓ : S ℓ) : ∃ k p w, W.rayRef k p = some (ray (σ ℓ) ℓ w) := by
  obtain ⟨-, gG⟩ := hI.gen hw
  obtain ⟨-, -, tw⟩ := hI.mem hw
  obtain ⟨k, p, v, h⟩ := gG.cover ℓ hℓ
  obtain ⟨w, h'⟩ := tw.bwd h
  exact ⟨k, p, w, h'⟩

end Families

/-! ## B. The relation -/

section Relation

/-- **`CompatibleInterface`.** `T` is a test of `C` at the sites `S` (its rays at `ℓ` of sign
`!σ ℓ`, `σ` the sign of `C`'s members); `W` a member of `C^⊥` at the sites `ρ ℓ` (its rays of sign
`!σ ℓ` too). The wires `ρ` relate them:
- `fwd`: every located ray `!σℓ ℓ(t)` of `T`'s star `k` reappears in `W`'s star `f k` at `ρ ℓ`,
  with a per-star instance `θ k` of its payload (equality when `θ k` is the identity);
- `bwd`: `W`'s star `f k` has no other ray (so `W` drops only `T`'s padding and its rays of the
  member sign, which nothing links);
- `occ`, `inj`: distinct stars of `T` go to distinct stars of `W`;
- `compl`: every other star of `W` has one ray: a **completion** of a ray missing from `T`.
This transports the constraints the linking uses (the partition and the payloads), not `T`. -/
structure Compat (ρ : StableSite → StableSite) (σ : StableSite → Bool)
    (T W : RawConstellation signature) (f : Nat → Nat) (θ : Nat → Nat → Term signature) :
    Prop where
  fwd : ∀ {ℓ : StableSite} {k p : Nat} {t : Term signature},
    T.rayRef k p = some (ray (!σ ℓ) ℓ t) →
      ∃ q, W.rayRef (f k) q = some (ray (!σ ℓ) (ρ ℓ) (Term.subst (θ k) t))
  bwd : ∀ {k q : Nat} {x : Term signature}, (T k).isSome → W.rayRef (f k) q = some x →
    ∃ ℓ p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t) ∧
      x = ray (!σ ℓ) (ρ ℓ) (Term.subst (θ k) t)
  occ : ∀ k, (T k).isSome → (W (f k)).isSome
  inj : ∀ k k', (T k).isSome → (T k').isSome → f k = f k' → k = k'
  compl : ∀ n, (W n).isSome → (∀ k, (T k).isSome → f k ≠ n) →
    ∀ q (x : Term signature), W.rayRef n q = some x → q = 0

/-- The identity instance. -/
abbrev idθ : Nat → Nat → Term signature := fun _ => Term.var

/-- **The relational transport for `C` at `u` to `C^⊥` at `v`** along the wires `ρ`. -/
def Transports (C D : Formula) (u v : SequentVertex) (ρ : StableSite → StableSite) : Prop :=
  ∀ T, oitests C u T → ∃ W G f θ, WitF D v W G ∧ Compat ρ (sg C u) T W f θ

end Relation

/-! ## C. Step 1: atoms -/

section Atoms

/-- **A one-ray side typed against a test side is jointly solved with it.** -/
theorem cons_one {σ : StableSite → Bool} {S : StableSite → Prop} {ℓ : StableSite}
    {w : Term signature} {T : RawConstellation signature} (hT : PreTest T S σ)
    (hty : Typed (one (σ ℓ) ℓ w) T σ) : Cons (one (σ ℓ) ℓ w) T σ := by
  classical
  by_cases hex : ∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t)
  · obtain ⟨k₀, p₀, t₀, h₀⟩ := hex
    obtain ⟨α, β, e⟩ := hty (one_ref00 _ _ _) h₀
    refine ⟨fun n => if n = 0 then α else β, fun ℓ' k p k' p' w' t hv ht => ?_⟩
    obtain ⟨rfl, rfl, e'⟩ := unary_rayRef hv
    obtain ⟨-, rfl, rfl⟩ := ray_inj e'
    have := hT.uniq h₀ ht
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rw [h₀] at ht
    obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj ht)
    simp only [show 2 * 0 = 0 from rfl, show 2 * k₀ + 1 ≠ 0 by omega, ↓reduceIte]
    exact e
  · exact ⟨fun _ => Term.var, fun ℓ' k p k' p' w' t hv ht => by
      obtain ⟨rfl, rfl, e'⟩ := unary_rayRef hv
      obtain ⟨-, rfl, rfl⟩ := ray_inj e'
      exact (hex ⟨k', p', t, ht⟩).elim⟩

/-- **The positive one-ray members of `Ωᵒ_i`**: `[+ℓ(s)]` is a member as soon as `s` unifies with
every plain `t` unifying with `i·Y` (with `member_sideΩ`, exactly these). -/
theorem posS_memO {i : Nat} {ℓ : StableSite} {s : Term signature} (hs : PlainTerm s)
    (hu : ∀ t, PlainTerm t → Unif t (dot (idxTerm i) X) → Unif t s) :
    OΩ i ℓ (one true ℓ s) := by
  refine ⟨one_OU hs, fun c hc => ?_⟩
  have hσ : (fun _ : StableSite => true) ℓ = true := rfl
  have gG : GenSide (one true ℓ X) (· = ℓ) (fun _ => true) := genSide_one hσ
  have vW : VSide (one true ℓ s) (· = ℓ) (fun _ => true) := vside_one hσ hs
  have tw : Twin (one true ℓ s) (one true ℓ X) := (oneOff_one (σ := fun _ => true) hσ).twin
  have oG : OOneAt (· = ℓ) (one true ℓ X) c := hc.2 _ (.inl rfl)
  have pT : PreTest c (· = ℓ) (fun _ => true) := preTest_of gG.vside
    (fun ℓ' hℓ' => ⟨0, 0, X, by subst hℓ'; rfl, unif_X⟩) hc.1.2 oG.1.1.2.1
  obtain ⟨t', r', hS, hiu⟩ := test_side (test_of_gensTestO hc)
  have hty : Typed (one true ℓ s) c (fun _ => true) := fun {ℓ' k p k' p' w t} hv ht => by
    obtain ⟨rfl, rfl, e'⟩ := unary_rayRef hv
    obtain ⟨-, rfl, rfl⟩ := ray_inj e'
    have e := hS.uniq k' p' t ht
    subst e
    have hsp := hS.special (occ_of_rayRef ht)
    rw [hsp] at ht
    obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj ht)
    exact (hu t' hS.plain (hiu (occ_of_rayRef hsp)).symm).symm
  exact ((bridge vW gG tw pT oG hty).mpr (cons_one (σ := fun _ => true) pT hty)).symm

/-- **The positive one-ray members of `Ωᵒ_i`, characterised** (`member_sideΩ` and `posS_memO`). -/
theorem posS_memO_iff {i : Nat} {ℓ : StableSite} {s : Term signature} (hs : PlainTerm s) :
    OΩ i ℓ (one true ℓ s) ↔ ∀ t, PlainTerm t → Unif t (dot (idxTerm i) X) → Unif t s := by
  refine ⟨fun h => ?_, posS_memO hs⟩
  obtain ⟨s', r, hS, hne, hu⟩ := member_sideΩ h
  have := hS.special hne
  obtain ⟨-, -, e⟩ := unary_rayRef this
  obtain ⟨-, -, rfl⟩ := ray_inj e
  exact hu

/-- **Arbitrary payloads are not members**: `[+ℓ(j·X)]` is not in `Ωᵒ_i` for `j ≠ i`. -/
theorem posS_not_memO {i j : Nat} {ℓ : StableSite} (hij : i ≠ j) :
    ¬ OΩ i ℓ (one true ℓ (dot (idxTerm j) X)) := fun h => by
  obtain ⟨α, β, e⟩ := (posS_memO_iff (plainTerm_idxX j)).mp h (dot (idxTerm i) X)
    (plainTerm_idxX i) ⟨Term.var, Term.var, rfl⟩
  rw [subst_dot, subst_dot, subst_idxTerm, subst_idxTerm] at e
  exact hij (idxTerm_injective (dot_inj e).1)

theorem ray_site {L : StableSite → Prop} {Φ : RawConstellation signature} (h : OLocated L Φ)
    {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hx : Φ.rayRef k p = some (ray b ℓ t)) : L ℓ := (loc_ray h hx).2

/-- The compatibility of a side with a one-ray witness (or with its completion). -/
theorem compat_side {ρ : StableSite → StableSite} {σ : StableSite → Bool} {u : StableSite}
    {T : RawConstellation signature} {t : Term signature} {r : Nat × Nat}
    (hS : Side T u (!σ u) t r) :
    ∃ t', PlainTerm t' ∧ ((T r.1).isSome → t' = t) ∧ (¬ (T r.1).isSome → t' = X) ∧
      Compat ρ σ T (one (!σ u) (ρ u) t') (fun _ => 0) idθ := by
  by_cases hne : (T r.1).isSome
  · refine ⟨t, hS.plain, fun _ => rfl, fun h => (h hne).elim, ⟨fun {ℓ k p t₁} h => ?_, fun {k q x} hk h => ?_,
      fun _ _ => rfl, fun k k' hk hk' _ => (hS.occ k hk).trans (hS.occ k' hk').symm,
      fun n _ _ q x h => (unary_rayRef h).2.1⟩⟩
    · have hℓ : ℓ = u := ray_site hS.loc h
      subst hℓ
      have e := hS.uniq k p t₁ h
      subst e
      rw [hS.special hne] at h
      obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj h)
      exact ⟨0, by rw [subst_var_self]; rfl⟩
    · obtain ⟨-, rfl, rfl⟩ := unary_rayRef h
      have hk' := hS.occ k hk
      subst hk'
      exact ⟨u, r.2, t, hS.special hne, by rw [subst_var_self]⟩
  · have none : ∀ k, ¬ (T k).isSome := fun k hk => hne (by rw [← hS.occ k hk]; exact hk)
    exact ⟨X, plainTerm_X, fun h => (hne h).elim, fun _ => rfl,
      ⟨fun h => (none _ (occ_of_rayRef h)).elim, fun hk => (none _ hk).elim,
        fun k hk => (none k hk).elim, fun k _ hk => (none k hk).elim,
        fun n _ _ q x h => (unary_rayRef h).2.1⟩⟩

/-- **Step 1, positive atom.** Every test `T` of `Xᵢ` at `u` has a compatible witness of `Xᵢ^⊥`
at `v`: `[−v(t)]` with `T`'s own payload (equality), or the completion `[−v(X)]` when `T` has no
star (`T = ∅`). -/
theorem transport_atom (i : Nat) (u v : SequentVertex) (ρ : StableSite → StableSite)
    (hρ : ρ (.address u) = .address v) : Transports (.atom i) (.negAtom i) u v ρ := by
  intro T hT
  obtain ⟨t, r, hS, hiu⟩ := test_side (i := i) (ℓ := .address u) hT
  obtain ⟨t', pt', et', eX, hC⟩ := compat_side (ρ := ρ) (σ := sg (.atom i) u) hS
  rw [hρ] at hC
  refine ⟨_, _, _, _, ⟨rfl, t', pt', ?_, rfl⟩, hC⟩
  by_cases hne : (T r.1).isSome
  · rw [et' hne]; exact negS_testO hS.plain (hiu hne).symm
  · rw [eX hne]; exact negS_testO plainTerm_X (unif_X _)

/-- **Step 1, negative atom.** Every test `T` of `Xᵢ^⊥` at `u` (one star whose `+u(s)` unifies
with every plain `t ∼ i·Y`, `member_side`) has the compatible witness `[+v(s)]` of `Xᵢ` at `v`,
with `T`'s own payload (equality). The one-ray positive members needed are exactly those
(`posS_memO_iff`): no other payload is needed or available. -/
theorem transport_negAtom (i : Nat) (u v : SequentVertex) (ρ : StableSite → StableSite)
    (hρ : ρ (.address u) = .address v) : Transports (.negAtom i) (.atom i) u v ρ := by
  intro T hT
  obtain ⟨s, r, hS, hne, hu⟩ := member_side (i := i) (ℓ := .address u) hT
  have hσ : (!sg (.negAtom i) u (.address u)) = true := by simp [sg, negLeaf]
  obtain ⟨t', pt', et', -, hC⟩ :=
    compat_side (ρ := ρ) (σ := sg (.negAtom i) u) (t := s) (r := r) (by rw [hσ]; exact hS)
  rw [hρ, hσ] at hC
  refine ⟨_, _, _, _, ⟨rfl, t', pt', ?_, rfl⟩, hC⟩
  rw [et' hne]
  exact posS_memO hS.plain hu

/-- **The literal form fails at the atom**: `∅` is a test of `Xᵢ` at `u`, but no witness of
`Xᵢ^⊥` at `v` is empty (every witness has a ray at every site, `Iface.wit_ray`). -/
theorem literal_fails (i : Nat) (u v : SequentVertex) :
    oitests (.atom i) u (emptyConstellation signature) ∧
      ∀ W G, WitF (.negAtom i) v W G → W ≠ emptyConstellation signature := by
  refine ⟨test_of_gensTestO empty_gensTestO, fun W G hw he => ?_⟩
  obtain ⟨k, p, w, h⟩ := Iface.wit_ray (ifaceC (.negAtom i) v) hw (ℓ := .address v) rfl
  have := occ_of_rayRef h
  rw [he] at this
  simp [emptyConstellation] at this

end Atoms

/-! ## D. Step 2 at `⅋`: tests split by sites, and the relation passes to unions -/

section ParStep

variable {ρ : StableSite → StableSite} {σ : StableSite → Bool}

/-- **`Compat` depends on `σ` only at the test's sites.** -/
theorem Compat.congr {S : StableSite → Prop} {σ' : StableSite → Bool}
    {T W : RawConstellation signature} {f : Nat → Nat} {θ : Nat → Nat → Term signature}
    (hloc : OLocated S T) (hσ : ∀ ℓ, S ℓ → σ' ℓ = σ ℓ) (h : Compat ρ σ T W f θ) :
    Compat ρ σ' T W f θ := by
  refine ⟨fun {ℓ k p t} hr => ?_, fun {k q x} hk hr => ?_, h.occ, h.inj, h.compl⟩
  · have e := hσ ℓ (loc_ray hloc hr).2
    rw [e] at hr ⊢
    exact h.fwd hr
  · obtain ⟨ℓ, p, t, h1, rfl⟩ := h.bwd hk hr
    have e := hσ ℓ (loc_ray hloc h1).2
    rw [← e] at h1
    exact ⟨ℓ, p, t, h1, by rw [e]⟩

/-- The star map of a union. -/
def fU (fA fB : Nat → Nat) (n : Nat) : Nat := if n % 2 = 0 then 2 * fA (n / 2) else 2 * fB (n / 2) + 1

/-- The instances of a union. -/
def θU (θA θB : Nat → Nat → Term signature) (n : Nat) : Nat → Term signature :=
  if n % 2 = 0 then θA (n / 2) else θB (n / 2)

/-- **The relation passes to unions**: `tA ~ WA` and `tB ~ WB` give `tA ⊎ tB ~ WA ⊎ WB`. -/
theorem compat_union {tA tB WA WB : RawConstellation signature} {fA fB : Nat → Nat}
    {θA θB : Nat → Nat → Term signature} (hA : Compat ρ σ tA WA fA θA)
    (hB : Compat ρ σ tB WB fB θB) :
    Compat ρ σ (tA.disjointUnion tB) (WA.disjointUnion WB) (fU fA fB) (θU θA θB) := by
  refine ⟨fun {ℓ k p t} hr => ?_, fun {k q x} hk hr => ?_, fun k hk => ?_,
    fun k k' hk hk' e => ?_, fun n hn hno q x hr => ?_⟩
  · rcases gl_ref (V := tA) (T := tB) hr with ⟨e, h⟩ | ⟨e, h⟩
    · obtain ⟨q, hq⟩ := hA.fwd h
      refine ⟨q, ?_⟩
      simp only [fU, θU, e, ↓reduceIte]
      exact (gl_refV _ q).trans hq
    · obtain ⟨q, hq⟩ := hB.fwd h
      refine ⟨q, ?_⟩
      simp only [fU, θU, show k % 2 ≠ 0 by omega, ↓reduceIte]
      exact (gl_refT _ q).trans hq
  · rcases Nat.mod_two_eq_zero_or_one k with e | e
    · simp only [fU, e, ↓reduceIte] at hr
      have hk' : (tA (k / 2)).isSome := by rw [← occ_even (B := tB), ← show k = 2 * (k / 2) by omega]; exact hk
      obtain ⟨ℓ, p, t, h1, rfl⟩ := hA.bwd hk' ((gl_refV (T := WB) _ q).symm.trans hr)
      exact ⟨ℓ, p, t, (gl_ref_even e).trans h1, by simp only [θU, e, ↓reduceIte]⟩
    · simp only [fU, show k % 2 ≠ 0 by omega, ↓reduceIte] at hr
      have hk' : (tB (k / 2)).isSome := by
        rw [← occ_odd (A := tA), ← show k = 2 * (k / 2) + 1 by omega]; exact hk
      obtain ⟨ℓ, p, t, h1, rfl⟩ := hB.bwd hk' ((gl_refT (V := WA) _ q).symm.trans hr)
      exact ⟨ℓ, p, t, (gl_ref_odd e).trans h1, by simp only [θU, show k % 2 ≠ 0 by omega,
        ↓reduceIte]⟩
  · rcases Nat.mod_two_eq_zero_or_one k with e | e
    · have hk' : (tA (k / 2)).isSome := by rw [← occ_even (B := tB), ← show k = 2 * (k / 2) by omega]; exact hk
      simp only [fU, e, ↓reduceIte]
      rw [occ_even]; exact hA.occ _ hk'
    · have hk' : (tB (k / 2)).isSome := by
        rw [← occ_odd (A := tA), ← show k = 2 * (k / 2) + 1 by omega]; exact hk
      simp only [fU, show k % 2 ≠ 0 by omega, ↓reduceIte]
      rw [occ_odd]; exact hB.occ _ hk'
  · rcases Nat.mod_two_eq_zero_or_one k with e1 | e1 <;>
      rcases Nat.mod_two_eq_zero_or_one k' with e2 | e2 <;>
      simp only [fU, e1, e2, show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at e
    · have hk1 : (tA (k / 2)).isSome := by rw [← occ_even (B := tB), ← show k = 2 * (k / 2) by omega]; exact hk
      have hk2 : (tA (k' / 2)).isSome := by
        rw [← occ_even (B := tB), ← show k' = 2 * (k' / 2) by omega]; exact hk'
      have := hA.inj _ _ hk1 hk2 (by omega); omega
    · omega
    · omega
    · have hk1 : (tB (k / 2)).isSome := by
        rw [← occ_odd (A := tA), ← show k = 2 * (k / 2) + 1 by omega]; exact hk
      have hk2 : (tB (k' / 2)).isSome := by
        rw [← occ_odd (A := tA), ← show k' = 2 * (k' / 2) + 1 by omega]; exact hk'
      have := hB.inj _ _ hk1 hk2 (by omega); omega
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · have hn' : (WA (n / 2)).isSome := by rw [← occ_even (B := WB), ← show n = 2 * (n / 2) by omega]; exact hn
      refine hA.compl _ hn' (fun k hk he => ?_) q x ((gl_ref_even e).symm.trans hr)
      refine hno (2 * k) (by rw [occ_even]; exact hk) ?_
      simp only [fU, show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte, he]
      omega
    · have hn' : (WB (n / 2)).isSome := by
        rw [← occ_odd (A := WA), ← show n = 2 * (n / 2) + 1 by omega]; exact hn
      refine hB.compl _ hn' (fun k hk he => ?_) q x ((gl_ref_odd e).symm.trans hr)
      refine hno (2 * k + 1) (by rw [occ_odd]; exact hk) ?_
      simp only [fU, show (2 * k + 1) % 2 ≠ 0 by omega, show (2 * k + 1) / 2 = k by omega,
        ↓reduceIte, he]
      omega

/-- **Step 2 at `⅋`, for split tests.** If tests of `A` and of `B` transport to witnesses of
`A^⊥` and `B^⊥` (left and right children of `v`), then every union `tA ⊎ tB` of such tests
transports to a witness of `A^⊥ ⊗ B^⊥` at `v` (a union of witnesses, `WitT`). Generic in `A`, `B`
and their duals; the shared variables of each star are carried star by star (`θU`). -/
theorem transport_par_union (a b a' b' : Formula) (w v : SequentVertex)
    (hA : Transports a a' (child w .left) (child v .left) ρ)
    (hB : Transports b b' (child w .right) (child v .right) ρ) {tA tB : RawConstellation signature}
    (htA : oitests a (child w .left) tA) (htB : oitests b (child w .right) tB) :
    ∃ W G f θ, WitF (.tensor a' b') v W G ∧ Compat ρ (sg (.par a b) w) (tA.disjointUnion tB) W f θ := by
  obtain ⟨WA, GA, fA, θA, wA, cA⟩ := hA tA htA
  obtain ⟨WB, GB, fB, θB, wB, cB⟩ := hB tB htB
  have ap := formulaSites_apart a b w
  have cA' : Compat ρ (sg (.par a b) w) tA WA fA θA := cA.congr (S := formulaSites a (child w .left))
    (htA.1.2) fun ℓ hℓ => by
      simp only [sg, negLeaf]
      cases hb : negLeaf b (child w .right) ℓ
      · simp
      · exact (ap ℓ hℓ (negLeaf_sites b _ ℓ hb)).elim
  have cB' : Compat ρ (sg (.par a b) w) tB WB fB θB := cB.congr (S := formulaSites b (child w .right))
    (htB.1.2) fun ℓ hℓ => by
      simp only [sg, negLeaf]
      cases ha : negLeaf a (child w .left) ℓ
      · simp
      · exact (ap ℓ (negLeaf_sites a _ ℓ ha) hℓ).elim
  exact ⟨_, _, _, _, ⟨WA, GA, WB, GB, wA, wB, rfl, rfl⟩, compat_union cA' cB'⟩

/-- **Tests of `A ⅋ B` split by sites**, generically in `A` and `B`: no star of a test holds a
ray at a site of `A` and one at a site of `B`. Otherwise the fused generic witness whose fused star
covers both sites (any choice of stars is a witness, `WitP`) links twice to that star
(`no_double`). The parts need not be tests of `A` and `B` (not shown here). -/
theorem par_test_split {MA MB : PreBehaviour signature} {SA SB : StableSite → Prop}
    {WA WB : RawConstellation signature → RawConstellation signature → Prop}
    (hA : Iface MA SA σ WA) (hB : Iface MB SB σ WB) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False)
    (neA : ∃ ℓ, SA ℓ) (neB : ∃ ℓ, SB ℓ) {T : RawConstellation signature}
    (hT : oneg (sitesUnion SA SB) (ppar SA SB MA MB) T) {k p q : Nat} {ℓ ℓ' : StableSite}
    {t t' : Term signature} (h1 : T.rayRef k p = some (ray (!σ ℓ) ℓ t)) (hℓ : SA ℓ)
    (h2 : T.rayRef k q = some (ray (!σ ℓ') ℓ' t')) (hℓ' : SB ℓ') : False := by
  have I := Iface.par hA hB hdis neA neB
  obtain ⟨G₁, w₁⟩ := hA.base
  obtain ⟨G₂, w₂⟩ := hB.base
  obtain ⟨a, pa, va, ha⟩ := (hA.gen w₁).2.cover ℓ hℓ
  obtain ⟨b, pb, vb, hb⟩ := (hB.gen w₂).2.cover ℓ' hℓ'
  have hw : WitP WA WB (fuse G₁ a G₂ b) (fuse G₁ a G₂ b) :=
    ⟨G₁, G₁, G₂, G₂, a, b, w₁, w₂, occ_of_rayRef ha, occ_of_rayRef hb, rfl, rfl⟩
  obtain ⟨hP, htree, -⟩ := Iface.tests I hT
  obtain ⟨hac, -⟩ := htree hw
  have f1 : (fuse G₁ a G₂ b).rayRef (2 * a) pa = some (ray (σ ℓ) ℓ (.var (2 * va))) :=
    fuse_refXa (occ_of_rayRef hb) ha
  have f2 : (fuse G₁ a G₂ b).rayRef (2 * a) (sz G₁ a + pb) =
      some (ray (σ ℓ') ℓ' (.var (2 * vb + 1))) :=
    fuse_refYb (occ_of_rayRef ha) hb
  have lt := sz_gt ha
  exact no_double hac ((gl_refV _ _).trans f1) ((gl_refT k p).trans h1)
    (dual_sn (.var _) (loc_ray hP.loc h1).1 (unif_var _ _)) ((gl_refV _ _).trans f2)
    ((gl_refT k q).trans h2) (dual_sn (.var _) (loc_ray hP.loc h2).1 (unif_var _ _)) (by omega)

/-- **For formulas**: no star of a test of `A ⅋ B` at `w` mixes the sites of `A` and of `B`. -/
theorem par_tests_split (a b : Formula) (w : SequentVertex) {T : RawConstellation signature}
    (hT : oitests (.par a b) w T) {k p q : Nat} {ℓ ℓ' : StableSite} {t t' : Term signature}
    (h1 : T.rayRef k p = some (ray (!sg (.par a b) w ℓ) ℓ t))
    (hℓ : formulaSites a (child w .left) ℓ)
    (h2 : T.rayRef k q = some (ray (!sg (.par a b) w ℓ') ℓ' t'))
    (hℓ' : formulaSites b (child w .right) ℓ') : False :=
  par_test_split (iface_allF a _ (polOK_aux _ (.par a b) w (fun _ _ => rfl)).1)
    (iface_allF b _ (polOK_aux _ (.par a b) w (fun _ _ => rfl)).2)
    (formulaSites_apart a b w) (sites_nonempty a _) (sites_nonempty b _) hT h1 hℓ h2 hℓ'

end ParStep

/-! ## D. Step 2 at `⊗`: a test of `(X₀ ⊗ X₁) ⊗ (X₂ ⅋ X₃)` with no compatible dual witness -/

section TensorCounterexample

abbrev xL : SequentVertex := child r₀ .left
abbrev xR : SequentVertex := child r₀ .right
abbrev xs0 : StableSite := .address (child xL .left)
abbrev xs1 : StableSite := .address (child xL .right)
abbrev xs2 : StableSite := .address (child xR .left)
abbrev xs3 : StableSite := .address (child xR .right)

/-- `C = (X₀ ⊗ X₁) ⊗ (X₂ ⅋ X₃)` at `r₀`. -/
abbrev Cx : Formula := .tensor (.tensor (.atom 0) (.atom 1)) (.par (.atom 2) (.atom 3))
/-- `C^⊥ = (X₀^⊥ ⅋ X₁^⊥) ⅋ (X₂^⊥ ⊗ X₃^⊥)`. -/
abbrev Dx : Formula := .par (.par (.negAtom 0) (.negAtom 1)) (.tensor (.negAtom 2) (.negAtom 3))
/-- The members of `X₀ ⊗ X₁` are tests of `X₀^⊥ ⅋ X₁^⊥`, those of `X₂ ⅋ X₃` of `X₂^⊥ ⊗ X₃^⊥`. -/
abbrev DA : Formula := .par (.negAtom 0) (.negAtom 1)
abbrev DB : Formula := .tensor (.negAtom 2) (.negAtom 3)

abbrev SCx : StableSite → Prop := formulaSites Cx r₀
abbrev SxA : StableSite → Prop := formulaSites (.tensor (.atom 0) (.atom 1)) xL
abbrev SxB : StableSite → Prop := formulaSites (.par (.atom 2) (.atom 3)) xR
abbrev σT : StableSite → Bool := fun _ => false

/-- **The test** `[−u₀(X), −u₂(Y)] ⊎ [−u₁(X), −u₃(Y)]`: its partition `{0,2 | 1,3}` is not a
partition of any witness of `C^⊥` (`{0,1,2 | 3}` or `{0,1,3 | 2}`). -/
abbrev Tx : RawConstellation signature :=
  (mid false xs0 X false xs2 Yv).disjointUnion (mid false xs1 X false xs3 Yv)

theorem sxA_iff {ℓ : StableSite} (h : SxA ℓ) : ℓ = xs0 ∨ ℓ = xs1 := h
theorem sxB_iff {ℓ : StableSite} (h : SxB ℓ) : ℓ = xs2 ∨ ℓ = xs3 := h

theorem scx_iff {ℓ : StableSite} (h : SCx ℓ) : ℓ = xs0 ∨ ℓ = xs1 ∨ ℓ = xs2 ∨ ℓ = xs3 := by
  rcases h with (h | h) | (h | h)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem Tx_ref {k p : Nat} {x : Term signature} (h : Tx.rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = ray false xs0 X) ∨ (k = 0 ∧ p = 1 ∧ x = ray false xs2 Yv) ∨
      (k = 1 ∧ p = 0 ∧ x = ray false xs1 X) ∨ (k = 1 ∧ p = 1 ∧ x = ray false xs3 Yv) := by
  rcases gl_ref (V := mid false xs0 X false xs2 Yv) (T := mid false xs1 X false xs3 Yv) h with
    ⟨hk, h⟩ | ⟨hk, h⟩
  · obtain ⟨hk', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mid_ref h
    · exact .inl ⟨by omega, rfl, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
  · obtain ⟨hk', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mid_ref h
    · exact .inr (.inr (.inl ⟨by omega, rfl, rfl⟩))
    · exact .inr (.inr (.inr ⟨by omega, rfl, rfl⟩))

theorem Tx_r00 : Tx.rayRef 0 0 = some (ray false xs0 X) := (gl_refV 0 0).trans rfl
theorem Tx_r01 : Tx.rayRef 0 1 = some (ray false xs2 Yv) := (gl_refV 0 1).trans rfl
theorem Tx_r10 : Tx.rayRef 1 0 = some (ray false xs1 X) := (gl_refT 0 0).trans rfl
theorem Tx_r11 : Tx.rayRef 1 1 = some (ray false xs3 Yv) := (gl_refT 0 1).trans rfl

theorem Tx_support : Tx.SupportBelow 2 := fun n hn => by
  rcases gl_occ (V := mid false xs0 X false xs2 Yv) (T := mid false xs1 X false xs3 Yv) hn with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · have := RawConstellation.ofList_isSome_iff.mp h2; simp at this; omega

theorem Tx_vside : VSide Tx SCx σT := by
  refine ⟨fun {k p x} h => ?_, fun {ℓ k p k' p' w w'} h h' => ?_⟩
  · rcases Tx_ref h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨xs0, X, .inl (.inl rfl), plainTerm_X, rfl⟩
    · exact ⟨xs2, Yv, .inr (.inl rfl), .var 1, rfl⟩
    · exact ⟨xs1, X, .inl (.inr rfl), plainTerm_X, rfl⟩
    · exact ⟨xs3, Yv, .inr (.inr rfl), .var 1, rfl⟩
  · rcases Tx_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases Tx_ref h' with ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ | ⟨rfl, rfl, e'⟩ <;>
      obtain ⟨-, h1, -⟩ := ray_inj e <;> obtain ⟨-, h2, -⟩ := ray_inj e' <;>
      first
        | rfl
        | exact absurd (h1.symm.trans h2) (by decide)

theorem Tx_gen : GenSide Tx SCx σT := by
  refine ⟨Tx_vside, fun {k p x} h => ?_, fun {k p p' v ℓ ℓ'} h h' => ?_, fun ℓ hℓ => ?_⟩
  · rcases Tx_ref h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨xs0, 0, rfl⟩
    · exact ⟨xs2, 1, rfl⟩
    · exact ⟨xs1, 0, rfl⟩
    · exact ⟨xs3, 1, rfl⟩
  · rcases Tx_ref h with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      rcases Tx_ref h' with ⟨h1, rfl, e'⟩ | ⟨h1, rfl, e'⟩ | ⟨h1, rfl, e'⟩ | ⟨h1, rfl, e'⟩ <;>
      first
        | rfl
        | omega
        | (obtain ⟨-, -, e1⟩ := ray_inj e; obtain ⟨-, -, e2⟩ := ray_inj e'
           have e3 := e1.symm.trans e2; cases e3)
  · rcases scx_iff hℓ with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, Tx_r00⟩
    · exact ⟨1, 0, 0, Tx_r10⟩
    · exact ⟨0, 1, 1, Tx_r01⟩
    · exact ⟨1, 1, 1, Tx_r11⟩

theorem Tx_OU : OU SCx Tx := by
  refine ⟨(noLinks_facts Tx_support fun a b x y hx hy hd => ?_).1, fun k p x hx => ?_⟩
  · obtain ⟨ℓ, w, -, hw, rfl⟩ := Tx_vside.isRay hx
    obtain ⟨ℓ', w', -, hw', rfl⟩ := Tx_vside.isRay hy
    exact absurd ((dual_ray_iff hw hw').mp hd).1 (by simp [σT])
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := Tx_vside.isRay hx
    exact .inl ⟨_, _, _, hℓ, hw, rfl⟩

/-- **Members of `X₀ ⊗ X₁` are tests of `X₀^⊥ ⅋ X₁^⊥`** (same sites): `Ωᵒ ⊆ ¬¬Ωᵒ` and
`A ⊆ A^⊥⊥`. -/
theorem memA_test {m : RawConstellation signature}
    (hm : ointerp (.tensor (.atom 0) (.atom 1)) xL m) : oitests DA xL m := by
  have hsub : ∀ Φ, ((ointerp (.atom 0) (child xL .left)).pretensor
      (ointerp (.atom 1) (child xL .right))) Φ →
      ((oneg (formulaSites (.atom 0) (child xL .left)) (oneg (formulaSites (.atom 0) (child xL .left))
        (ointerp (.atom 0) (child xL .left)))).pretensor
       (oneg (formulaSites (.atom 1) (child xL .right)) (oneg (formulaSites (.atom 1) (child xL .right))
        (ointerp (.atom 1) (child xL .right))))) Φ := fun Φ ⟨a, b, ha, hb, e⟩ =>
    ⟨a, b, PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) a ha,
      PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) b hb, e⟩
  exact PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) m
    (PreBehaviour.orthogonalIn_antitone (PreBehaviour.orthogonalIn_antitone hsub) m hm)

/-- **Members of `X₂ ⅋ X₃` are tests of `X₂^⊥ ⊗ X₃^⊥`** (definitionally). -/
theorem memB_test {m : RawConstellation signature}
    (hm : ointerp (.par (.atom 2) (.atom 3)) xR m) : oitests DB xR m := hm

/-- The generic witness of `X₀^⊥ ⅋ X₁^⊥`: one fused star. -/
abbrev G01 : RawConstellation signature :=
  fuse (one false xs0 X) 0 (one false xs1 X) 0

/-- The generic witness of `X₂^⊥ ⊗ X₃^⊥`: two stars. -/
abbrev G23 : RawConstellation signature :=
  (one false xs2 X).disjointUnion (one false xs3 X)

theorem wit01 : WitF DA xL G01 G01 :=
  ⟨_, _, _, _, 0, 0, ⟨rfl, X, plainTerm_X, negS_testO plainTerm_X (unif_X _), rfl⟩,
    ⟨rfl, X, plainTerm_X, negS_testO plainTerm_X (unif_X _), rfl⟩, rfl, rfl, rfl, rfl⟩

theorem wit23 : WitF DB xR G23 G23 :=
  ⟨_, _, _, _, ⟨rfl, X, plainTerm_X, negS_testO plainTerm_X (unif_X _), rfl⟩,
    ⟨rfl, X, plainTerm_X, negS_testO plainTerm_X (unif_X _), rfl⟩, rfl, rfl⟩

theorem sgA {ℓ : StableSite} (h : SxA ℓ) : sg DA xL ℓ = false := by
  rcases sxA_iff h with rfl | rfl <;> simp [sg, negLeaf]

theorem sgB {ℓ : StableSite} (h : SxB ℓ) : sg DB xR ℓ = false := by
  rcases sxB_iff h with rfl | rfl <;> simp [sg, negLeaf]

theorem G01_r0 : G01.rayRef 0 0 = some (ray (sg DA xL xs0) xs0 (ren evn X)) := by
  rw [sgA (.inl rfl)]
  exact fuse_refXa (X := one false xs0 X) (Y := one false xs1 X) (a := 0) (b := 0) (p := 0)
    (x := ray false xs0 X) rfl rfl

theorem G01_r1 : G01.rayRef 0 1 = some (ray (sg DA xL xs1) xs1 (ren odd X)) := by
  rw [sgA (.inr rfl)]
  exact fuse_refYb (X := one false xs0 X) (Y := one false xs1 X) (a := 0) (b := 0) (q := 0)
    (y := ray false xs1 X) rfl rfl

theorem G23_ref {k p : Nat} {x : Term signature} (h : G23.rayRef k p = some x) :
    (k = 0 ∧ x = ray false xs2 X) ∨ (k = 1 ∧ x = ray false xs3 X) := by
  rcases gl_ref (V := one false xs2 X) (T := one false xs3 X) h with ⟨hk, h⟩ | ⟨hk, h⟩
  · obtain ⟨h0, -, rfl⟩ := unary_rayRef h; exact .inl ⟨by omega, rfl⟩
  · obtain ⟨h0, -, rfl⟩ := unary_rayRef h; exact .inr ⟨by omega, rfl⟩

/-- **A star of a test side with no opposite ray is isolated**: if every star of `G ⊎ T` reaches
every other, each star of `T` has a ray `!σℓ ℓ(t)`. -/
theorem star_has_ray {G T : RawConstellation signature} {S : StableSite → Prop}
    {σ : StableSite → Bool} (hG : VSide G S σ) (hT : PreTest T S σ)
    (hreach : ∀ o o' : (Gl G T).Occurrence, (Gl G T).LinkReach selectStable o.val o'.val)
    {a k : Nat} (ha : (G a).isSome) (hk : (T k).isSome) :
    ∃ ℓ p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t) := by
  refine Classical.byContradiction fun hno => ?_
  have := gl_closed hG hT (fun n => n = 2 * k + 1) (fun a b H => ?_)
    (hreach ⟨_, gl_occT hk⟩ ⟨_, gl_occV ha⟩) rfl
  · simp only at this; omega
  · obtain ⟨ℓ, k1, p, k', p', w, t, h1, h2, -, rfl, rfl⟩ := H
    simp only
    constructor
    · intro h; omega
    · intro h
      have : k' = k := by omega
      subst this
      exact (hno ⟨ℓ, p', t, h2⟩).elim

/-- **F2: no member of `X₀ ⊗ X₁` has `+u₀` and `+u₁` in one star** (a double link with the
fused generic witness of `X₀^⊥ ⅋ X₁^⊥`, `no_double`). -/
theorem mA_noDouble {m : RawConstellation signature} (hm : oitests DA xL m) {k p q : Nat}
    {t t' : Term signature} (h0 : m.rayRef k p = some (ray true xs0 t))
    (h1 : m.rayRef k q = some (ray true xs1 t')) : False := by
  have I := ifaceC DA xL
  obtain ⟨hP, htree, -⟩ := I.tests hm
  obtain ⟨hac, -⟩ := htree wit01
  obtain ⟨-, gG⟩ := I.gen wit01
  have e0 : (!sg DA xL xs0) = true := by rw [sgA (.inl rfl)]; rfl
  have e1 : (!sg DA xL xs1) = true := by rw [sgA (.inr rfl)]; rfl
  rw [← e0] at h0
  rw [← e1] at h1
  exact no_double hac ((gl_refV 0 0).trans G01_r0) ((gl_refT k p).trans h0)
    (vt_dual gG.vside hP G01_r0 h0 (gG.typed G01_r0 h0)) ((gl_refV 0 1).trans G01_r1)
    ((gl_refT k q).trans h1) (vt_dual gG.vside hP G01_r1 h1 (gG.typed G01_r1 h1)) (by decide)

/-- **F1: every star of a member of `X₀ ⊗ X₁` carries `+u₀` or `+u₁`.** -/
theorem mA_ray {m : RawConstellation signature} (hm : oitests DA xL m) {k : Nat}
    (hk : (m k).isSome) : ∃ ℓ p t, (ℓ = xs0 ∨ ℓ = xs1) ∧ m.rayRef k p = some (ray true ℓ t) := by
  have I := ifaceC DA xL
  obtain ⟨hP, htree, -⟩ := I.tests hm
  obtain ⟨-, hreach⟩ := htree wit01
  obtain ⟨-, gG⟩ := I.gen wit01
  obtain ⟨ℓ, p, t, h⟩ := star_has_ray gG.vside hP hreach (a := 0) rfl hk
  have hℓ := (loc_ray hP.loc h).2
  rw [sgA hℓ] at h
  exact ⟨ℓ, p, t, sxA_iff hℓ, h⟩

/-- **F3: a member of `X₂ ⅋ X₃` has one star holding `+u₂` and `+u₃`** (the two stars of the
generic witness of `X₂^⊥ ⊗ X₃^⊥` are joined only through it). -/
theorem mB_both {m : RawConstellation signature} (hm : oitests DB xR m) :
    ∃ k p q t t', m.rayRef k p = some (ray true xs2 t) ∧ m.rayRef k q = some (ray true xs3 t') := by
  refine Classical.byContradiction fun hno => ?_
  have I := ifaceC DB xR
  obtain ⟨hP, htree, -⟩ := I.tests hm
  obtain ⟨-, hreach⟩ := htree wit23
  obtain ⟨-, gG⟩ := I.gen wit23
  have := gl_closed gG.vside hP
    (fun n => n = 0 ∨ (n % 2 = 1 ∧ ∃ p t, m.rayRef (n / 2) p = some (ray true xs2 t)))
    (fun a b H => ?_) (hreach ⟨0, gl_occV (k := 0) rfl⟩ ⟨2, gl_occV (k := 1) rfl⟩) (.inl rfl)
  · simp at this
  · obtain ⟨ℓ, k1, p1, k', p', w, t, h1, h2, -, rfl, rfl⟩ := H
    have hℓ := (loc_ray hP.loc h2).2
    rw [sgB hℓ] at h2
    simp only [show (2 * k' + 1) % 2 = 1 by omega, show (2 * k' + 1) / 2 = k' by omega,
      true_and]
    rcases G23_ref h1 with ⟨rfl, e⟩ | ⟨rfl, e⟩
    · obtain ⟨-, rfl, -⟩ := ray_inj e
      exact ⟨fun _ => .inr ⟨p', t, h2⟩, fun _ => .inl rfl⟩
    · obtain ⟨-, rfl, -⟩ := ray_inj e
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | ⟨h, -⟩ <;> omega
      · rcases h with h | ⟨p, t₂, h⟩
        · omega
        · exact (hno ⟨k', p, p', t₂, t, h, h2⟩).elim

/-- **F4: a member of `X₂ ⅋ X₃` has no other star.** -/
theorem mB_one {m : RawConstellation signature} (hm : oitests DB xR m) {kb p : Nat}
    {t : Term signature} (h2 : m.rayRef kb p = some (ray true xs2 t)) {q : Nat}
    {t' : Term signature} (h3 : m.rayRef kb q = some (ray true xs3 t')) {k : Nat}
    (hk : (m k).isSome) : k = kb := by
  have I := ifaceC DB xR
  obtain ⟨hP, htree, -⟩ := I.tests hm
  obtain ⟨-, hreach⟩ := htree wit23
  obtain ⟨-, gG⟩ := I.gen wit23
  obtain ⟨ℓ, p', t'', h⟩ := star_has_ray gG.vside hP hreach (a := 0) rfl hk
  have hℓ := (loc_ray hP.loc h).2
  have e : (!sg DB xR ℓ) = true := by rw [sgB hℓ]; rfl
  rcases sxB_iff hℓ with rfl | rfl
  · rw [← e] at h2; have := hP.uniq h h2; simp only [Prod.mk.injEq] at this; exact this.1
  · rw [← e] at h3; have := hP.uniq h h3; simp only [Prod.mk.injEq] at this; exact this.1

/-- The ranks: `X₂ ⅋ X₃`'s member star 0, `Tx`'s stars 1, `X₀ ⊗ X₁`'s member stars 2. -/
def ρx (n : Nat) : Nat := if n % 4 = 3 then 0 else if n % 4 = 1 then 2 else 1

theorem ρx_T (k : Nat) : ρx (2 * k) = 1 := by
  unfold ρx; repeat' split
  all_goals omega

theorem ρx_A {k : Nat} (h : k % 2 = 0) : ρx (2 * k + 1) = 2 := by
  unfold ρx; repeat' split
  all_goals omega

theorem ρx_B {k : Nat} (h : k % 2 = 1) : ρx (2 * k + 1) = 0 := by
  unfold ρx; repeat' split
  all_goals omega

/-- **The gluing of `Tx` with a member of `X₀ ⊗ X₁` and one of `X₂ ⅋ X₃`.** The union is the tree
`a₀ — T₀ — b — T₁ — a₁` (`b` the one star of the `⅋` member, `aᵢ` the stars of the `⊗` member,
possibly absent); `Tx` is a generic side, so it imposes nothing. -/
theorem glue_x {mA mB : RawConstellation signature} (hA : oitests DA xL mA)
    (hB : oitests DB xR mB) : OOneAt SCx Tx (mA.disjointUnion mB) := by
  have pA : PreTest mA SxA σT :=
    preTest_congr (Iface.tests (ifaceC DA xL) hA).1 fun ℓ h => (sgA h).symm
  have pB : PreTest mB SxB σT :=
    preTest_congr (Iface.tests (ifaceC DB xR) hB).1 fun ℓ h => (sgB h).symm
  have pT : PreTest (mA.disjointUnion mB) SCx σT :=
    PreTest.union pA pB (formulaSites_apart (.tensor (.atom 0) (.atom 1)) (.par (.atom 2) (.atom 3)) r₀)
      fun _ h => h
  obtain ⟨kb, p2, p3, t2, t3, h2, h3⟩ := mB_both hB
  obtain ⟨NA, hNA⟩ := hA.1.1.1
  obtain ⟨NB, hNB⟩ := hB.1.1.1
  obtain ⟨κ, hκ⟩ := gen_cons Tx_gen pT
  have r2 : (mA.disjointUnion mB).rayRef (2 * kb + 1) p2 = some (ray (!σT xs2) xs2 t2) :=
    (gl_refT (V := mA) kb p2).trans h2
  have r3 : (mA.disjointUnion mB).rayRef (2 * kb + 1) p3 = some (ray (!σT xs3) xs3 t3) :=
    (gl_refT (V := mA) kb p3).trans h3
  have l0 := gl_link Tx_vside pT Tx_r01 r2 (unif_var 1 _)
  have l1 := gl_link Tx_vside pT Tx_r11 r3 (unif_var 1 _)
  refine gl_glue Tx_vside pT (supp_union Tx_support (supp_union hNA hNB)) ρx
    (fun a b H => ?_) (fun i p q b c hb hc lb lc => ?_) κ (Cons.solves hκ)
    (o := 2 * (2 * kb + 1) + 1) (gl_occT (occ_of_rayRef r2)) (fun o' => ?_)
  · -- ranks change by one
    obtain ⟨ℓ, k, p, k', p', w, t, -, -, -, rfl, rfl⟩ := H
    rw [ρx_T]
    rcases Nat.mod_two_eq_zero_or_one k' with e | e
    · rw [ρx_A e]; exact .inl rfl
    · rw [ρx_B e]; exact .inr rfl
  · -- at most one link down per star
    rcases Nat.mod_two_eq_zero_or_one i with ei | ei
    · -- a star of `Tx`: its one link down is at `u₂` or `u₃`, position 1
      have down : ∀ p b, (VT Tx (mA.disjointUnion mB) σT (i, p) b ∨
          VT Tx (mA.disjointUnion mB) σT b (i, p)) → ρx b.1 < ρx i → p = 1 := by
        intro p b hb lb
        rcases hb with hb | hb
        · obtain ⟨ℓ, k, p0, k', p', w, t, h1, h2', -, e1, rfl⟩ := hb
          simp only [Prod.mk.injEq] at e1
          obtain ⟨rfl, rfl⟩ := e1
          rw [ρx_T] at lb
          rcases gl_ref (V := mA) (T := mB) h2' with ⟨hk', h2''⟩ | ⟨hk', h2''⟩
          · rw [ρx_A hk'] at lb; omega
          · have hℓ := sxB_iff (loc_ray pB.loc h2'').2
            rcases Tx_ref h1 with ⟨-, -, e⟩ | ⟨-, rfl, -⟩ | ⟨-, -, e⟩ | ⟨-, rfl, -⟩
            · obtain ⟨-, rfl, -⟩ := ray_inj e
              rcases hℓ with h | h <;> exact absurd h (by decide)
            · rfl
            · obtain ⟨-, rfl, -⟩ := ray_inj e
              rcases hℓ with h | h <;> exact absurd h (by decide)
            · rfl
        · have := (vt_parity hb).2; simp only at this; omega
      exact (down p b hb lb).trans (down q c hc lc).symm
    · -- a star of a member
      have up : ∀ p b, (VT Tx (mA.disjointUnion mB) σT (i, p) b ∨
          VT Tx (mA.disjointUnion mB) σT b (i, p)) → ρx b.1 < ρx i →
          (i / 2) % 2 = 0 ∧ ∃ ℓ t, (ℓ = xs0 ∨ ℓ = xs1) ∧
            mA.rayRef (i / 2 / 2) p = some (ray true ℓ t) := by
        intro p b hb lb
        rcases hb with hb | hb
        · have := (vt_parity hb).1; simp only at this; omega
        · obtain ⟨ℓ, k, p0, k', p', w, t, h1, h2', -, rfl, e2⟩ := hb
          simp only [Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          rw [ρx_T] at lb
          rcases gl_ref (V := mA) (T := mB) h2' with ⟨hk', h2''⟩ | ⟨hk', h2''⟩
          · have hℓ := (loc_ray pA.loc h2'').2
            refine ⟨by omega, ℓ, t, sxA_iff hℓ, ?_⟩
            rw [show (2 * k' + 1) / 2 = k' by omega]
            exact h2''
          · rw [ρx_B hk'] at lb; omega
      obtain ⟨-, ℓ, t, hℓ, hp⟩ := up p b hb lb
      obtain ⟨-, ℓ', t', hℓ', hq⟩ := up q c hc lc
      rcases hℓ with rfl | rfl <;> rcases hℓ' with rfl | rfl
      · have := pA.uniq (ℓ := xs0) hp hq; simp only [Prod.mk.injEq] at this; exact this.2
      · exact (mA_noDouble hA hp hq).elim
      · exact (mA_noDouble hA hq hp).elim
      · have := pA.uniq (ℓ := xs1) hp hq; simp only [Prod.mk.injEq] at this; exact this.2
  · -- the root reaches every star
    have root0 : (Gl Tx (mA.disjointUnion mB)).LinkReach selectStable
        (2 * (2 * kb + 1) + 1) 0 := (RawConstellation.LinkReach.single l0).symm
    have root1 : (Gl Tx (mA.disjointUnion mB)).LinkReach selectStable
        (2 * (2 * kb + 1) + 1) 2 := (RawConstellation.LinkReach.single l1).symm
    obtain ⟨n, hn⟩ := o'
    simp only
    rcases gl_occ hn with ⟨e, h⟩ | ⟨e, h⟩
    · have := Tx_support _ h
      rcases (by omega : n = 0 ∨ n = 2) with rfl | rfl
      · exact root0
      · exact root1
    · rcases gl_occ (V := mA) (T := mB) h with ⟨e', h'⟩ | ⟨e', h'⟩
      · obtain ⟨ℓ, p, t, hℓ, hr⟩ := mA_ray hA h'
        have hr' : (mA.disjointUnion mB).rayRef (2 * (n / 2 / 2)) p = some (ray (!σT ℓ) ℓ t) :=
          (gl_refV (T := mB) _ p).trans hr
        rw [show n = 2 * (2 * (n / 2 / 2)) + 1 by omega]
        rcases hℓ with rfl | rfl
        · exact root0.tail (gl_link Tx_vside pT Tx_r00 hr' (unif_X _))
        · exact root1.tail (gl_link Tx_vside pT Tx_r10 hr' (unif_X _))
      · have := mB_one hB h2 h3 h'
        rw [show n = 2 * (2 * kb + 1) + 1 by omega]
        exact .refl

/-- **`Tx` is a test of `C = (X₀ ⊗ X₁) ⊗ (X₂ ⅋ X₃)` at `r₀`** (in `𝒰ᵒ`): it is orthogonal to
every `m_A ⊎ m_B` (`glue_x`), hence to `(⟦X₀ ⊗ X₁⟧ ⊙ ⟦X₂ ⅋ X₃⟧)^⊥⊥`. -/
theorem tx_test : oitests Cx r₀ Tx := by
  refine PreBehaviour.subset_biorthogonalIn (fun _ _ => OOneAt.symm) (fun _ h => h.1) Tx
    ⟨Tx_OU, fun Φ hΦ => ?_⟩
  obtain ⟨mA, mB, hA, hB, rfl⟩ := hΦ
  exact (glue_x (memA_test hA) (memB_test hB)).symm

abbrev yL : SequentVertex := child r₁ .left
abbrev yR : SequentVertex := child r₁ .right
abbrev ys0 : StableSite := .address (child yL .left)
abbrev ys1 : StableSite := .address (child yL .right)
abbrev ys2 : StableSite := .address (child yR .left)
abbrev ys3 : StableSite := .address (child yR .right)

theorem fuse11_ref {c c' : Bool} {ℓ ℓ' : StableSite} {w w' : Term signature} {n p : Nat}
    {x : Term signature} (h : (fuse (one c ℓ w) 0 (one c' ℓ' w') 0).rayRef n p = some x) :
    n = 0 ∧ (x = ray c ℓ (ren evn w) ∨ x = ray c' ℓ' (ren odd w')) := by
  rcases fuse_ref_cases h with ⟨k, x₀, h₀, rfl, rfl⟩ | ⟨k, q, y₀, h₀, H⟩
  · obtain ⟨rfl, -, rfl⟩ := unary_rayRef h₀
    exact ⟨rfl, .inl rfl⟩
  · obtain ⟨rfl, -, rfl⟩ := unary_rayRef h₀
    rcases H with ⟨-, rfl, -, rfl⟩ | ⟨h, -⟩
    · exact ⟨rfl, .inr rfl⟩
    · exact (h rfl).elim

theorem union11_ref {c c' : Bool} {ℓ ℓ' : StableSite} {w w' : Term signature} {n p : Nat}
    {x : Term signature} (h : ((one c ℓ w).disjointUnion (one c' ℓ' w')).rayRef n p = some x) :
    (n = 0 ∧ x = ray c ℓ w) ∨ (n = 1 ∧ x = ray c' ℓ' w') := by
  rcases gl_ref (V := one c ℓ w) (T := one c' ℓ' w') h with ⟨hk, h⟩ | ⟨hk, h⟩
  · obtain ⟨h0, -, rfl⟩ := unary_rayRef h; exact .inl ⟨by omega, rfl⟩
  · obtain ⟨h0, -, rfl⟩ := unary_rayRef h; exact .inr ⟨by omega, rfl⟩

/-- **The partitions of the witnesses of `C^⊥ = (X₀^⊥ ⅋ X₁^⊥) ⅋ (X₂^⊥ ⊗ X₃^⊥)`**: the rays at
`v₀` and `v₁` share a star, and the rays at `v₂` and `v₃` never do. -/
theorem Dx_shape {W G : RawConstellation signature} (hw : WitF Dx r₁ W G) :
    (∀ {n n' p p' : Nat} {b b' : Bool} {w w' : Term signature},
      W.rayRef n p = some (ray b ys0 w) → W.rayRef n' p' = some (ray b' ys1 w') → n = n') ∧
    (∀ {n p q : Nat} {b b' : Bool} {w w' : Term signature},
      W.rayRef n p = some (ray b ys2 w) → W.rayRef n q = some (ray b' ys3 w') → False) := by
  obtain ⟨W₁, G₁, W₂, G₂, a, b, h₁, h₂, ha, hb, rfl, rfl⟩ := hw
  obtain ⟨X₁, GX, Y₁, GY, a₁, b₁, ⟨rfl, w₀, -, -, rfl⟩, ⟨rfl, w₁, -, -, rfl⟩, ha₁, hb₁, rfl, rfl⟩ := h₁
  obtain ⟨X₂, GX₂, Y₂, GY₂, ⟨rfl, w₂, -, -, rfl⟩, ⟨rfl, w₃, -, -, rfl⟩, rfl, rfl⟩ := h₂
  have e1 := one_star_occ _ ha₁
  have e2 := one_star_occ _ hb₁
  subst e1 e2
  -- a ray of the fusion at a site of the `⅋` part sits in star `0`
  have left : ∀ {n p : Nat} {bb : Bool} {ℓ : StableSite} {w : Term signature},
      (ℓ = ys0 ∨ ℓ = ys1) → (fuse (fuse (one false ys0 w₀) 0 (one false ys1 w₁) 0) a
        ((one false ys2 w₂).disjointUnion (one false ys3 w₃)) b).rayRef n p =
        some (ray bb ℓ w) → n = 0 := by
    intro n p bb ℓ w hℓ h
    rcases fuse_ref_cases h with ⟨k, x₀, h₀, rfl, -⟩ | ⟨k, q, y₀, h₀, H⟩
    · rw [(fuse11_ref h₀).1]
    · exfalso
      rcases union11_ref h₀ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;>
        (obtain ⟨-, e', -⟩ := ray_inj e; subst e'
         rcases hℓ with h | h <;> exact absurd h (by decide))
  -- the stars of the rays at `v₂` and `v₃`
  have right : ∀ {n p : Nat} {bb : Bool} {ℓ : StableSite} {w : Term signature} (j : Nat),
      (j = 0 ∧ ℓ = ys2 ∨ j = 1 ∧ ℓ = ys3) → (fuse (fuse (one false ys0 w₀) 0 (one false ys1 w₁) 0)
        a ((one false ys2 w₂).disjointUnion (one false ys3 w₃)) b).rayRef n p =
        some (ray bb ℓ w) → (j = b ∧ n = 2 * a) ∨ (j ≠ b ∧ n = 2 * j + 1) := by
    intro n p bb ℓ w j hj h
    rcases fuse_ref_cases h with ⟨k, x₀, h₀, -, e⟩ | ⟨k, q, y₀, h₀, H⟩
    · exfalso
      rcases fuse11_ref h₀ with ⟨-, rfl | rfl⟩ <;> split at e <;>
        (first | (obtain ⟨-, e', -⟩ := ray_inj e) | (obtain ⟨-, e', -⟩ := ray_inj (ren_ray _ _ _ _ ▸ e))) <;>
        subst e' <;> rcases hj with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
    · rcases union11_ref h₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases H with ⟨h1, h2, -, e⟩ | ⟨h1, h2, -, e⟩ <;>
        obtain ⟨-, e', -⟩ := ray_inj e <;>
        rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        first
          | exact .inl ⟨h1, h2⟩
          | exact .inr ⟨h1, h2⟩
          | (subst h; exact absurd e' (by decide))
  refine ⟨fun h h' => (left (.inl rfl) h).trans (left (.inr rfl) h').symm, fun h h' => ?_⟩
  rcases right 0 (.inl ⟨rfl, rfl⟩) h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases right 1 (.inr ⟨rfl, rfl⟩) h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega

/-- **Step 2 at `⊗`, the counterexample.** `Tx` is a test of `C = (X₀ ⊗ X₁) ⊗ (X₂ ⅋ X₃)` at `r₀`
(`tx_test`), but for any wiring `ρ : uᵢ ↦ vᵢ` no witness of `C^⊥` at `r₁` is compatible with it.
Already the first clause (`fwd`: each star of `Tx` inside one star of the witness) fails: it
needs `v₀, v₂` in one star and `v₁, v₃` in one star, while every witness puts `v₀, v₁` together
and `v₂, v₃` apart. -/
theorem tx_no_compat (ρ : StableSite → StableSite) (h0 : ρ xs0 = ys0) (h1 : ρ xs1 = ys1)
    (h2 : ρ xs2 = ys2) (h3 : ρ xs3 = ys3) :
    ¬ ∃ W G f θ, WitF Dx r₁ W G ∧ Compat ρ (sg Cx r₀) Tx W f θ := by
  rintro ⟨W, G, f, θ, hw, hC⟩
  have s : ∀ ℓ, (!sg Cx r₀ ℓ) = false := fun ℓ => by simp [sg, negLeaf]
  have r00 : Tx.rayRef 0 0 = some (ray (!sg Cx r₀ xs0) xs0 X) := by rw [s]; exact Tx_r00
  have r01 : Tx.rayRef 0 1 = some (ray (!sg Cx r₀ xs2) xs2 Yv) := by rw [s]; exact Tx_r01
  have r10 : Tx.rayRef 1 0 = some (ray (!sg Cx r₀ xs1) xs1 X) := by rw [s]; exact Tx_r10
  have r11 : Tx.rayRef 1 1 = some (ray (!sg Cx r₀ xs3) xs3 Yv) := by rw [s]; exact Tx_r11
  obtain ⟨q0, e0⟩ := hC.fwd r00
  obtain ⟨q2, e2⟩ := hC.fwd r01
  obtain ⟨q1, e1⟩ := hC.fwd r10
  obtain ⟨q3, e3⟩ := hC.fwd r11
  rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  obtain ⟨same, apart⟩ := Dx_shape hw
  have := same e0 e1
  rw [← this] at e3
  exact apart e2 e3

end TensorCounterexample

/-! ## E. Equality versus instances: the nested sequent's `A₃` -/

section Instances

/-- The wiring of the nested sequent: `uᵢ ↦ vᵢ`. -/
def ρn (ℓ : StableSite) : StableSite :=
  if ℓ = u0 then v0 else if ℓ = u1 then v1 else if ℓ = u2 then v2 else ℓ

theorem ρn_u0 : ρn u0 = v0 := by unfold ρn; decide
theorem ρn_u1 : ρn u1 = v1 := by unfold ρn; decide
theorem ρn_u2 : ρn u2 = v2 := by unfold ρn; decide

theorem sgFL (ℓ : StableSite) : (!sg FL r₀ ℓ) = false := by simp [sg, negLeaf]

/-- **In a witness of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`, the payload at `v₁` is renamed into odd
variables** (`fuse` renames the second side `x ↦ 2x+1`). -/
theorem FR_wit_v1 {W G : RawConstellation signature} (hw : WitF FR r₁ W G) {n p : Nat} {b : Bool}
    {w : Term signature} (h : W.rayRef n p = some (ray b v1 w)) : ∃ w₁, w = ren odd w₁ := by
  obtain ⟨W₁, G₁, W₂, G₂, h₁, h₂, rfl, rfl⟩ := hw
  obtain ⟨X₁, GX, Y₁, GY, a₁, b₁, ⟨rfl, w₀, -, -, rfl⟩, ⟨rfl, w₁, -, -, rfl⟩, ha₁, hb₁, rfl, rfl⟩ := h₁
  obtain ⟨rfl, w₂, -, -, rfl⟩ := h₂
  have e1 := one_star_occ _ ha₁
  have e2 := one_star_occ _ hb₁
  subst e1 e2
  rcases gl_ref h with ⟨-, h⟩ | ⟨-, h⟩
  · rcases (fuse11_ref h).2 with e | e
    · obtain ⟨-, e', -⟩ := ray_inj e; exact absurd e' (by decide)
    · obtain ⟨-, -, rfl⟩ := ray_inj e; exact ⟨w₁, rfl⟩
  · obtain ⟨-, -, e⟩ := unary_rayRef h
    obtain ⟨-, e', -⟩ := ray_inj e; exact absurd e' (by decide)

/-- `ren odd w₁` has only odd variables, so it is not `1·X` (`X` is the variable `0`). -/
theorem ren_odd_ne (w₁ : Term signature) : ren odd w₁ ≠ dot (idxTerm 1) X := by
  intro e
  let β : Nat → Term signature := fun x => if x = 0 then idxTerm 0 else .var x
  have h1 : Term.subst β (ren odd w₁) = ren odd w₁ := by
    rw [subst_ren]
    unfold ren
    congr 1
  rw [e, subst_dot, subst_idxTerm] at h1
  have h2 := (dot_inj h1).2
  have h3 : Term.subst β X = idxTerm 0 := rfl
  rw [h3] at h2
  exact absurd h2 (by simp [idxTerm, branchTerm, X])

/-- **Equality is not enough beyond the atoms.** `A₃` is a test of `(X₀ ⊗ X₁) ⅋ X₂`
(`A3_test`); its main star shares `X` between `−u₀(0·(0·X))` and `−u₁(1·X)`. No witness of
`C^⊥` is compatible with it by equality of payloads (`θ` the identity): a fused witness star
renames its two sides apart. -/
theorem A3_no_equality :
    ¬ ∃ W G f, WitF FR r₁ W G ∧ Compat ρn (sg FL r₀) A3 W f idθ := by
  rintro ⟨W, G, f, hw, hC⟩
  have r : A3.rayRef 0 1 = some (ray (!sg FL r₀ u1) u1 (dot (idxTerm 1) X)) := by
    rw [sgFL]; rfl
  obtain ⟨q, hq⟩ := hC.fwd r
  have hρ : ρn u1 = v1 := ρn_u1
  rw [hρ, subst_var_self] at hq
  obtain ⟨w₁, e⟩ := FR_wit_v1 hw hq
  exact ren_odd_ne w₁ e.symm

theorem ground_ren {g : Term signature} (hg : Ground g) (f : Nat → Nat) : ren f g = g := hg _

/-- `A₃`'s compatible witness: the main star grounded (`X ↦ c`), the other star unchanged. -/
abbrev cg : Term signature := idxTerm 0
abbrev g0 : Term signature := dot (idxTerm 0) (dot (idxTerm 0) cg)
abbrev g1 : Term signature := dot (idxTerm 1) cg
abbrev t2 : Term signature := dot (idxTerm 2) (dot (idxTerm 1) X)
abbrev W3 : RawConstellation signature :=
  (fuse (one false v0 g0) 0 (one false v1 g1) 0).disjointUnion (one false v2 t2)
abbrev G3 : RawConstellation signature :=
  (fuse (one false v0 X) 0 (one false v1 X) 0).disjointUnion (one false v2 X)
abbrev θ3 (k : Nat) : Nat → Term signature := if k = 0 then fun _ => cg else Term.var

theorem gcg : Ground cg := fun θ => subst_idxTerm θ 0
theorem gg0 : Ground g0 := ground_idx 0 (ground_idx 0 gcg)
theorem gg1 : Ground g1 := ground_idx 1 gcg

theorem W3_ref {n p : Nat} {x : Term signature} (h : W3.rayRef n p = some x) :
    (n = 0 ∧ (x = ray false v0 g0 ∨ x = ray false v1 g1)) ∨ (n = 1 ∧ x = ray false v2 t2) := by
  rcases gl_ref h with ⟨e, h⟩ | ⟨e, h⟩
  · obtain ⟨h0, hx⟩ := fuse11_ref h
    rw [ground_ren gg0, ground_ren gg1] at hx
    exact .inl ⟨by omega, hx⟩
  · obtain ⟨h0, -, rfl⟩ := unary_rayRef h
    exact .inr ⟨by omega, rfl⟩

/-- **With instances, `A₃` transports.** Grounding the main star (`X ↦ c`, a per-star instance)
gives the fused witness `[−v₀(0·(0·c)), −v₁(1·c)] ⊎ [−v₂(2·(1·X))]` of `C^⊥`, compatible with
`A₃`. -/
theorem A3_instance :
    ∃ W G f θ, WitF FR r₁ W G ∧ Compat ρn (sg FL r₀) A3 W f θ := by
  have u0' : Unif g0 (dot (idxTerm 0) X) :=
    ⟨Term.var, fun _ => dot (idxTerm 0) cg, by rw [subst_var_self, subst_dot, subst_idxTerm]; rfl⟩
  have u1' : Unif g1 (dot (idxTerm 1) X) :=
    ⟨Term.var, fun _ => cg, by rw [subst_var_self, subst_dot, subst_idxTerm]; rfl⟩
  have u2' : Unif t2 (dot (idxTerm 2) X) :=
    ⟨Term.var, fun _ => dot (idxTerm 1) X, by rw [subst_var_self, subst_dot, subst_idxTerm]; rfl⟩
  have p0 : PlainTerm g0 := plain_idx 0 (plain_idx 0 (plainTerm_idxTerm 0))
  have p1 : PlainTerm g1 := plain_idx 1 (plainTerm_idxTerm 0)
  have p2 : PlainTerm t2 := plain_idx 2 (plain_idx 1 plainTerm_X)
  have r00 : W3.rayRef 0 0 = some (ray false v0 g0) := by
    have := fuse_refXa (X := one false v0 g0) (Y := one false v1 g1) (a := 0) (b := 0) (p := 0)
      (x := ray false v0 g0) rfl rfl
    rw [ren_ray, ground_ren gg0] at this
    exact (gl_refV 0 0).trans this
  have r01 : W3.rayRef 0 1 = some (ray false v1 g1) := by
    have := fuse_refYb (X := one false v0 g0) (Y := one false v1 g1) (a := 0) (b := 0) (q := 0)
      (y := ray false v1 g1) rfl rfl
    rw [ren_ray, ground_ren gg1] at this
    exact (gl_refV 0 1).trans this
  have r10 : W3.rayRef 1 0 = some (ray false v2 t2) := (gl_refT 0 0).trans rfl
  refine ⟨W3, G3, id, θ3, ⟨_, _, _, _, ⟨_, _, _, _, 0, 0, ⟨rfl, g0, p0, negS_testO p0 u0', rfl⟩,
    ⟨rfl, g1, p1, negS_testO p1 u1', rfl⟩, rfl, rfl, rfl, rfl⟩, ⟨rfl, t2, p2, negS_testO p2 u2', rfl⟩,
    rfl, rfl⟩, ⟨fun {ℓ k p t} hr => ?_, fun {k q x} hk hr => ?_, fun k hk => ?_,
    fun k k' _ _ e => e, fun n hn hno q x hr => ?_⟩⟩
  · rw [sgFL] at hr ⊢
    rcases A3_ref hr with ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ | ⟨rfl, rfl, e⟩ <;>
      obtain ⟨-, rfl, rfl⟩ := ray_inj e
    · refine ⟨0, ?_⟩
      have : ρn u0 = v0 := ρn_u0
      rw [this]
      simp only [id, θ3, ↓reduceIte, subst_dot, subst_idxTerm]
      exact r00
    · refine ⟨1, ?_⟩
      have : ρn u1 = v1 := ρn_u1
      rw [this]
      simp only [id, θ3, ↓reduceIte, subst_dot, subst_idxTerm]
      exact r01
    · refine ⟨0, ?_⟩
      have : ρn u2 = v2 := ρn_u2
      rw [this]
      simp only [id, θ3, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
      rw [subst_var_self]
      exact r10
  · simp only [id] at hr
    rcases A3_occ hk with rfl | rfl <;> rcases W3_ref hr with ⟨h0, rfl | rfl⟩ | ⟨h0, rfl⟩ <;>
      first | omega | skip
    · refine ⟨u0, 0, dot (idxTerm 0) (dot (idxTerm 0) X), rfl, ?_⟩
      rw [sgFL]; simp only [θ3, ↓reduceIte, subst_dot, subst_idxTerm]
      have : ρn u0 = v0 := ρn_u0
      rw [this]; rfl
    · refine ⟨u1, 1, dot (idxTerm 1) X, rfl, ?_⟩
      rw [sgFL]; simp only [θ3, ↓reduceIte, subst_dot, subst_idxTerm]
      have : ρn u1 = v1 := ρn_u1
      rw [this]; rfl
    · refine ⟨u2, 0, t2, rfl, ?_⟩
      rw [sgFL]; simp only [θ3, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
      rw [subst_var_self]
      have : ρn u2 = v2 := ρn_u2
      rw [this]
  · rcases A3_occ hk with rfl | rfl
    · exact occ_of_rayRef r00
    · exact occ_of_rayRef r10
  · exfalso
    have n0 := hno 0 rfl
    have n1 := hno 1 rfl
    simp only [id] at n0 n1
    rcases W3_ref hr with ⟨h0, -⟩ | ⟨h0, -⟩ <;> omega

end Instances

end TranscendentalSyntax.MLL.ProbeV0Transport
