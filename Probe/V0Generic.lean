import Probe.V0Nested

/-!
# Probe (experiment only, #58 C3): one generic connective step for (V0) in `𝒰ᵒ`

An **interaction interface** for a behaviour `M` at sites `S` (members of sign `σ ℓ` at `ℓ`),
`Iface M S σ Wit`, and its preservation by `⊗` and `⅋`, generically in the premises.

- (i) structural: generic members (`GenSide`: one ray per site, variable payloads distinct in a
  star; any star partition). Every test is a test side (`PreTest`) and a tree with each of them.
- (iii) observational: witness members (`Twin`s of a generic member, any plain payloads) and,
  for each witness ray, a one-off member carrying only that payload (`OneOff`).
- (ii) constraint, derived on every test (`Iface.tests`): typing (`Typed`, each ray unifies with
  the witness's ray at its site; from the one-off members by `forcing`) and the joint clause
  (`Cons`, one substitution per star on both sides; from the witnesses by `bridge`).

The steps: `Iface.tensor` (witnesses: unions) and `Iface.par` (witnesses: fusions of one star of
each side, `fuse`, variables renamed apart). With `Iface.atom` this gives an interface for every
MLL formula (`iface_all`, `tests_all`); `tensor_joint`, `left_joint`, `left_typed`,
`left_exclusion` and `right_joint` recover clauses of `V0Tree`'s and `V0Nested`'s shape lemmas.

General facts used: `class_solution` (a one-class tree is solved by one substitution per star),
`cut_edge` (a link of an acyclic constellation is a bridge), `acyclic_transfer` (the library's
`Contraction`), and the library's `DependencyAcyclic.of_sides` for the fused gluing.

Scope: the reconstructed objective-instance universe `𝒰ᵒ` (`ProbeV0Obj.OU`), narrower than
ES2022's objective fragment after Def 2.2; counting classes, the library's ray-injective
execution, #292's linear base, stable sites. A reconstruction (#58's label 6), not ES2022
Def 6.1, Def 6.13 or Thm 6.14 as printed. Necessary conditions on tests only: no claim that the
witnesses are all the members, nor that the conditions characterise the tests. No proof-net
(vehicle) induction.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Generic

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples

/-! ## A. Extraction: a one-class tree is solved by one substitution per star -/

section Extraction

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **The converse of `tree_singleClass`.** With bounded support, at most one partner per ray, an
acyclic dependency graph and every star reaching every star, one correct saturated class gives one
substitution per star solving every link (`LinksSolvedByS`). The class's diagram has a vertex at
every star (`exists_vertex_of_reach`), only one (`TreeComponent.vertex_injective`, #151's forest
lemma), and its solution, scopes forgotten, is the family. Variables shared inside a star are
respected: each star has one substitution for all of its rays. -/
theorem class_solution (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hac : DependencyAcyclic Φ B) (hsc : Φ.SingleClass B)
    (hreach : ∀ o o' : Φ.Occurrence, Φ.LinkReach B o.val o'.val) :
    ∃ κ : Nat → Nat → Term σ, LinksSolvedByS Φ B κ := by
  obtain ⟨D, -⟩ := hsc
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp
    D.onRaw_saturated
  let δ := D.onRaw
  let v₀ : Fin δ.presentation.graph.vertexCount := ⟨0, δ.connected.1⟩
  have hocc : (Φ (δ.presentation.map.vertex v₀)).isSome := δ.presentation.map.vertexDefined v₀
  have hv : ∀ j, (Φ j).isSome → ∃ v, δ.presentation.map.vertex v = j := fun j hj =>
    PresentedDiagram.exists_vertex_of_reach hone δ hθ hsat rfl (hreach ⟨_, hocc⟩ ⟨j, hj⟩)
  have hinj := RawConstellation.TreeComponent.vertex_injective
    (hac.treeComponent N (δ.presentation.map.vertex v₀)) δ
    D.onRaw_rayInjective (fun v => RawConstellation.mem_component_of_vertex hN δ (v₀ := v₀) rfl v)
  classical
  refine ⟨fun j => if h : (Φ j).isSome then
    (fun z => ScopedTerm.forget (θ (hv j h).choose z)) else Term.var, ?_⟩
  intro i j s s' hd
  have hi : (Φ i).isSome := by rw [s.found]; rfl
  have hj : (Φ j).isSome := by rw [s'.found]; rfl
  have hx : Φ.rayRef (δ.presentation.map.vertex (hv i hi).choose) s.index.val = some s.value := by
    rw [(hv i hi).choose_spec]; exact s.rayRef_eq
  obtain ⟨w', hw', e⟩ := PresentedDiagram.step_of_link hone δ hθ hsat hx s'.rayRef_eq hd
  have : w' = (hv j hj).choose := hinj (hw'.trans (hv j hj).choose_spec.symm)
  subst this
  simp only [hi, hj, ↓reduceDIte]
  exact e

/-- Reachability along included links. -/
theorem reach_mono {Ψ : RawConstellation σ} (h : ∀ i j, Φ.Linked B i j → Ψ.Linked B i j)
    {o j : Nat} (hr : Φ.LinkReach B o j) : Ψ.LinkReach B o j := by
  induction hr with
  | refl => exact .refl
  | tail _ hl ih => exact ih.tail (h _ _ hl)

end Extraction


/-! ## C. A link of an acyclic constellation is a bridge -/

section CutEdge

variable {σ : Signature} {Ψ Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- Non-backtracking walks whose traversals all have `P`. -/
inductive AWalk (P : DependencyDart Ψ B → Prop) : DependencyDart Ψ B → DependencyDart Ψ B → Prop
  | single {t : DependencyDart Ψ B} : P t → AWalk P t t
  | cons {t u l : DependencyDart Ψ B} : P t → u.tail = t.head → ¬ t.Reverses u → AWalk P u l →
      AWalk P t l

variable {P : DependencyDart Ψ B → Prop}

theorem AWalk.walk {t l : DependencyDart Ψ B} (w : AWalk P t l) : DependencyWalk t l := by
  induction w with
  | single => exact .single _
  | cons _ c f _ ih => exact .cons c f ih

theorem AWalk.last {t l : DependencyDart Ψ B} (w : AWalk P t l) : P l := by
  induction w with
  | single h => exact h
  | cons _ _ _ _ ih => exact ih

theorem AWalk.snoc {t l k : DependencyDart Ψ B} (w : AWalk P t l) (hk : P k)
    (chain : k.tail = l.head) (forward : ¬ l.Reverses k) : AWalk P t k := by
  induction w with
  | single h => exact .cons h chain forward (.single hk)
  | cons h c f _ ih => exact .cons h c f (ih chain forward)

theorem AWalk.back {t l : DependencyDart Ψ B} (w : AWalk P t l) :
    l.tail = t.tail ∨ ∃ k, AWalk P t k ∧ k.head = l.tail := by
  induction w with
  | single => exact .inl rfl
  | @cons t u l h c f rest ih =>
      rcases ih with e | ⟨k, wk, hk⟩
      · exact .inr ⟨t, .single h, by rw [e, c]⟩
      · exact .inr ⟨k, .cons h c f wk, hk⟩

/-- **A link of an acyclic constellation is a bridge.** Let the links of `Φ` be links of `Ψ` at the
same references, never the link `ea`–`eb` of `Ψ` (in either direction), with `ea`, `eb` at
different stars. Then `ea`'s star does not reach `eb`'s in `Φ`: a path avoiding the link, closed
by it, would be a cycle of `Ψ`. -/
theorem cut_edge (hacyc : DependencyAcyclic Ψ B)
    (hsub : ∀ (a b : Nat × Nat) (v w : Term σ), Φ.rayRef a.1 a.2 = some v →
      Φ.rayRef b.1 b.2 = some w → Dual B v w →
        ∃ v' w', Ψ.rayRef a.1 a.2 = some v' ∧ Ψ.rayRef b.1 b.2 = some w' ∧ Dual B v' w')
    {ea eb : Nat × Nat} {x y : Term σ} (hx : Ψ.rayRef ea.1 ea.2 = some x)
    (hy : Ψ.rayRef eb.1 eb.2 = some y) (hxy : Dual B x y) (hne : ea.1 ≠ eb.1)
    (hnot : ∀ (a b : Nat × Nat) (v w : Term σ), Φ.rayRef a.1 a.2 = some v →
      Φ.rayRef b.1 b.2 = some w → Dual B v w → ¬ (a = ea ∧ b = eb) ∧ ¬ (a = eb ∧ b = ea))
    (hr : Φ.LinkReach B ea.1 eb.1) : False := by
  let P : DependencyDart Ψ B → Prop := fun d =>
    ¬ (d.tailRef = ea ∧ d.headRef = eb) ∧ ¬ (d.tailRef = eb ∧ d.headRef = ea)
  let Q : Nat → Prop := fun c => c = ea.1 ∨ ∃ t l, AWalk P t l ∧ t.tail = ea.1 ∧ l.head = c
  have step : ∀ (a b : Nat × Nat) (v w : Term σ), Φ.rayRef a.1 a.2 = some v →
      Φ.rayRef b.1 b.2 = some w → Dual B v w → Q a.1 → Q b.1 := by
    intro a b v w ha hb hd hq
    obtain ⟨v', w', ha', hb', hd'⟩ := hsub a b v w ha hb hd
    obtain ⟨f, hf1, hf2⟩ := DependencyDart.exists_of_linked ha' hb' hd'
    have hPf : P f := by
      obtain ⟨n1, n2⟩ := hnot a b v w ha hb hd
      exact ⟨fun ⟨e1, e2⟩ => n1 ⟨hf1 ▸ e1, hf2 ▸ e2⟩, fun ⟨e1, e2⟩ => n2 ⟨hf1 ▸ e1, hf2 ▸ e2⟩⟩
    have hft : f.tail = a.1 := congrArg Prod.fst hf1
    have hfh : f.head = b.1 := congrArg Prod.fst hf2
    rcases hq with hq | ⟨t, l, w, ht, hl⟩
    · exact .inr ⟨f, f, .single hPf, hft.trans hq, hfh⟩
    · by_cases hrev : l.Reverses f
      · have hb : b.1 = l.tail := hfh.symm.trans hrev.2.2.1
        rcases w.back with e | ⟨k, wk, hk⟩
        · exact .inl (hb.trans (e.trans ht))
        · exact .inr ⟨t, k, wk, ht, hk.trans hb.symm⟩
      · exact .inr ⟨t, f, w.snoc hPf (hft.trans hl.symm) hrev, ht, hfh⟩
  have hQ : ∀ {j}, Φ.LinkReach B ea.1 j → Q j := by
    intro j h
    induction h with
    | refl => exact .inl rfl
    | tail _ hl ih =>
        obtain ⟨r, s, hd⟩ := hl
        exact step (_, r.index.val) (_, s.index.val) _ _ r.rayRef_eq s.rayRef_eq hd ih
  rcases hQ hr with h | ⟨t, l, w, ht, hl⟩
  · exact hne h.symm
  · obtain ⟨g, hg1, hg2⟩ := DependencyDart.exists_of_linked hy hx hxy.symm
    have hlP := w.last
    have fwd : ¬ l.Reverses g := fun hrev => by
      rw [DependencyDart.reverses_iff] at hrev
      exact hlP.1 ⟨hrev.2.symm.trans hg2, hrev.1.symm.trans hg1⟩
    have wg := w.walk.snoc (k := g) ((congrArg Prod.fst hg1).trans hl.symm) fwd
    exact hacyc t g wg ((congrArg Prod.fst hg2).trans ht.symm)

end CutEdge

/-! ## B. Generic sides, twins, typing, and the bridge (ii) ⇔ (iii) -/

section Bridge

variable {V W G T : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **A generic side**: a `VSide` whose payloads are variables, distinct inside each star, with a
ray at every site of `S`. It links with every opposite ray at its site, and imposes nothing. -/
structure GenSide (G : RawConstellation signature) (S : StableSite → Prop)
    (σ : StableSite → Bool) : Prop where
  vside : VSide G S σ
  var : ∀ {k p : Nat} {x : Term signature}, G.rayRef k p = some x →
    ∃ ℓ v, x = ray (σ ℓ) ℓ (.var v)
  lin : ∀ {k p p' v : Nat} {ℓ ℓ' : StableSite}, G.rayRef k p = some (ray (σ ℓ) ℓ (.var v)) →
    G.rayRef k p' = some (ray (σ ℓ') ℓ' (.var v)) → p = p'
  cover : ∀ ℓ, S ℓ → ∃ k p v, G.rayRef k p = some (ray (σ ℓ) ℓ (.var v))

/-- **`W` is a twin of `G`**: the same stars, and at each position a ray at the same site with the
same sign; only the payloads differ. -/
structure Twin (W G : RawConstellation signature) : Prop where
  occ : ∀ k, (W k).isSome ↔ (G k).isSome
  fwd : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {w : Term signature},
    W.rayRef k p = some (ray b ℓ w) → ∃ w', G.rayRef k p = some (ray b ℓ w')
  bwd : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {w : Term signature},
    G.rayRef k p = some (ray b ℓ w) → ∃ w', W.rayRef k p = some (ray b ℓ w')

theorem Twin.refl : Twin G G := ⟨fun _ => Iff.rfl, fun h => ⟨_, h⟩, fun h => ⟨_, h⟩⟩

/-- **(ii)'s typing clause**: every ray of `T` at `ℓ` unifies, on its own, with `W`'s ray at `ℓ`. -/
def Typed (W T : RawConstellation signature) (σ : StableSite → Bool) : Prop :=
  ∀ {ℓ : StableSite} {k p k' p' : Nat} {w t : Term signature},
    W.rayRef k p = some (ray (σ ℓ) ℓ w) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) → Unif w t

/-- **(ii), the constraint**: one substitution per star (`κ (2k)` for `W`'s star `k`,
`κ (2k'+1)` for `T`'s star `k'`) making every pair of opposite rays at one site equal. Variables
shared inside a star, on either side, get one value. -/
def Cons (W T : RawConstellation signature) (σ : StableSite → Bool) : Prop :=
  ∃ κ : Nat → Nat → Term signature, ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
    W.rayRef k p = some (ray (σ ℓ) ℓ w) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) →
      Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t

theorem GenSide.typed (hG : GenSide G S σ) : Typed G T σ := fun h _ => by
  obtain ⟨ℓ', v, e⟩ := hG.var h
  obtain ⟨-, -, rfl⟩ := ray_inj e
  exact unif_var v _

/-- **A generic side imposes nothing**: `G ⊎ T` is solved, for every test side `T`. -/
theorem gen_cons (hG : GenSide G S σ) (hT : PreTest T S σ) : Cons G T σ := by
  classical
  let part : StableSite → Term signature := fun ℓ =>
    if h : ∃ k p t, T.rayRef k p = some (ray (!σ ℓ) ℓ t) then h.choose_spec.choose_spec.choose
    else X
  let κG : Nat → Nat → Term signature := fun k v =>
    if h : ∃ ℓ p, G.rayRef k p = some (ray (σ ℓ) ℓ (.var v)) then part h.choose else .var v
  refine ⟨fun n => if n % 2 = 0 then κG (n / 2) else Term.var, ?_⟩
  intro ℓ k p k' p' w t hv ht
  obtain ⟨ℓ₀, v, e⟩ := hG.var hv
  obtain ⟨-, rfl, rfl⟩ := ray_inj e
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega,
    show (2 * k' + 1) % 2 ≠ 0 by omega, ↓reduceIte, subst_var_self]
  show κG k v = t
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
  generalize h2.choose = k₀ at h3
  have e := hT.uniq h3 ht
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [ht] at h3
  exact (ray_inj (Option.some.inj h3)).2.2.symm

theorem Cons.solves {κ : Nat → Nat → Term signature}
    (h : ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      W.rayRef k p = some (ray (σ ℓ) ℓ w) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t) :
    ∀ (ℓ : StableSite) (k p k' p' : Nat) (w t : Term signature),
      W.rayRef k p = some (ray (σ ℓ) ℓ w) → T.rayRef k' p' = some (ray (!σ ℓ) ℓ t) → Unif w t →
        Term.subst (κ (2 * k)) w = Term.subst (κ (2 * k' + 1)) t :=
  fun ℓ k p k' p' w t hv ht _ => h ℓ k p k' p' w t hv ht

/-- **The structural part (i) from a generic member**: if `T` is orthogonal to a generic side,
`G ⊎ T` is a tree (acyclic) in which every star reaches every star. -/
theorem gen_tree (hG : GenSide G S σ) (hT : PreTest T S σ) (hO : OOneAt S G T) :
    DependencyAcyclic (Gl G T) selectStable ∧
      ∀ o o' : (Gl G T).Occurrence, (Gl G T).LinkReach selectStable o.val o'.val := by
  obtain ⟨κ, hκ⟩ := gen_cons hG hT
  exact ⟨gl_acyclic hG.vside hT hO.1.1.1.choose_spec hO.2 κ (Cons.solves hκ),
    gl_reach hG.vside hT hO.1.1.1.choose_spec hO.2 κ (Cons.solves hκ)⟩

theorem twin_occ (tw : Twin W G) {n : Nat} (h : ((Gl W T) n).isSome) : ((Gl G T) n).isSome := by
  rcases gl_occ h with ⟨e, h⟩ | ⟨e, h⟩
  · rw [show n = 2 * (n / 2) by omega]; exact gl_occV ((tw.occ _).mp h)
  · rw [show n = 2 * (n / 2) + 1 by omega]; exact gl_occT h

theorem twin_occ' (tw : Twin W G) {n : Nat} (h : ((Gl G T) n).isSome) : ((Gl W T) n).isSome := by
  rcases gl_occ h with ⟨e, h⟩ | ⟨e, h⟩
  · rw [show n = 2 * (n / 2) by omega]; exact gl_occV ((tw.occ _).mpr h)
  · rw [show n = 2 * (n / 2) + 1 by omega]; exact gl_occT h

/-- **The links of a twin's union are links of the generic union**, at the same references. -/
theorem twin_sameRefs (hW : VSide W S σ) (hG : GenSide G S σ) (tw : Twin W G)
    (hT : PreTest T S σ) :
    ∀ (a b : Nat × Nat) (v w : Term signature), (Gl W T).rayRef a.1 a.2 = some v →
      (Gl W T).rayRef b.1 b.2 = some w → Dual selectStable v w →
        ∃ v' w', (Gl G T).rayRef a.1 a.2 = some v' ∧ (Gl G T).rayRef b.1 b.2 = some w' ∧
          Dual selectStable v' w' := by
  intro a b v w ha hb hd
  have key : ∀ a b, VT W T σ a b → ∃ v' w', (Gl G T).rayRef a.1 a.2 = some v' ∧
      (Gl G T).rayRef b.1 b.2 = some w' ∧ Dual selectStable v' w' ∧ Dual selectStable w' v' := by
    rintro _ _ ⟨ℓ, k, p, k', p', w₁, t, h1, h2, -, rfl, rfl⟩
    obtain ⟨w', h1'⟩ := tw.fwd h1
    have hd := vt_dual hG.vside hT h1' h2 (hG.typed h1' h2)
    exact ⟨_, _, (gl_refV k p).trans h1', (gl_refT k' p').trans h2, hd, hd.symm⟩
  rcases gl_links hW hT ⟨v, w, ha, hb, hd⟩ with H | H
  · obtain ⟨v', w', h1, h2, hd', -⟩ := key a b H; exact ⟨v', w', h1, h2, hd'⟩
  · obtain ⟨v', w', h1, h2, -, hd'⟩ := key b a H; exact ⟨w', v', h2, h1, hd'⟩

/-- **Under typing, the links of the generic union are links of the twin's union.** -/
theorem twin_linked (hW : VSide W S σ) (hG : GenSide G S σ) (tw : Twin W G)
    (hT : PreTest T S σ) (hty : Typed W T σ) :
    ∀ i j, (Gl G T).Linked selectStable i j → (Gl W T).Linked selectStable i j := by
  rintro i j ⟨r, s, hd⟩
  rcases gl_links hG.vside hT (a := (i, r.index.val)) (b := (j, s.index.val))
      ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩ with H | H
  · obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, -, e1, e2⟩ := H
    obtain ⟨w', h1'⟩ := tw.bwd h1
    have := gl_link hW hT h1' h2 (hty h1' h2)
    simp only [Prod.mk.injEq] at e1 e2
    rw [e1.1, e2.1]; exact this
  · obtain ⟨ℓ, k, p, k', p', w, t, h1, h2, -, e1, e2⟩ := H
    obtain ⟨w', h1'⟩ := tw.bwd h1
    have := gl_link' hW hT h1' h2 (hty h1' h2)
    simp only [Prod.mk.injEq] at e1 e2
    rw [e1.1, e2.1]; exact this

/-- **The bridge: observation (iii) ⇔ constraint (ii), on a typed twin of a generic member.** Let
`T` be a test side orthogonal to the generic side `G`, and `W` a twin of `G` with `T` typed against
it. Then `W ⊎ T` is in `𝒰ᵒ` with exactly one class iff one substitution per star solves every pair
of opposite rays. (⇐) is `tree_singleClass` on `G`'s tree; (⇒) is `class_solution`. -/
theorem bridge (hW : VSide W S σ) (hG : GenSide G S σ) (tw : Twin W G) (hT : PreTest T S σ)
    (hGT : OOneAt S G T) (hty : Typed W T σ) : OOneAt S W T ↔ Cons W T σ := by
  obtain ⟨hacG, hreachG⟩ := gen_tree hG hT hGT
  have hac : DependencyAcyclic (Gl W T) selectStable :=
    DependencyAcyclic.of_sameRefs (twin_sameRefs hW hG tw hT) hacG
  have hreach : ∀ o o' : (Gl W T).Occurrence, (Gl W T).LinkReach selectStable o.val o'.val :=
    fun o o' => reach_mono (twin_linked hW hG tw hT hty)
      (hreachG ⟨o.val, twin_occ tw o.property⟩ ⟨o'.val, twin_occ tw o'.property⟩)
  obtain ⟨NG, hNG⟩ := hGT.1.1.1
  have hN : (Gl W T).SupportBelow NG := fun n hn => hNG n (twin_occ tw hn)
  have hone : (Gl W T).AtMostOnePartner selectStable := gl_partner hW hT
  constructor
  · intro hO
    obtain ⟨κ, hκ⟩ := class_solution hN hone hac hO.2 hreach
    refine ⟨κ, fun ℓ k p k' p' w t hv ht => ?_⟩
    have hv' := (gl_refV (T := T) k p).trans hv
    have ht' := (gl_refT (V := W) k' p').trans ht
    obtain ⟨r, hri, hrv⟩ := RawConstellation.exists_ray_of_rayRef hv'
    obtain ⟨s, hsi, hsv⟩ := RawConstellation.exists_ray_of_rayRef ht'
    have hd : Dual selectStable r.value s.value := by
      rw [hrv, hsv]; exact vt_dual hW hT hv ht (hty hv ht)
    have e := hκ r s hd
    rw [hrv, hsv] at e
    exact payload_eq (vray_plain hW hv).1 (loc_ray hT.loc ht).1 e
  · rintro ⟨κ, hκ⟩
    obtain ⟨⟨o, ho⟩⟩ := hGT.2.nonempty
    obtain ⟨hsc, hfin⟩ := tree_singleClass hN hone (gl_solved hW hT κ (Cons.solves hκ)) hac
      (twin_occ' tw ho) (fun o' => hreach ⟨o, twin_occ' tw ho⟩ o')
    exact ⟨⟨⟨⟨_, hN⟩, hone, hfin⟩, gl_loc hW hT⟩, hsc⟩

end Bridge

/-! ## D. Forcing: typing (ii) from one-off witnesses -/

section Forcing

variable {W₁ G T : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **`W₁` is `G` with one payload changed**: at `(k₀, p₀)`, the ray at `ℓ` carries `w`; every
other position is `G`'s. -/
structure OneOff (W₁ G : RawConstellation signature) (σ : StableSite → Bool) (k₀ p₀ : Nat)
    (ℓ : StableSite) (w : Term signature) : Prop where
  occ : ∀ k, (W₁ k).isSome ↔ (G k).isSome
  at₀ : W₁.rayRef k₀ p₀ = some (ray (σ ℓ) ℓ w)
  siteG : ∃ w', G.rayRef k₀ p₀ = some (ray (σ ℓ) ℓ w')
  other : ∀ k p, (k, p) ≠ (k₀, p₀) → W₁.rayRef k p = G.rayRef k p

theorem OneOff.twin {k₀ p₀ : Nat} {ℓ : StableSite} {w : Term signature}
    (h : OneOff W₁ G σ k₀ p₀ ℓ w) : Twin W₁ G := by
  refine ⟨h.occ, fun {k p b ℓ' w'} hv => ?_, fun {k p b ℓ' w'} hv => ?_⟩
  · by_cases e : (k, p) = (k₀, p₀)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h.at₀] at hv
      obtain ⟨rfl, rfl, -⟩ := ray_inj (Option.some.inj hv)
      exact h.siteG
    · exact ⟨w', (h.other k p e).symm.trans hv⟩
  · by_cases e : (k, p) = (k₀, p₀)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨w₀, h₀⟩ := h.siteG
      rw [h₀] at hv
      obtain ⟨rfl, rfl, -⟩ := ray_inj (Option.some.inj hv)
      exact ⟨w, h.at₀⟩
    · exact ⟨w', (h.other k p e).trans hv⟩

/-- **Forcing.** Let `T` be a test side orthogonal to the generic side `G` and to a one-off
witness `W₁` (`G` with the payload `w` at one ray at `ℓ`). Then `T`'s ray at `ℓ`, if there is one,
unifies with `w`. Otherwise that link is missing, `G`'s solution still solves `W₁ ⊎ T`, so its one
class makes it connected (`gl_reach`), and the missing link of the tree `G ⊎ T` would close a
cycle (`cut_edge`). -/
theorem forcing (hG : GenSide G S σ) (hT : PreTest T S σ) (hGT : OOneAt S G T)
    (hW : VSide W₁ S σ) {k₀ p₀ : Nat} {ℓ : StableSite} {w : Term signature}
    (h1 : OneOff W₁ G σ k₀ p₀ ℓ w) (hO : OOneAt S W₁ T) {k₁ p₁ : Nat} {t : Term signature}
    (ht : T.rayRef k₁ p₁ = some (ray (!σ ℓ) ℓ t)) : Unif w t := by
  refine Classical.byContradiction fun hu => ?_
  have tw := h1.twin
  obtain ⟨κ, hκ⟩ := gen_cons hG hT
  have pw := (vray_plain hW h1.at₀).1
  have pt := (loc_ray hT.loc ht).1
  have hκ' : ∀ (ℓ' : StableSite) (k p k' p' : Nat) (w' t' : Term signature),
      W₁.rayRef k p = some (ray (σ ℓ') ℓ' w') → T.rayRef k' p' = some (ray (!σ ℓ') ℓ' t') →
        Unif w' t' → Term.subst (κ (2 * k)) w' = Term.subst (κ (2 * k' + 1)) t' := by
    intro ℓ' k p k' p' w' t' hv ht' hu'
    by_cases e : (k, p) = (k₀, p₀)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h1.at₀] at hv
      obtain ⟨-, rfl, rfl⟩ := ray_inj (Option.some.inj hv)
      have e' := hT.uniq ht' ht
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      rw [ht] at ht'
      obtain ⟨-, -, rfl⟩ := ray_inj (Option.some.inj ht')
      exact absurd hu' hu
    · exact hκ ℓ' k p k' p' w' t' ((h1.other k p e).symm.trans hv) ht'
  have hreach := gl_reach hW hT hO.1.1.1.choose_spec hO.2 κ hκ'
  obtain ⟨hacG, -⟩ := gen_tree hG hT hGT
  obtain ⟨w₀, hg⟩ := h1.siteG
  have o0 : ((Gl W₁ T) (2 * k₀)).isSome := gl_occV (occ_of_rayRef h1.at₀)
  have o1 : ((Gl W₁ T) (2 * k₁ + 1)).isSome := gl_occT (occ_of_rayRef ht)
  have hdG := vt_dual hG.vside hT hg ht (hG.typed hg ht)
  refine cut_edge (Φ := Gl W₁ T) (ea := (2 * k₀, p₀)) (eb := (2 * k₁ + 1, p₁)) hacG
    (twin_sameRefs hW hG tw hT) ((gl_refV k₀ p₀).trans hg) ((gl_refT k₁ p₁).trans ht) hdG
    (by simp only; omega) ?_ (hreach ⟨_, o0⟩ ⟨_, o1⟩)
  have rv : (Gl W₁ T).rayRef (2 * k₀) p₀ = some (ray (σ ℓ) ℓ w) := (gl_refV k₀ p₀).trans h1.at₀
  have rt : (Gl W₁ T).rayRef (2 * k₁ + 1) p₁ = some (ray (!σ ℓ) ℓ t) :=
    (gl_refT k₁ p₁).trans ht
  intro a b v v' ha hb hd
  refine ⟨fun ⟨ea, eb⟩ => ?_, fun ⟨ea, eb⟩ => ?_⟩
  · subst ea eb
    rw [rv] at ha; rw [rt] at hb
    cases ha; cases hb
    exact hu ((dual_ray_iff pw pt).mp hd).2.2
  · subst ea eb
    rw [rt] at ha; rw [rv] at hb
    cases ha; cases hb
    exact hu ((dual_ray_iff pt pw).mp hd).2.2.symm

end Forcing

/-! ## E. The interaction interface, and what it gives on tests -/

section Interface

variable {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **The interaction interface of a behaviour `M` at the sites `S`**, its members carrying the
sign `σ ℓ` at `ℓ`. `Wit W G` says that `W` is a witness member and `G` its generic twin.
- (i) structural: a generic member `G` (`GenSide`: variable payloads, distinct in each star, a ray
  at every site); its star partition is free, and several generic members (several partitions)
  may serve different witnesses.
- (iii) observational: witnesses `W`, twins of a generic member (same stars and sites, any plain
  payloads), and for each ray of a witness the one-off member that carries only that payload.
- (ii) the constraint is not a field: on tests it is derived (`Iface.tests`), as the typing
  clause `Typed` (from the one-off members, `forcing`) and the joint clause `Cons` (from the
  witnesses, `bridge`). -/
structure Iface (M : PreBehaviour signature) (S : StableSite → Prop) (σ : StableSite → Bool)
    (Wit : RawConstellation signature → RawConstellation signature → Prop) : Prop where
  inU : ∀ Φ, M Φ → OU S Φ
  base : ∃ G, Wit G G
  gen : ∀ {W G}, Wit W G → M G ∧ GenSide G S σ
  mem : ∀ {W G}, Wit W G → M W ∧ VSide W S σ ∧ Twin W G
  oneoff : ∀ {W G}, Wit W G → ∀ {k p : Nat} {ℓ : StableSite} {w : Term signature},
    W.rayRef k p = some (ray (σ ℓ) ℓ w) → ∃ W₁, M W₁ ∧ VSide W₁ S σ ∧ OneOff W₁ G σ k p ℓ w

variable {M : PreBehaviour signature} {Wit : RawConstellation signature → RawConstellation signature → Prop}

/-- **What the interface gives on every test** `T` of `M` (`T ∈ M^⊥` in `𝒰ᵒ_S`):
- (i) `T` is a test side (`PreTest`), and with any generic member it is a tree in which every star
  reaches every star;
- (ii) against every witness, `T` is typed (each ray unifies on its own with the witness's ray at
  its site) and jointly solved: one substitution per star of `T` and of the witness;
- (iii) conversely, any test side that is typed and jointly solved against a witness, and
  orthogonal to its generic twin, is orthogonal to the witness (`bridge`, (⇐)). -/
theorem Iface.tests (hI : Iface M S σ Wit) {T : RawConstellation signature}
    (hT : oneg S M T) :
    PreTest T S σ ∧
      (∀ {W G}, Wit W G → DependencyAcyclic (Gl G T) selectStable ∧
        ∀ o o' : (Gl G T).Occurrence, (Gl G T).LinkReach selectStable o.val o'.val) ∧
      (∀ {W G}, Wit W G → Typed W T σ ∧ Cons W T σ) := by
  obtain ⟨G₀, hG₀⟩ := hI.base
  obtain ⟨mG₀, gG₀⟩ := hI.gen hG₀
  have hO₀ : OOneAt S G₀ T := hT.2 _ mG₀
  have hPre : PreTest T S σ := preTest_of gG₀.vside
    (fun ℓ hℓ => by
      obtain ⟨k, p, v, h⟩ := gG₀.cover ℓ hℓ
      exact ⟨k, p, _, h, unif_var v⟩)
    hT.1.2 hO₀.1.1.2.1
  refine ⟨hPre, fun {W G} hw => ?_, fun {W G} hw => ?_⟩
  · obtain ⟨mG, gG⟩ := hI.gen hw
    exact gen_tree gG hPre (hT.2 _ mG)
  · obtain ⟨mG, gG⟩ := hI.gen hw
    obtain ⟨mW, vW, tw⟩ := hI.mem hw
    have hty : Typed W T σ := fun {ℓ k p k' p' w t} hv ht => by
      obtain ⟨W₁, m₁, v₁, o₁⟩ := hI.oneoff hw hv
      exact forcing gG hPre (hT.2 _ mG) v₁ o₁ (hT.2 _ m₁) ht
    exact ⟨hty, (bridge vW gG tw hPre (hT.2 _ mG) hty).mp (hT.2 _ mW)⟩

end Interface

/-! ## F. Unions of sides on disjoint sites -/

section Union

variable {A B A' B' : RawConstellation signature} {SA SB : StableSite → Prop}
  {σ : StableSite → Bool}

theorem gl_ref_even {n p : Nat} (h : n % 2 = 0) :
    (A.disjointUnion B).rayRef n p = A.rayRef (n / 2) p := by
  rw [RawConstellation.rayRef_disjointUnion]; simp only [h, ↓reduceIte]

theorem gl_ref_odd {n p : Nat} (h : n % 2 = 1) :
    (A.disjointUnion B).rayRef n p = B.rayRef (n / 2) p := by
  rw [RawConstellation.rayRef_disjointUnion]; simp only [show n % 2 ≠ 0 by omega, ↓reduceIte]

theorem occ_even (k : Nat) : ((A.disjointUnion B) (2 * k)).isSome = (A k).isSome := by
  unfold RawConstellation.disjointUnion
  simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]

theorem occ_odd (k : Nat) : ((A.disjointUnion B) (2 * k + 1)).isSome = (B k).isSome := by
  unfold RawConstellation.disjointUnion
  simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  rfl

theorem supp_union {N N' : Nat} (hA : A.SupportBelow N) (hB : B.SupportBelow N') :
    (A.disjointUnion B).SupportBelow (2 * (N + N') + 2) := fun n hn => by
  rcases gl_occ (V := A) (T := B) hn with ⟨e, h⟩ | ⟨e, h⟩
  · have := hA _ h; omega
  · have := hB _ h; omega

theorem vside_union (hA : VSide A SA σ) (hB : VSide B SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) : VSide (A.disjointUnion B) (sitesUnion SA SB) σ := by
  refine ⟨fun {n p x} hx => ?_, fun {ℓ k p k' p' w w'} h h' => ?_⟩
  · rcases gl_ref (V := A) (T := B) hx with ⟨-, hx⟩ | ⟨-, hx⟩
    · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hA.isRay hx; exact ⟨ℓ, w, .inl hℓ, hw, rfl⟩
    · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hB.isRay hx; exact ⟨ℓ, w, .inr hℓ, hw, rfl⟩
  · rcases gl_ref (V := A) (T := B) h with ⟨hk, h⟩ | ⟨hk, h⟩ <;>
      rcases gl_ref (V := A) (T := B) h' with ⟨hk', h'⟩ | ⟨hk', h'⟩
    · have := hA.uniq h h'; simp only [Prod.mk.injEq] at this ⊢; exact ⟨by omega, this.2⟩
    · exact (hdis _ (vray_plain hA h).2.1 (vray_plain hB h').2.1).elim
    · exact (hdis _ (vray_plain hA h').2.1 (vray_plain hB h).2.1).elim
    · have := hB.uniq h h'; simp only [Prod.mk.injEq] at this ⊢; exact ⟨by omega, this.2⟩

theorem GenSide.union (hA : GenSide A SA σ) (hB : GenSide B SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) : GenSide (A.disjointUnion B) (sitesUnion SA SB) σ := by
  refine ⟨vside_union hA.vside hB.vside hdis, fun {k p x} hx => ?_, fun {k p p' v ℓ ℓ'} h h' => ?_,
    fun ℓ hℓ => ?_⟩
  · rcases gl_ref (V := A) (T := B) hx with ⟨-, hx⟩ | ⟨-, hx⟩
    · exact hA.var hx
    · exact hB.var hx
  · rcases gl_ref (V := A) (T := B) h with ⟨hk, h⟩ | ⟨hk, h⟩
    · rw [gl_ref_even (A := A) (B := B) hk] at h'; exact hA.lin h h'
    · rw [gl_ref_odd (A := A) (B := B) hk] at h'; exact hB.lin h h'
  · rcases hℓ with hℓ | hℓ
    · obtain ⟨k, p, v, h⟩ := hA.cover ℓ hℓ; exact ⟨2 * k, p, v, (gl_refV k p).trans h⟩
    · obtain ⟨k, p, v, h⟩ := hB.cover ℓ hℓ; exact ⟨2 * k + 1, p, v, (gl_refT k p).trans h⟩

theorem Twin.union (hA : Twin A A') (hB : Twin B B') :
    Twin (A.disjointUnion B) (A'.disjointUnion B') := by
  refine ⟨fun n => ?_, fun {n p b ℓ w} h => ?_, fun {n p b ℓ w} h => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [show n = 2 * (n / 2) by omega, occ_even, occ_even]; exact hA.occ _
    · rw [show n = 2 * (n / 2) + 1 by omega, occ_odd, occ_odd]; exact hB.occ _
  · rcases gl_ref (V := A) (T := B) h with ⟨hk, h⟩ | ⟨hk, h⟩
    · obtain ⟨w', h'⟩ := hA.fwd h; exact ⟨w', (gl_ref_even hk).trans h'⟩
    · obtain ⟨w', h'⟩ := hB.fwd h; exact ⟨w', (gl_ref_odd hk).trans h'⟩
  · rcases gl_ref (V := A') (T := B') h with ⟨hk, h⟩ | ⟨hk, h⟩
    · obtain ⟨w', h'⟩ := hA.bwd h; exact ⟨w', (gl_ref_even hk).trans h'⟩
    · obtain ⟨w', h'⟩ := hB.bwd h; exact ⟨w', (gl_ref_odd hk).trans h'⟩

/-- **A union of sides on disjoint sites is in `𝒰ᵒ`**: it has no link at all. -/
theorem OU_union (hA : VSide A SA σ) (hB : VSide B SB σ) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False)
    (uA : OU SA A) (uB : OU SB B) : OU (sitesUnion SA SB) (A.disjointUnion B) := by
  have hV := vside_union hA hB hdis
  obtain ⟨N, hN⟩ := uA.1.1
  obtain ⟨N', hN'⟩ := uB.1.1
  refine ⟨(noLinks_facts (supp_union hN hN') fun a b x y hx hy hd => ?_).1, fun n p x hx => ?_⟩
  · obtain ⟨ℓ, w, -, -, rfl⟩ := hV.isRay hx
    obtain ⟨ℓ', w', -, -, rfl⟩ := hV.isRay hy
    have hpw := (vray_plain hV hx).1
    have hpw' := (vray_plain hV hy).1
    obtain ⟨hb, rfl, -⟩ := (dual_ray_iff hpw hpw').mp hd
    exact bool_ne_not _ hb
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hV.isRay hx
    exact .inl ⟨_, _, _, hℓ, hw, rfl⟩

end Union

/-! ## G. The `⊗` step -/

section TensorStep

variable {MA MB : PreBehaviour signature} {SA SB : StableSite → Prop} {σ : StableSite → Bool}
  {WA WB : RawConstellation signature → RawConstellation signature → Prop}

/-- Witnesses of `A ⊗ B`: unions of witnesses of `A` and of `B`, with the union of their twins. -/
def WitT (WA WB : RawConstellation signature → RawConstellation signature → Prop)
    (W G : RawConstellation signature) : Prop :=
  ∃ W₁ G₁ W₂ G₂, WA W₁ G₁ ∧ WB W₂ G₂ ∧ W = W₁.disjointUnion W₂ ∧ G = G₁.disjointUnion G₂

theorem OneOff.unionL {W₁ G₁ G₂ : RawConstellation signature} {k p : Nat} {ℓ : StableSite}
    {w : Term signature} (h : OneOff W₁ G₁ σ k p ℓ w) :
    OneOff (W₁.disjointUnion G₂) (G₁.disjointUnion G₂) σ (2 * k) p ℓ w := by
  refine ⟨fun n => ?_, (gl_refV k p).trans h.at₀, ?_, fun n q hne => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [show n = 2 * (n / 2) by omega, occ_even, occ_even]; exact h.occ _
    · rw [show n = 2 * (n / 2) + 1 by omega, occ_odd, occ_odd]
  · obtain ⟨w', h'⟩ := h.siteG; exact ⟨w', (gl_refV k p).trans h'⟩
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [gl_ref_even e, gl_ref_even e]
      exact h.other _ _ fun h' => hne (by simp only [Prod.mk.injEq] at h' ⊢; omega)
    · rw [gl_ref_odd e, gl_ref_odd e]

theorem OneOff.unionR {W₂ G₁ G₂ : RawConstellation signature} {k p : Nat} {ℓ : StableSite}
    {w : Term signature} (h : OneOff W₂ G₂ σ k p ℓ w) :
    OneOff (G₁.disjointUnion W₂) (G₁.disjointUnion G₂) σ (2 * k + 1) p ℓ w := by
  refine ⟨fun n => ?_, (gl_refT k p).trans h.at₀, ?_, fun n q hne => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [show n = 2 * (n / 2) by omega, occ_even, occ_even]
    · rw [show n = 2 * (n / 2) + 1 by omega, occ_odd, occ_odd]; exact h.occ _
  · obtain ⟨w', h'⟩ := h.siteG; exact ⟨w', (gl_refT k p).trans h'⟩
  · rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [gl_ref_even e, gl_ref_even e]
    · rw [gl_ref_odd e, gl_ref_odd e]
      exact h.other _ _ fun h' => hne (by simp only [Prod.mk.injEq] at h' ⊢; omega)

/-- **The `⊗` step.** Interfaces of `A` at `SA` and of `B` at `SB`, on disjoint sites, give one of
`A ⊗ B = (A ⊙ B)^⊥⊥` at `SA ∪ SB` (in `𝒰ᵒ`), whose witnesses are the unions of witnesses. Generic
in `A` and `B`: nothing is assumed of their tests. With `Iface.tests`, every test of `A ⊗ B` is a
test side, a tree with each generic union, typed and jointly solved against each union of
witnesses. -/
theorem Iface.tensor (hA : Iface MA SA σ WA) (hB : Iface MB SB σ WB)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) :
    Iface (oitensor SA SB MA MB) (sitesUnion SA SB) σ (WitT WA WB) := by
  have memU : ∀ {X₁ X₂}, MA X₁ → MB X₂ → VSide X₁ SA σ → VSide X₂ SB σ →
      oitensor SA SB MA MB (X₁.disjointUnion X₂) := fun m₁ m₂ v₁ v₂ =>
    mem_biorthO (OU_union v₁ v₂ hdis (hA.inU _ m₁) (hB.inU _ m₂)) ⟨_, _, m₁, m₂, rfl⟩
  refine ⟨fun Φ h => h.1, ?_, fun {W G} hw => ?_, fun {W G} hw => ?_, fun {W G} hw => ?_⟩
  · obtain ⟨G₁, h₁⟩ := hA.base
    obtain ⟨G₂, h₂⟩ := hB.base
    exact ⟨_, _, _, _, _, h₁, h₂, rfl, rfl⟩
  · obtain ⟨W₁, G₁, W₂, G₂, h₁, h₂, rfl, rfl⟩ := hw
    obtain ⟨m₁, g₁⟩ := hA.gen h₁
    obtain ⟨m₂, g₂⟩ := hB.gen h₂
    exact ⟨memU m₁ m₂ g₁.vside g₂.vside, g₁.union g₂ hdis⟩
  · obtain ⟨W₁, G₁, W₂, G₂, h₁, h₂, rfl, rfl⟩ := hw
    obtain ⟨m₁, v₁, t₁⟩ := hA.mem h₁
    obtain ⟨m₂, v₂, t₂⟩ := hB.mem h₂
    exact ⟨memU m₁ m₂ v₁ v₂, vside_union v₁ v₂ hdis, t₁.union t₂⟩
  · obtain ⟨W₁, G₁, W₂, G₂, h₁, h₂, rfl, rfl⟩ := hw
    intro n p ℓ w hv
    obtain ⟨mG₁, gG₁⟩ := hA.gen h₁
    obtain ⟨mG₂, gG₂⟩ := hB.gen h₂
    rcases gl_ref (V := W₁) (T := W₂) hv with ⟨e, hv⟩ | ⟨e, hv⟩
    · obtain ⟨X, mX, vX, oX⟩ := hA.oneoff h₁ hv
      refine ⟨X.disjointUnion G₂, memU mX mG₂ vX gG₂.vside, vside_union vX gG₂.vside hdis, ?_⟩
      rw [show n = 2 * (n / 2) by omega]; exact oX.unionL
    · obtain ⟨X, mX, vX, oX⟩ := hB.oneoff h₂ hv
      refine ⟨G₁.disjointUnion X, memU mG₁ mX gG₁.vside vX, vside_union gG₁.vside vX hdis, ?_⟩
      rw [show n = 2 * (n / 2) + 1 by omega]; exact oX.unionR

end TensorStep

/-! ## H. Fusing a star of one side with a star of the other -/

section Fusion

/-- Renaming variables. -/
def ren (f : Nat → Nat) (t : Term signature) : Term signature := Term.subst (fun x => .var (f x)) t

theorem subst_comp (θ μ : Nat → Term signature) (t : Term signature) :
    Term.subst θ (Term.subst μ t) = Term.subst (fun x => Term.subst θ (μ x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst θ (Term.subst μ (args i))) =
        Term.app head (fun i => Term.subst (fun x => Term.subst θ (μ x)) (args i))
      exact congrArg (Term.app head) (funext ih)

theorem subst_ren (θ : Nat → Term signature) (f : Nat → Nat) (t : Term signature) :
    Term.subst θ (ren f t) = Term.subst (fun x => θ (f x)) t := subst_comp _ _ t

theorem ren_ray (f : Nat → Nat) (b : Bool) (ℓ : StableSite) (t : Term signature) :
    ren f (ray b ℓ t) = ray b ℓ (ren f t) := rfl

theorem ren_plain (f : Nat → Nat) {t : Term signature} (h : PlainTerm t) : PlainTerm (ren f t) := by
  induction h with
  | var x => exact .var _
  | app g args _ ih => exact .app g _ ih

theorem ren_not_plain_ray {f : Nat → Nat} {x : Term signature} (h : PlainTerm (ren f x)) :
    PlainTerm x := by
  induction x with
  | var y => exact .var y
  | app head args ih =>
      cases head with
      | plain g => cases h with | app _ _ h' => exact .app g args fun i => ih i (h' i)
      | colour _ _ _ => cases h

abbrev evn : Nat → Nat := fun x => 2 * x
abbrev odd : Nat → Nat := fun x => 2 * x + 1

/-- The fused star: `s₁`'s rays (variables renamed `x ↦ 2x`), then `s₂`'s (`x ↦ 2x+1`). -/
def fuseStar (s₁ s₂ : RawStar signature) : RawStar signature :=
  ⟨s₁.1 + s₂.1, fun i => if h : i.val < s₁.1 then ren evn (s₁.2 ⟨i.val, h⟩)
    else ren odd (s₂.2 ⟨i.val - s₁.1, by omega⟩)⟩

def fuseOpt : Option (RawStar signature) → Option (RawStar signature) → Option (RawStar signature)
  | some s₁, some s₂ => some (fuseStar s₁ s₂)
  | _, _ => none

/-- **`X ⊎ Y` with `X`'s star `a` and `Y`'s star `b` fused** (at `2a`; `2b+1` is left empty). -/
def fuse (X : RawConstellation signature) (a : Nat) (Y : RawConstellation signature) (b : Nat) :
    RawConstellation signature := fun n =>
  if n = 2 * a then fuseOpt (X a) (Y b) else if n = 2 * b + 1 then none else (X.disjointUnion Y) n

/-- The number of rays of `X`'s star `a`. -/
def sz (X : RawConstellation signature) (a : Nat) : Nat :=
  match X a with
  | some s => s.1
  | none => 0

variable {X Y : RawConstellation signature} {a b : Nat}

theorem fuse_refX {k p : Nat} (hk : k ≠ a) : (fuse X a Y b).rayRef (2 * k) p = X.rayRef k p := by
  have e : fuse X a Y b (2 * k) = X k := by
    unfold fuse
    simp only [show 2 * k ≠ 2 * a by omega, show 2 * k ≠ 2 * b + 1 by omega, ↓reduceIte]
    unfold RawConstellation.disjointUnion
    simp only [show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]
  unfold RawConstellation.rayRef; rw [e]

theorem fuse_refY {k p : Nat} (hk : k ≠ b) :
    (fuse X a Y b).rayRef (2 * k + 1) p = Y.rayRef k p := by
  have e : fuse X a Y b (2 * k + 1) = Y k := by
    unfold fuse
    simp only [show 2 * k + 1 ≠ 2 * a by omega, show 2 * k + 1 ≠ 2 * b + 1 by omega, ↓reduceIte]
    unfold RawConstellation.disjointUnion
    simp only [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
    rfl
  unfold RawConstellation.rayRef; rw [e]

theorem fuse_occ_b : ¬ (fuse X a Y b (2 * b + 1)).isSome := by
  unfold fuse; simp [show 2 * b + 1 ≠ 2 * a by omega]

theorem fuse_refXa {p : Nat} {x : Term signature} (hY : (Y b).isSome)
    (h : X.rayRef a p = some x) : (fuse X a Y b).rayRef (2 * a) p = some (ren evn x) := by
  obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp hY
  unfold RawConstellation.rayRef at h ⊢
  unfold fuse
  simp only [↓reduceIte]
  split at h
  · rename_i s₁ hs₁
    rw [hs₁, hs₂]
    simp only [fuseOpt, fuseStar]
    split at h
    · rename_i hp
      simp only [show p < s₁.1 + s₂.1 by omega, hp, ↓reduceDIte]
      cases h; rfl
    · cases h
  · cases h

theorem fuse_refYb {q : Nat} {y : Term signature} (hX : (X a).isSome)
    (h : Y.rayRef b q = some y) : (fuse X a Y b).rayRef (2 * a) (sz X a + q) = some (ren odd y) := by
  obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp hX
  unfold RawConstellation.rayRef at h ⊢
  unfold fuse sz
  simp only [↓reduceIte]
  rw [hs₁]
  split at h
  · rename_i s₂ hs₂
    rw [hs₂]
    simp only [fuseOpt, fuseStar]
    split at h
    · rename_i hq
      simp only [show s₁.1 + q < s₁.1 + s₂.1 by omega, show ¬ (s₁.1 + q < s₁.1) by omega,
        ↓reduceDIte]
      cases h
      simp only [Nat.add_sub_cancel_left]
    · cases h
  · cases h

/-- **Every ray of the fusion comes from `X` or from `Y`.** -/
theorem fuse_ref_cases {n p : Nat} {x : Term signature} (h : (fuse X a Y b).rayRef n p = some x) :
    (∃ k x₀, X.rayRef k p = some x₀ ∧ n = 2 * k ∧ x = (if k = a then ren evn x₀ else x₀)) ∨
    (∃ k q y₀, Y.rayRef k q = some y₀ ∧
      ((k = b ∧ n = 2 * a ∧ p = sz X a + q ∧ x = ren odd y₀) ∨
        (k ≠ b ∧ n = 2 * k + 1 ∧ p = q ∧ x = y₀))) := by
  by_cases hn : n = 2 * a
  · subst hn
    unfold RawConstellation.rayRef at h
    unfold fuse at h
    simp only [↓reduceIte] at h
    cases hX : X a with
    | none => rw [hX] at h; simp [fuseOpt] at h
    | some s₁ =>
      cases hY : Y b with
      | none => rw [hX, hY] at h; simp [fuseOpt] at h
      | some s₂ =>
        rw [hX, hY] at h
        simp only [fuseOpt, fuseStar] at h
        split at h
        · rename_i hp
          cases h
          by_cases hp1 : p < s₁.1
          · refine .inl ⟨a, s₁.2 ⟨p, hp1⟩, ?_, rfl, ?_⟩
            · unfold RawConstellation.rayRef; rw [hX]; simp [hp1]
            · simp [hp1]
          · refine .inr ⟨b, p - s₁.1, s₂.2 ⟨p - s₁.1, by omega⟩, ?_, .inl ⟨rfl, rfl, ?_, ?_⟩⟩
            · unfold RawConstellation.rayRef; rw [hY]; simp; omega
            · simp only [sz, hX]; omega
            · simp [hp1]
        · cases h
  · by_cases hb : n = 2 * b + 1
    · subst hb
      unfold RawConstellation.rayRef at h
      unfold fuse at h
      simp [show 2 * b + 1 ≠ 2 * a by omega] at h
    · rcases Nat.mod_two_eq_zero_or_one n with e | e
      · have hk : n / 2 ≠ a := by omega
        rw [show n = 2 * (n / 2) by omega, fuse_refX hk] at h
        exact .inl ⟨n / 2, x, h, by omega, by simp [hk]⟩
      · have hk : n / 2 ≠ b := by omega
        rw [show n = 2 * (n / 2) + 1 by omega, fuse_refY hk] at h
        exact .inr ⟨n / 2, p, x, h, .inr ⟨hk, by omega, rfl, rfl⟩⟩

theorem sz_gt {p : Nat} {x : Term signature} (h : X.rayRef a p = some x) : p < sz X a := by
  unfold RawConstellation.rayRef at h
  unfold sz
  split at h
  · rename_i s hs; rw [hs]; split at h
    · assumption
    · cases h
  · cases h

theorem fuse_occ {n : Nat} (h : (fuse X a Y b n).isSome) :
    (n = 2 * a ∧ (X a).isSome ∧ (Y b).isSome) ∨ (n % 2 = 0 ∧ n ≠ 2 * a ∧ (X (n / 2)).isSome) ∨
      (n % 2 = 1 ∧ n ≠ 2 * b + 1 ∧ (Y (n / 2)).isSome) := by
  unfold fuse at h
  by_cases hn : n = 2 * a
  · subst hn
    simp only [↓reduceIte] at h
    refine .inl ⟨rfl, ?_, ?_⟩ <;> cases hX : X a <;> cases hY : Y b <;>
      simp_all [fuseOpt]
  · by_cases hb : n = 2 * b + 1
    · subst hb; simp [show 2 * b + 1 ≠ 2 * a by omega] at h
    · simp only [hn, hb, ↓reduceIte] at h
      unfold RawConstellation.disjointUnion at h
      by_cases e : n % 2 = 0
      · simp only [e, ↓reduceIte] at h; exact .inr (.inl ⟨e, hn, h⟩)
      · simp only [e, ↓reduceIte] at h; exact .inr (.inr ⟨by omega, hb, h⟩)

end Fusion

/-! ## I. Sides under fusion -/

section FusionSides

variable {X Y X' Y' : RawConstellation signature} {a b : Nat} {SA SB : StableSite → Prop}
  {σ : StableSite → Bool}

/-- The payload map of an `X`-ray of the fusion. -/
def rA (a k : Nat) (t : Term signature) : Term signature := if k = a then ren evn t else t

theorem rA_ray (a k : Nat) (c : Bool) (ℓ : StableSite) (w : Term signature) :
    rA a k (ray c ℓ w) = ray c ℓ (rA a k w) := by unfold rA; split <;> rfl

theorem rA_var (a k v : Nat) :
    rA a k (.var v) = (.var (if k = a then 2 * v else v) : Term signature) := by
  unfold rA; split <;> rfl

theorem ren_odd_var (v : Nat) : ren odd (.var v) = (.var (2 * v + 1) : Term signature) := rfl

theorem rA_plain (a k : Nat) {w : Term signature} (h : PlainTerm w) : PlainTerm (rA a k w) := by
  unfold rA; split
  · exact ren_plain _ h
  · exact h

/-- **The rays of a fusion of two sides**, by origin, as rays. -/
theorem fuse_ray_cases (hX : VSide X SA σ) (hY : VSide Y SB σ) {n p : Nat} {x : Term signature}
    (h : (fuse X a Y b).rayRef n p = some x) :
    (∃ k ℓ w, X.rayRef k p = some (ray (σ ℓ) ℓ w) ∧ n = 2 * k ∧
      x = ray (σ ℓ) ℓ (rA a k w)) ∨
    (∃ k q ℓ w, Y.rayRef k q = some (ray (σ ℓ) ℓ w) ∧
      ((k = b ∧ n = 2 * a ∧ p = sz X a + q ∧ x = ray (σ ℓ) ℓ (ren odd w)) ∨
        (k ≠ b ∧ n = 2 * k + 1 ∧ p = q ∧ x = ray (σ ℓ) ℓ w))) := by
  rcases fuse_ref_cases h with ⟨k, x₀, h₀, hn, rfl⟩ | ⟨k, q, y₀, h₀, H⟩
  · obtain ⟨ℓ, w, -, -, rfl⟩ := hX.isRay h₀
    exact .inl ⟨k, ℓ, w, h₀, hn, by rw [← rA_ray]; rfl⟩
  · obtain ⟨ℓ, w, -, -, rfl⟩ := hY.isRay h₀
    rcases H with ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, h3, rfl⟩
    · exact .inr ⟨k, q, ℓ, w, h₀, .inl ⟨h1, h2, h3, rfl⟩⟩
    · exact .inr ⟨k, q, ℓ, w, h₀, .inr ⟨h1, h2, h3, rfl⟩⟩

theorem fuse_refX' {k p : Nat} {x : Term signature} (hY : (Y b).isSome) (h : X.rayRef k p = some x) :
    (fuse X a Y b).rayRef (2 * k) p = some (rA a k x) := by
  by_cases hk : k = a
  · subst hk; rw [fuse_refXa hY h]; simp [rA]
  · rw [fuse_refX hk, h]; simp [rA, hk]

theorem vside_fuse (hX : VSide X SA σ) (hY : VSide Y SB σ) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) :
    VSide (fuse X a Y b) (sitesUnion SA SB) σ := by
  refine ⟨fun {n p x} h => ?_, fun {ℓ n p n' p' w w'} h h' => ?_⟩
  · rcases fuse_ray_cases hX hY h with ⟨k, ℓ, w, h₀, -, rfl⟩ | ⟨k, q, ℓ, w, h₀, H⟩
    · obtain ⟨hw, hℓ, -⟩ := vray_plain hX h₀
      exact ⟨ℓ, _, .inl hℓ, rA_plain a k hw, rfl⟩
    · obtain ⟨hw, hℓ, -⟩ := vray_plain hY h₀
      rcases H with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
      · exact ⟨ℓ, _, .inr hℓ, ren_plain _ hw, rfl⟩
      · exact ⟨ℓ, _, .inr hℓ, hw, rfl⟩
  · rcases fuse_ray_cases hX hY h with ⟨k, ℓ₁, w₁, h₁, hn, e⟩ | ⟨k, q, ℓ₁, w₁, h₁, H⟩ <;>
      rcases fuse_ray_cases hX hY h' with ⟨k', ℓ₂, w₂, h₂, hn', e'⟩ | ⟨k', q', ℓ₂, w₂, h₂, H'⟩
    · obtain ⟨-, rfl, -⟩ := ray_inj e
      obtain ⟨-, rfl, -⟩ := ray_inj e'
      have := hX.uniq h₁ h₂
      simp only [Prod.mk.injEq] at this ⊢
      omega
    · obtain ⟨-, rfl, -⟩ := ray_inj e
      have hℓ₂ : ℓ₂ = ℓ := by
        rcases H' with ⟨-, -, -, e'⟩ | ⟨-, -, -, e'⟩ <;> exact (ray_inj e').2.1.symm
      subst hℓ₂
      exact (hdis _ (vray_plain hX h₁).2.1 (vray_plain hY h₂).2.1).elim
    · obtain ⟨-, rfl, -⟩ := ray_inj e'
      have hℓ₁ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (ray_inj e).2.1.symm
      subst hℓ₁
      exact (hdis _ (vray_plain hX h₂).2.1 (vray_plain hY h₁).2.1).elim
    · have hℓ₁ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (ray_inj e).2.1.symm
      have hℓ₂ : ℓ₂ = ℓ := by
        rcases H' with ⟨-, -, -, e'⟩ | ⟨-, -, -, e'⟩ <;> exact (ray_inj e').2.1.symm
      subst hℓ₁ hℓ₂
      have := hY.uniq h₁ h₂
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rcases H with ⟨hk, hn, hp, -⟩ | ⟨hk, hn, hp, -⟩ <;>
        rcases H' with ⟨hk', hn', hp', -⟩ | ⟨hk', hn', hp', -⟩
      · simp only [Prod.mk.injEq]; omega
      · exact (hk' hk).elim
      · exact (hk hk').elim
      · simp only [Prod.mk.injEq]; omega

theorem ref_of_lt {p : Nat} (h : p < sz X a) : ∃ x, X.rayRef a p = some x := by
  unfold sz at h
  unfold RawConstellation.rayRef
  split
  · rename_i s hs; rw [hs] at h; simp [h]
  · rename_i hs; rw [hs] at h; simp at h

/-- **The fused star's rays, computed.** -/
theorem fuse_ref_fused (hXa : (X a).isSome) (hYb : (Y b).isSome) (p : Nat) :
    (fuse X a Y b).rayRef (2 * a) p = if p < sz X a then (X.rayRef a p).map (ren evn)
      else (Y.rayRef b (p - sz X a)).map (ren odd) := by
  split
  · rename_i hp
    obtain ⟨x, hx⟩ := ref_of_lt hp
    rw [hx, fuse_refXa hYb hx]; rfl
  · rename_i hp
    cases hy : Y.rayRef b (p - sz X a) with
    | some y =>
      have := fuse_refYb (a := a) hXa hy
      rw [show sz X a + (p - sz X a) = p by omega] at this
      rw [this]; rfl
    | none =>
      cases hf : (fuse X a Y b).rayRef (2 * a) p with
      | none => rfl
      | some x =>
        rcases fuse_ref_cases hf with ⟨k, x₀, h₀, hn, -⟩ | ⟨k, q, y₀, h₀, H⟩
        · obtain rfl : k = a := by omega
          exact absurd (sz_gt h₀) hp
        · rcases H with ⟨rfl, -, hq, -⟩ | ⟨-, hn, -, -⟩
          · rw [show p - sz X a = q by omega, h₀] at hy; cases hy
          · omega

theorem twin_sz (tw : Twin X X') (hX : VSide X SA σ) (hX' : VSide X' SA σ) : sz X a = sz X' a := by
  have h1 : ∀ p, p < sz X a → p < sz X' a := fun p hp => by
    obtain ⟨x, hx⟩ := ref_of_lt hp
    obtain ⟨ℓ, w, -, -, rfl⟩ := hX.isRay hx
    obtain ⟨w', hx'⟩ := tw.fwd hx
    exact sz_gt hx'
  have h2 : ∀ p, p < sz X' a → p < sz X a := fun p hp => by
    obtain ⟨x, hx⟩ := ref_of_lt hp
    obtain ⟨ℓ, w, -, -, rfl⟩ := hX'.isRay hx
    obtain ⟨w', hx'⟩ := tw.bwd hx
    exact sz_gt hx'
  have := h1 (sz X' a); have := h2 (sz X a); omega

theorem genSide_fuse (hX : GenSide X SA σ) (hY : GenSide Y SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (hXa : (X a).isSome) (hYb : (Y b).isSome) :
    GenSide (fuse X a Y b) (sitesUnion SA SB) σ := by
  have vF := vside_fuse (a := a) (b := b) hX.vside hY.vside hdis
  refine ⟨vF, fun {n p x} h => ?_, fun {n p p' v ℓ ℓ'} h h' => ?_, fun ℓ hℓ => ?_⟩
  · rcases fuse_ray_cases hX.vside hY.vside h with ⟨k, ℓ, w, h₀, -, rfl⟩ | ⟨k, q, ℓ, w, h₀, H⟩
    · obtain ⟨ℓ', v, e⟩ := hX.var h₀
      obtain ⟨-, -, rfl⟩ := ray_inj e
      exact ⟨ℓ, if k = a then 2 * v else v, by unfold rA; split <;> rfl⟩
    · obtain ⟨ℓ', v, e⟩ := hY.var h₀
      obtain ⟨-, -, rfl⟩ := ray_inj e
      rcases H with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
      · exact ⟨ℓ, 2 * v + 1, rfl⟩
      · exact ⟨ℓ, v, rfl⟩
  · rcases fuse_ray_cases hX.vside hY.vside h with ⟨k, ℓ₁, w₁, h₁, hn, e⟩ | ⟨k, q, ℓ₁, w₁, h₁, H⟩ <;>
      rcases fuse_ray_cases hX.vside hY.vside h' with ⟨k', ℓ₂, w₂, h₂, hn', e'⟩ |
        ⟨k', q', ℓ₂, w₂, h₂, H'⟩
    · obtain rfl : k' = k := by omega
      obtain ⟨-, rfl, ep⟩ := ray_inj e
      obtain ⟨-, rfl, ep'⟩ := ray_inj e'
      obtain ⟨ℓa, v₁, e₁⟩ := hX.var h₁
      obtain ⟨ℓb, v₂, e₂⟩ := hX.var h₂
      obtain ⟨-, rfl, rfl⟩ := ray_inj e₁
      obtain ⟨-, rfl, rfl⟩ := ray_inj e₂
      rw [rA_var] at ep ep'
      injection ep with ep; injection ep' with ep'
      have hv : v₁ = v₂ := by
        by_cases hk : k' = a <;> simp only [hk, ↓reduceIte] at ep ep' <;> omega
      subst hv
      exact hX.lin h₁ h₂
    · obtain ⟨-, -, e⟩ := ray_inj e
      obtain ⟨ℓa, v₁, e₁⟩ := hX.var h₁
      obtain ⟨-, -, rfl⟩ := ray_inj e₁
      rcases H' with ⟨-, hn', -, e'⟩ | ⟨-, hn', -, -⟩
      · obtain ⟨-, -, e'⟩ := ray_inj e'
        obtain ⟨ℓb, v₂, e₂⟩ := hY.var h₂
        obtain ⟨-, -, rfl⟩ := ray_inj e₂
        obtain rfl : k = a := by omega
        simp only [rA_var, ↓reduceIte] at e
        rw [ren_odd_var] at e'
        injection e with e; injection e' with e'; omega
      · omega
    · obtain ⟨-, -, e'⟩ := ray_inj e'
      obtain ⟨ℓa, v₁, e₁⟩ := hX.var h₂
      obtain ⟨-, -, rfl⟩ := ray_inj e₁
      rcases H with ⟨-, hn, -, e⟩ | ⟨-, hn, -, -⟩
      · obtain ⟨-, -, e⟩ := ray_inj e
        obtain ⟨ℓb, v₂, e₂⟩ := hY.var h₁
        obtain ⟨-, -, rfl⟩ := ray_inj e₂
        obtain rfl : k' = a := by omega
        simp only [rA_var, ↓reduceIte] at e'
        rw [ren_odd_var] at e
        injection e with e; injection e' with e'; omega
      · omega
    · obtain ⟨ℓa, v₁, e₁⟩ := hY.var h₁
      obtain ⟨-, rfl, rfl⟩ := ray_inj e₁
      obtain ⟨ℓb, v₂, e₂⟩ := hY.var h₂
      obtain ⟨-, rfl, rfl⟩ := ray_inj e₂
      rcases H with ⟨hk, hn, hp, e⟩ | ⟨hk, hn, hp, e⟩ <;>
        rcases H' with ⟨hk', hn', hp', e'⟩ | ⟨hk', hn', hp', e'⟩
      · subst hk hk'
        obtain ⟨-, -, e⟩ := ray_inj e
        obtain ⟨-, -, e'⟩ := ray_inj e'
        rw [ren_odd_var] at e e'
        injection e with e; injection e' with e'
        obtain rfl : v₁ = v₂ := by omega
        have := hY.lin h₁ h₂
        omega
      · omega
      · omega
      · obtain rfl : k' = k := by omega
        obtain ⟨-, -, e⟩ := ray_inj e
        obtain ⟨-, -, e'⟩ := ray_inj e'
        injection e with e; injection e' with e'
        obtain rfl : v₁ = v₂ := by omega
        have := hY.lin h₁ h₂
        omega
  · rcases hℓ with hℓ | hℓ
    · obtain ⟨k, p, v, h⟩ := hX.cover ℓ hℓ
      have := fuse_refX' (a := a) hYb h
      rw [rA_ray] at this
      exact ⟨2 * k, p, if k = a then 2 * v else v, by rw [this]; unfold rA; split <;> rfl⟩
    · obtain ⟨k, p, v, h⟩ := hY.cover ℓ hℓ
      by_cases hk : k = b
      · subst hk
        exact ⟨2 * a, sz X a + p, 2 * v + 1, fuse_refYb hXa h⟩
      · exact ⟨2 * k + 1, p, v, (fuse_refY hk).trans h⟩

theorem fuse_ref_def (hXa : (X a).isSome) (hYb : (Y b).isSome) (n p : Nat) :
    (fuse X a Y b).rayRef n p =
      if n = 2 * a then (if p < sz X a then (X.rayRef a p).map (ren evn)
        else (Y.rayRef b (p - sz X a)).map (ren odd))
      else if n % 2 = 0 then X.rayRef (n / 2) p
      else if n = 2 * b + 1 then none else Y.rayRef (n / 2) p := by
  by_cases h1 : n = 2 * a
  · subst h1; rw [fuse_ref_fused hXa hYb]; simp
  · by_cases h2 : n % 2 = 0
    · rw [show n = 2 * (n / 2) by omega, fuse_refX (by omega)]
      simp only [show ¬ (2 * (n / 2) = 2 * a) by omega, show 2 * (n / 2) % 2 = 0 by omega,
        show 2 * (n / 2) / 2 = n / 2 by omega, ↓reduceIte]
    · by_cases h3 : n = 2 * b + 1
      · subst h3
        simp only [show ¬ (2 * b + 1 = 2 * a) by omega, show ¬ ((2 * b + 1) % 2 = 0) by omega,
          ↓reduceIte]
        unfold RawConstellation.rayRef fuse
        simp [show ¬ (2 * b + 1 = 2 * a) by omega]
      · rw [show n = 2 * (n / 2) + 1 by omega, fuse_refY (by omega)]
        simp only [show ¬ (2 * (n / 2) + 1 = 2 * a) by omega,
          show ¬ ((2 * (n / 2) + 1) % 2 = 0) by omega, show ¬ (2 * (n / 2) + 1 = 2 * b + 1) by omega,
          show (2 * (n / 2) + 1) / 2 = n / 2 by omega, ↓reduceIte]

theorem fuse_occ_iff (n : Nat) : ((fuse X a Y b) n).isSome ↔
    (n = 2 * a ∧ (X a).isSome ∧ (Y b).isSome) ∨ (n % 2 = 0 ∧ n ≠ 2 * a ∧ (X (n / 2)).isSome) ∨
      (n % 2 = 1 ∧ n ≠ 2 * b + 1 ∧ (Y (n / 2)).isSome) := by
  refine ⟨fuse_occ, fun h => ?_⟩
  unfold fuse
  rcases h with ⟨rfl, hX, hY⟩ | ⟨e, hn, h⟩ | ⟨e, hn, h⟩
  · simp only [↓reduceIte]
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp hX
    obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp hY
    rw [hs₁, hs₂]; rfl
  · simp only [hn, show n ≠ 2 * b + 1 by omega, ↓reduceIte]
    unfold RawConstellation.disjointUnion; simp only [e, ↓reduceIte]; exact h
  · simp only [hn, show n ≠ 2 * a by omega, ↓reduceIte]
    unfold RawConstellation.disjointUnion; simp only [show n % 2 ≠ 0 by omega, ↓reduceIte]; exact h

theorem Twin.symm (h : Twin X X') : Twin X' X :=
  ⟨fun k => (h.occ k).symm, h.bwd, h.fwd⟩

theorem fuse_fwd (tX : Twin X X') (tY : Twin Y Y') (vX : VSide X SA σ) (vY : VSide Y SB σ)
    (vX' : VSide X' SA σ) (hX'a : (X' a).isSome) (hY'b : (Y' b).isSome) {n p : Nat} {c : Bool}
    {ℓ : StableSite} {w : Term signature} (h : (fuse X a Y b).rayRef n p = some (ray c ℓ w)) :
    ∃ w', (fuse X' a Y' b).rayRef n p = some (ray c ℓ w') := by
  rcases fuse_ray_cases vX vY h with ⟨k, ℓ₁, w₁, h₁, rfl, e⟩ | ⟨k, q, ℓ₁, w₁, h₁, H⟩
  · obtain ⟨rfl, rfl, -⟩ := ray_inj e
    obtain ⟨w', h'⟩ := tX.fwd h₁
    exact ⟨_, (fuse_refX' hY'b h').trans (by rw [rA_ray])⟩
  · obtain ⟨w', h'⟩ := tY.fwd h₁
    rcases H with ⟨rfl, rfl, rfl, e⟩ | ⟨hk, rfl, rfl, e⟩
    · obtain ⟨rfl, rfl, -⟩ := ray_inj e
      rw [twin_sz tX vX vX']
      exact ⟨_, fuse_refYb hX'a h'⟩
    · obtain ⟨rfl, rfl, -⟩ := ray_inj e
      exact ⟨_, (fuse_refY hk).trans h'⟩

theorem twin_fuse (tX : Twin X X') (tY : Twin Y Y') (vX : VSide X SA σ) (vY : VSide Y SB σ)
    (vX' : VSide X' SA σ) (vY' : VSide Y' SB σ) (hXa : (X a).isSome) (hYb : (Y b).isSome) :
    Twin (fuse X a Y b) (fuse X' a Y' b) := by
  have hX'a := (tX.occ a).mp hXa
  have hY'b := (tY.occ b).mp hYb
  refine ⟨fun n => ?_, fun h => fuse_fwd tX tY vX vY vX' hX'a hY'b h,
    fun h => fuse_fwd tX.symm tY.symm vX' vY' vX hXa hYb h⟩
  rw [fuse_occ_iff, fuse_occ_iff, tX.occ, tY.occ, tX.occ, tY.occ]

theorem oneOff_fuseL {W₁ : RawConstellation signature} {k₀ p₀ : Nat} {ℓ : StableSite}
    {w : Term signature} (o : OneOff W₁ X σ k₀ p₀ ℓ w) (vW : VSide W₁ SA σ) (vX : VSide X SA σ)
    (hXa : (X a).isSome) (hYb : (Y b).isSome) :
    OneOff (fuse W₁ a Y b) (fuse X a Y b) σ (2 * k₀) p₀ ℓ (rA a k₀ w) := by
  have hWa := (o.occ a).mpr hXa
  have hsz := twin_sz (a := a) o.twin vW vX
  refine ⟨fun n => ?_, (fuse_refX' hYb o.at₀).trans (by rw [rA_ray]), ?_, fun n p hne => ?_⟩
  · rw [fuse_occ_iff, fuse_occ_iff, o.occ, o.occ]
  · obtain ⟨w', h'⟩ := o.siteG
    exact ⟨_, (fuse_refX' hYb h').trans (by rw [rA_ray])⟩
  · rw [fuse_ref_def hWa hYb, fuse_ref_def hXa hYb, hsz]
    split
    · rename_i hn
      split
      · rw [o.other a p fun e => hne (by simp only [Prod.mk.injEq] at e ⊢; omega)]
      · rfl
    · split
      · rename_i hn h2
        rw [o.other (n / 2) p fun e => hne (by simp only [Prod.mk.injEq] at e ⊢; omega)]
      · rfl

theorem oneOff_fuseR {W₂ : RawConstellation signature} {k₀ p₀ : Nat} {ℓ : StableSite}
    {w : Term signature} (o : OneOff W₂ Y σ k₀ p₀ ℓ w)
    (hXa : (X a).isSome) (hYb : (Y b).isSome) :
    OneOff (fuse X a W₂ b) (fuse X a Y b) σ (if k₀ = b then 2 * a else 2 * k₀ + 1)
      (if k₀ = b then sz X a + p₀ else p₀) ℓ (if k₀ = b then ren odd w else w) := by
  have hWb := (o.occ b).mpr hYb
  refine ⟨fun n => ?_, ?_, ?_, fun n p hne => ?_⟩
  · rw [fuse_occ_iff, fuse_occ_iff, o.occ, o.occ]
  · by_cases hk : k₀ = b
    · subst hk; simp only [↓reduceIte]; exact fuse_refYb hXa o.at₀
    · simp only [hk, ↓reduceIte]; exact (fuse_refY hk).trans o.at₀
  · obtain ⟨w', h'⟩ := o.siteG
    by_cases hk : k₀ = b
    · subst hk; simp only [↓reduceIte]; exact ⟨_, fuse_refYb hXa h'⟩
    · simp only [hk, ↓reduceIte]; exact ⟨_, (fuse_refY hk).trans h'⟩
  · rw [fuse_ref_def hXa hWb, fuse_ref_def hXa hYb]
    by_cases hn : n = 2 * a
    · by_cases hp : p < sz X a
      · simp only [hn, hp, ↓reduceIte]
      · simp only [hn, hp, ↓reduceIte]
        rw [o.other b (p - sz X a) fun e => hne (by
          simp only [Prod.mk.injEq] at e ⊢
          obtain ⟨rfl, e2⟩ := e
          simp only [↓reduceIte]; omega)]
    · by_cases h2 : n % 2 = 0
      · simp only [hn, h2, ↓reduceIte]
      · by_cases h3 : n = 2 * b + 1
        · subst h3
          simp only [show ¬ (2 * b + 1 = 2 * a) by omega, show ¬ ((2 * b + 1) % 2 = 0) by omega,
            ↓reduceIte]
        · simp only [hn, h2, h3, ↓reduceIte]
          rw [o.other (n / 2) p fun e => hne (by
            simp only [Prod.mk.injEq] at e ⊢
            obtain ⟨e1, rfl⟩ := e
            have : ¬ k₀ = b := by omega
            simp only [this, ↓reduceIte]
            exact ⟨by omega, trivial⟩)]

theorem OU_fuse (hX : VSide X SA σ) (hY : VSide Y SB σ) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False)
    (uX : OU SA X) (uY : OU SB Y) : OU (sitesUnion SA SB) (fuse X a Y b) := by
  have hV := vside_fuse (a := a) (b := b) hX hY hdis
  obtain ⟨N, hN⟩ := uX.1.1
  obtain ⟨N', hN'⟩ := uY.1.1
  have hS : (fuse X a Y b).SupportBelow (2 * (N + N') + 2) := fun n hn => by
    rcases fuse_occ hn with ⟨rfl, h, -⟩ | ⟨e, -, h⟩ | ⟨e, -, h⟩
    · have := hN _ h; omega
    · have := hN _ h; omega
    · have := hN' _ h; omega
  refine ⟨(noLinks_facts hS fun a b x y hx hy hd => ?_).1, fun n p x hx => ?_⟩
  · obtain ⟨ℓ, w, -, -, rfl⟩ := hV.isRay hx
    obtain ⟨ℓ', w', -, -, rfl⟩ := hV.isRay hy
    obtain ⟨hb, rfl, -⟩ := (dual_ray_iff (vray_plain hV hx).1 (vray_plain hV hy).1).mp hd
    exact bool_ne_not _ hb
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := hV.isRay hx
    exact .inl ⟨_, _, _, hℓ, hw, rfl⟩

end FusionSides

/-! ## J. Graph transfers -/

section Transfer

variable {σ' : Signature} {R R' : RawConstellation σ'} {B : Bool → Nat → Prop}

/-- **Acyclicity along a relabelling of references** (the library's `Contraction` with no
internal colour): linked references go to linked references, star by star, injectively on rays
with partners. -/
theorem acyclic_transfer (f : Nat × Nat → Nat × Nat)
    (hl : ∀ (a b : Nat × Nat) (v w : Term σ'), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → Dual B v w →
        ∃ v' w', R'.rayRef (f a).1 (f a).2 = some v' ∧ R'.rayRef (f b).1 (f b).2 = some w' ∧
          Dual B v' w')
    (hsame : ∀ a b : Nat × Nat, a.1 = b.1 → (f a).1 = (f b).1)
    (hinj : ∀ (a b a₀ b₀ : Nat × Nat) (v w v₀ w₀ : Term σ'), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → R.rayRef a₀.1 a₀.2 = some v₀ → R.rayRef b₀.1 b₀.2 = some w₀ →
        Dual B v v₀ → Dual B w w₀ → f a = f b → a = b)
    (hacyc : DependencyAcyclic R' B) : DependencyAcyclic R B :=
  have hI : ∀ {v : Term σ'}, ¬ HasSelectedColour (fun _ _ => False) v :=
    not_hasSelectedColour_none
  Contraction.dependencyAcyclic (I := fun _ _ => False) (f := f) (c := fun a => (f a).1)
    { closed := fun _ _ _ _ _ _ _ hv => absurd hv hI
      internal_acyclic := fun t => absurd t.link.dual.1 hI
      link := fun a b v w ha hb hd _ => hl a b v w ha hb hd
      star := fun _ _ _ _ _ => rfl
      same := fun a b _ _ _ _ _ _ h => hsame a b h
      inside := fun _ _ _ _ _ _ _ hv => absurd hv hI
      inj := fun a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' _ _ h =>
        hinj a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' h } hacyc

/-- Reachability along a map of stars that keeps links. -/
theorem reach_map (g : Nat → Nat) (h : ∀ i j, R.Linked B i j → R'.Linked B (g i) (g j))
    {o j : Nat} (hr : R.LinkReach B o j) : R'.LinkReach B (g o) (g j) := by
  induction hr with
  | refl => exact .refl
  | tail _ hl ih => exact ih.tail (h _ _ hl)

end Transfer

/-! ## K. The links of a fused union -/

section FusedLinks

variable {X Y T : RawConstellation signature} {a b : Nat} {SA SB : StableSite → Prop}
  {σ : StableSite → Bool}

/-- **A test side split by sites**: rays at `SA` sites at even stars, at `SB` sites at odd ones
(as in `tA ⊎ tB`). -/
def Split (T : RawConstellation signature) (SA SB : StableSite → Prop) : Prop :=
  ∀ {k p : Nat} {c : Bool} {ℓ : StableSite} {t : Term signature}, T.rayRef k p = some (ray c ℓ t) →
    (SA ℓ ∧ k % 2 = 0) ∨ (SB ℓ ∧ k % 2 = 1)

/-- An `A`-link of `fuse X a Y b ⊎ T`: an `X`-ray (at `4k`) with an even star of `T` (at `4j+1`). -/
def LinkA (X T : RawConstellation signature) (a : Nat) (σ : StableSite → Bool)
    (c d : Nat × Nat) : Prop :=
  ∃ k p j p' ℓ w t, X.rayRef k p = some (ray (σ ℓ) ℓ w) ∧
    T.rayRef (2 * j) p' = some (ray (!σ ℓ) ℓ t) ∧ Unif (rA a k w) t ∧ c = (4 * k, p) ∧
      d = (4 * j + 1, p')

/-- The reference of `Y`'s ray `(k, q)` in `fuse X a Y b ⊎ T`. -/
def posB (X : RawConstellation signature) (a b k q : Nat) : Nat × Nat :=
  if k = b then (4 * a, sz X a + q) else (4 * k + 2, q)

/-- A `B`-link of `fuse X a Y b ⊎ T`: a `Y`-ray with an odd star of `T` (at `4j+3`). -/
def LinkB (X Y T : RawConstellation signature) (a b : Nat) (σ : StableSite → Bool)
    (c d : Nat × Nat) : Prop :=
  ∃ k q j p' ℓ w t, Y.rayRef k q = some (ray (σ ℓ) ℓ w) ∧
    T.rayRef (2 * j + 1) p' = some (ray (!σ ℓ) ℓ t) ∧
      Unif (if k = b then ren odd w else w) t ∧ c = posB X a b k q ∧ d = (4 * j + 3, p')

theorem vt_fz (vX : VSide X SA σ) (vY : VSide Y SB σ) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False)
    (hsp : Split T SA SB) {c d : Nat × Nat} (h : VT (fuse X a Y b) T σ c d) :
    LinkA X T a σ c d ∨ LinkB X Y T a b σ c d := by
  obtain ⟨ℓ, m, p, m', p', w, t, h1, h2, hu, rfl, rfl⟩ := h
  rcases fuse_ray_cases vX vY h1 with ⟨k, ℓ₁, w₁, h₁, hmk, e⟩ | ⟨k, q, ℓ₁, w₁, h₁, H⟩
  · obtain ⟨-, e2, e3⟩ := ray_inj e
    subst e2 e3
    rcases hsp h2 with ⟨-, hm⟩ | ⟨hB, -⟩
    · refine .inl ⟨k, p, m' / 2, p', ℓ, w₁, t, h₁, ?_, hu, Prod.ext (by simp only; omega) rfl,
        Prod.ext (by simp only; omega) rfl⟩
      rw [show 2 * (m' / 2) = m' by omega]; exact h2
    · exact (hdis _ (vray_plain vX h₁).2.1 hB).elim
  · rcases hsp h2 with ⟨hA, -⟩ | ⟨-, hm⟩
    · have hℓ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (ray_inj e).2.1.symm
      subst hℓ
      exact (hdis _ hA (vray_plain vY h₁).2.1).elim
    · have h2' : T.rayRef (2 * (m' / 2) + 1) p' = some (ray (!σ ℓ) ℓ t) := by
        rw [show 2 * (m' / 2) + 1 = m' by omega]; exact h2
      rcases H with ⟨hk, hm2, hp, e⟩ | ⟨hk, hm2, hp, e⟩
      · obtain ⟨-, e2, e3⟩ := ray_inj e
        subst e2 e3 hk
        refine .inr ⟨k, q, m' / 2, p', ℓ, w₁, t, h₁, h2', by simpa using hu, ?_,
          Prod.ext (by simp only; omega) rfl⟩
        simp only [posB, ↓reduceIte]
        exact Prod.ext (by simp only; omega) hp
      · obtain ⟨-, e2, e3⟩ := ray_inj e
        subst e2 e3
        refine .inr ⟨k, q, m' / 2, p', _, _, t, h₁, h2', by simpa [hk] using hu, ?_,
          Prod.ext (by simp only; omega) rfl⟩
        simp only [posB, hk, ↓reduceIte]
        exact Prod.ext (by simp only; omega) hp

/-- **The links of `fuse X a Y b ⊎ T`**, for a split test side: `A`-links and `B`-links. -/
theorem fz_links (vX : VSide X SA σ) (vY : VSide Y SB σ) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False)
    (hT : PreTest T (sitesUnion SA SB) σ) (hsp : Split T SA SB) {c d : Nat × Nat}
    (h : (Gl (fuse X a Y b) T).LinkedRefs selectStable c d) :
    LinkA X T a σ c d ∨ LinkB X Y T a b σ c d ∨ LinkA X T a σ d c ∨ LinkB X Y T a b σ d c := by
  rcases gl_links (vside_fuse vX vY hdis) hT h with H | H
  · rcases vt_fz vX vY hdis hsp H with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases vt_fz vX vY hdis hsp H with h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

theorem LinkA.zone {c d : Nat × Nat} (h : LinkA X T a σ c d) : c.1 % 4 = 0 ∧ d.1 % 4 = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl, rfl⟩ := h; simp only; omega

theorem LinkB.zone {c d : Nat × Nat} (h : LinkB X Y T a b σ c d) :
    (c.1 % 4 = 2 ∨ c.1 = 4 * a) ∧ d.1 % 4 = 3 := by
  obtain ⟨k, q, -, -, -, -, -, -, -, -, rfl, rfl⟩ := h
  unfold posB
  split
  · exact ⟨.inr rfl, by simp only; omega⟩
  · exact ⟨.inl (by simp only; omega), by simp only; omega⟩

end FusedLinks

/-! ## L. The `⅋` gluing: a fused generic member against a union of tests -/

section ParGlue

variable {G₁ G₂ tA tB : RawConstellation signature} {a b : Nat} {SA SB : StableSite → Prop}
  {σ : StableSite → Bool}

abbrev E0 : RawConstellation signature := emptyConstellation signature

theorem empty_ref {k p : Nat} : (E0 : RawConstellation signature).rayRef k p = none := rfl

theorem preTest_empty {S : StableSite → Prop} : PreTest E0 S σ :=
  ⟨fun _ _ _ h => by simp [empty_ref] at h, fun h => by simp [empty_ref] at h,
    fun h => by simp [empty_ref] at h⟩

theorem split_of (lA : OLocated SA tA) (lB : OLocated SB tB) :
    Split (tA.disjointUnion tB) SA SB := fun {k p c ℓ t} h => by
  rcases gl_ref (V := tA) (T := tB) h with ⟨e, h⟩ | ⟨e, h⟩
  · exact .inl ⟨(loc_ray lA h).2, e⟩
  · exact .inr ⟨(loc_ray lB h).2, e⟩

theorem ref_eq₁ {F : RawConstellation signature} {n p : Nat} (h : n % 4 ≠ 3) :
    (Gl F (tA.disjointUnion tB)).rayRef n p = (Gl F (tA.disjointUnion E0)).rayRef n p := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [gl_ref_even e, gl_ref_even e]
  · rw [gl_ref_odd e, gl_ref_odd e, gl_ref_even (by omega), gl_ref_even (by omega)]

theorem ref_eq₂ {F : RawConstellation signature} {n p : Nat} (h : n % 4 ≠ 1) :
    (Gl F (tA.disjointUnion tB)).rayRef n p = (Gl F (E0.disjointUnion tB)).rayRef n p := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [gl_ref_even e, gl_ref_even e]
  · rw [gl_ref_odd e, gl_ref_odd e, gl_ref_odd (by omega), gl_ref_odd (by omega)]

/-- The `A` half of the fused union is acyclic: its links are those of `G₁ ⊎ tA`, relabelled. -/
theorem acyc₁ (gA : GenSide G₁ SA σ) (vB : VSide G₂ SB σ) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False)
    (pA : PreTest tA SA σ)
    (hac : DependencyAcyclic (Gl G₁ tA) selectStable) :
    DependencyAcyclic (Gl (fuse G₁ a G₂ b) (tA.disjointUnion E0)) selectStable := by
  have pT : PreTest (tA.disjointUnion E0) (sitesUnion SA SB) σ :=
    PreTest.union pA preTest_empty hdis fun _ h => h
  have hsp : Split (tA.disjointUnion E0) SA SB := split_of pA.loc (preTest_empty (σ := σ)).loc
  have noB : ∀ {c d}, ¬ LinkB G₁ G₂ (tA.disjointUnion E0) a b σ c d := fun h => by
    obtain ⟨k, q, j, p', ℓ, w, t, h1, h2, hrest⟩ := h
    rw [gl_ref_odd (by omega)] at h2; simp [empty_ref] at h2
  have keyA : ∀ {c d}, LinkA G₁ (tA.disjointUnion E0) a σ c d →
      ∃ v w, (Gl G₁ tA).rayRef (2 * (c.1 / 4)) c.2 = some v ∧
        (Gl G₁ tA).rayRef (2 * (d.1 / 4) + 1) d.2 = some w ∧ Dual selectStable v w := by
    rintro c d ⟨k, p, j, p', ℓ, w, t, h1, h2, -, rfl, rfl⟩
    rw [gl_ref_even (by omega)] at h2
    simp only [show 4 * k / 4 = k by omega, show (4 * j + 1) / 4 = j by omega,
      show 2 * j / 2 = j by omega] at h2 ⊢
    exact ⟨_, _, (gl_refV k p).trans h1, (gl_refT j p').trans h2,
      vt_dual gA.vside pA h1 h2 (gA.typed h1 h2)⟩
  let f : Nat × Nat → Nat × Nat := fun c =>
    (if c.1 % 2 = 1 then 2 * (c.1 / 4) + 1 else 2 * (c.1 / 4), c.2)
  have zone : ∀ (c c₀ : Nat × Nat) (v v₀ : Term signature),
      (Gl (fuse G₁ a G₂ b) (tA.disjointUnion E0)).rayRef c.1 c.2 = some v →
      (Gl (fuse G₁ a G₂ b) (tA.disjointUnion E0)).rayRef c₀.1 c₀.2 = some v₀ →
      Dual selectStable v v₀ → c.1 % 4 = 0 ∨ c.1 % 4 = 1 := by
    intro c c₀ v v₀ h h₀ hd
    rcases fz_links gA.vside vB hdis pT hsp ⟨v, v₀, h, h₀, hd⟩ with H | H | H | H
    · exact .inl H.zone.1
    · exact (noB H).elim
    · exact .inr H.zone.2
    · exact (noB H).elim
  refine acyclic_transfer f (fun c d v w hc hd hvw => ?_) (fun c d h => by simp only [f, h])
    (fun c d c₀ d₀ v w v₀ w₀ hc hd hc₀ hd₀ hv hw he => ?_) hac
  · rcases fz_links gA.vside vB hdis pT hsp ⟨v, w, hc, hd, hvw⟩ with H | H | H | H
    · have z := H.zone
      obtain ⟨v', w', h1, h2, hd'⟩ := keyA H
      refine ⟨v', w', ?_, ?_, hd'⟩
      · simp only [f, show c.1 % 2 ≠ 1 by omega, ↓reduceIte]; exact h1
      · simp only [f, show d.1 % 2 = 1 by omega, ↓reduceIte]; exact h2
    · exact (noB H).elim
    · have z := H.zone
      obtain ⟨v', w', h1, h2, hd'⟩ := keyA H
      refine ⟨w', v', ?_, ?_, hd'.symm⟩
      · simp only [f, show c.1 % 2 = 1 by omega, ↓reduceIte]; exact h2
      · simp only [f, show d.1 % 2 ≠ 1 by omega, ↓reduceIte]; exact h1
    · exact (noB H).elim
  · have z1 := zone c c₀ v v₀ hc hc₀ hv
    have z2 := zone d d₀ w w₀ hd hd₀ hw
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    refine Prod.ext ?_ e2
    split at e1 <;> split at e1 <;> omega

/-- The `B` half of the fused union is acyclic: its links are those of `G₂ ⊎ tB`, relabelled
(the fused star's `B` part shifted back by `sz G₁ a`). -/
theorem acyc₂ (vA : VSide G₁ SA σ) (gB : GenSide G₂ SB σ) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False)
    (pB : PreTest tB SB σ)
    (hac : DependencyAcyclic (Gl G₂ tB) selectStable) :
    DependencyAcyclic (Gl (fuse G₁ a G₂ b) (E0.disjointUnion tB)) selectStable := by
  have pT : PreTest (E0.disjointUnion tB) (sitesUnion SA SB) σ :=
    PreTest.union preTest_empty pB hdis fun _ h => h
  have hsp : Split (E0.disjointUnion tB) SA SB := split_of (preTest_empty (σ := σ)).loc pB.loc
  have noA : ∀ {c d}, ¬ LinkA G₁ (E0.disjointUnion tB) a σ c d := fun h => by
    obtain ⟨k, q, j, p', ℓ, w, t, h1, h2, hrest⟩ := h
    rw [gl_ref_even (by omega)] at h2; simp [empty_ref] at h2
  let f : Nat × Nat → Nat × Nat := fun c =>
    if c.1 % 2 = 1 then (2 * (c.1 / 4) + 1, c.2) else if c.1 = 4 * a then (2 * b, c.2 - sz G₁ a)
    else (2 * (c.1 / 4), c.2)
  have keyB : ∀ {c d}, LinkB G₁ G₂ (E0.disjointUnion tB) a b σ c d →
      (∃ k q, c = posB G₁ a b k q ∧ (k = b → q + sz G₁ a = c.2)) ∧ d.1 % 4 = 3 ∧
      ∃ v w, (Gl G₂ tB).rayRef (f c).1 (f c).2 = some v ∧
        (Gl G₂ tB).rayRef (f d).1 (f d).2 = some w ∧ Dual selectStable v w := by
    rintro c d ⟨k, q, j, p', ℓ, w, t, h1, h2, -, rfl, rfl⟩
    rw [gl_ref_odd (by omega)] at h2
    simp only [show (2 * j + 1) / 2 = j by omega] at h2
    refine ⟨⟨k, q, rfl, fun hk => by simp [posB, hk]; omega⟩, by simp only; omega, ?_⟩
    have e1 : f (posB G₁ a b k q) = (2 * k, q) := by
      unfold posB
      split
      · rename_i hk; subst hk
        simp only [f, show 4 * a % 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      · simp only [f, show (4 * k + 2) % 2 ≠ 1 by omega, show 4 * k + 2 ≠ 4 * a by omega,
          show (4 * k + 2) / 4 = k by omega, ↓reduceIte]
    have e2 : f (4 * j + 3, p') = (2 * j + 1, p') := by
      simp only [f, show (4 * j + 3) % 2 = 1 by omega, show (4 * j + 3) / 4 = j by omega,
        ↓reduceIte]
    rw [e1, e2]
    exact ⟨_, _, (gl_refV k q).trans h1, (gl_refT j p').trans h2,
      vt_dual gB.vside pB h1 h2 (gB.typed h1 h2)⟩
  have zone : ∀ (c c₀ : Nat × Nat) (v v₀ : Term signature),
      (Gl (fuse G₁ a G₂ b) (E0.disjointUnion tB)).rayRef c.1 c.2 = some v →
      (Gl (fuse G₁ a G₂ b) (E0.disjointUnion tB)).rayRef c₀.1 c₀.2 = some v₀ →
      Dual selectStable v v₀ → (∃ k q, c = posB G₁ a b k q ∧ (k = b → q + sz G₁ a = c.2)) ∨
        c.1 % 4 = 3 := by
    intro c c₀ v v₀ h h₀ hd
    rcases fz_links vA gB.vside hdis pT hsp ⟨v, v₀, h, h₀, hd⟩ with H | H | H | H
    · exact (noA H).elim
    · exact .inl (keyB H).1
    · exact (noA H).elim
    · exact .inr (keyB H).2.1
  refine acyclic_transfer f (fun c d v w hc hd hvw => ?_) (fun c d h => by
      obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
      simp only at h; subst h
      simp only [f]; split <;> (try split) <;> rfl)
    (fun c d c₀ d₀ v w v₀ w₀ hc hd hc₀ hd₀ hv hw he => ?_) hac
  · rcases fz_links vA gB.vside hdis pT hsp ⟨v, w, hc, hd, hvw⟩ with H | H | H | H
    · exact (noA H).elim
    · exact (keyB H).2.2
    · exact (noA H).elim
    · obtain ⟨v', w', h1, h2, hd'⟩ := (keyB H).2.2
      exact ⟨w', v', h2, h1, hd'.symm⟩
  · have fpos : ∀ k q, f (posB G₁ a b k q) = (2 * k, q) := fun k q => by
      unfold posB
      split
      · rename_i hk; subst hk
        simp only [f, show 4 * a % 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      · simp only [f, show (4 * k + 2) % 2 ≠ 1 by omega, show 4 * k + 2 ≠ 4 * a by omega,
          show (4 * k + 2) / 4 = k by omega, ↓reduceIte]
    have f3 : ∀ c : Nat × Nat, c.1 % 4 = 3 → f c = (2 * (c.1 / 4) + 1, c.2) := fun c h => by
      simp only [f, show c.1 % 2 = 1 by omega, ↓reduceIte]
    rcases zone c c₀ v v₀ hc hc₀ hv with ⟨k, q, rfl, -⟩ | z1 <;>
      rcases zone d d₀ w w₀ hd hd₀ hw with ⟨k', q', rfl, -⟩ | z2
    · rw [fpos, fpos] at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, rfl⟩ := he
      obtain rfl : k = k' := by omega
      rfl
    · rw [fpos, f3 _ z2] at he
      simp only [Prod.mk.injEq] at he; omega
    · rw [fpos, f3 _ z1] at he
      simp only [Prod.mk.injEq] at he; omega
    · rw [f3 _ z1, f3 _ z2] at he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext (by omega) he.2

/-- **The fused generic member is orthogonal to every union of tests**: `fuse G₁ a G₂ b ⊎
(tA ⊎ tB)` is in `𝒰ᵒ` with one class. The generic solution solves it (`gen_cons`); it is acyclic
by the library's two-sided lemma (`DependencyAcyclic.of_sides`), the halves meeting only at the
fused star (`acyc₁`, `acyc₂`); every star reaches the fused star through its half's tree. -/
theorem fuse_glue_gen (gA : GenSide G₁ SA σ) (gB : GenSide G₂ SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (hG₁a : (G₁ a).isSome) (hG₂b : (G₂ b).isSome)
    (uG₁ : OU SA G₁) (uG₂ : OU SB G₂) (uA : OU SA tA) (uB : OU SB tB)
    (pA : PreTest tA SA σ) (pB : PreTest tB SB σ) (oA : OOneAt SA G₁ tA) (oB : OOneAt SB G₂ tB) :
    OOneAt (sitesUnion SA SB) (fuse G₁ a G₂ b) (tA.disjointUnion tB) := by
  let F := fuse G₁ a G₂ b
  let T := tA.disjointUnion tB
  have gF : GenSide F (sitesUnion SA SB) σ := genSide_fuse gA gB hdis hG₁a hG₂b
  have pT : PreTest T (sitesUnion SA SB) σ := PreTest.union pA pB hdis fun _ h => h
  have hsp : Split T SA SB := split_of pA.loc pB.loc
  have hone : (Gl F T).AtMostOnePartner selectStable := gl_partner gF.vside pT
  obtain ⟨κ, hκ⟩ := gen_cons gF pT
  have hsol : LinksSolvedByS (Gl F T) selectStable κ := gl_solved gF.vside pT κ (Cons.solves hκ)
  obtain ⟨NF, hNF⟩ := (OU_fuse (a := a) (b := b) gA.vside gB.vside hdis uG₁ uG₂).1.1
  obtain ⟨NA, hNA⟩ := uA.1.1
  obtain ⟨NB, hNB⟩ := uB.1.1
  have hN := supp_union hNF (supp_union hNA hNB)
  obtain ⟨acA, reachA⟩ := gen_tree gA pA oA
  obtain ⟨acB, reachB⟩ := gen_tree gB pB oB
  -- acyclicity, from the two halves
  let PA : DependencyDart (Gl F T) selectStable → Prop := fun t =>
    LinkA G₁ T a σ t.tailRef t.headRef ∨ LinkA G₁ T a σ t.headRef t.tailRef
  have hlinks := fun {c d} (h : (Gl F T).LinkedRefs selectStable c d) =>
    fz_links gA.vside gB.vside hdis pT hsp h
  have zA : ∀ t, PA t → (t.tail % 4 = 0 ∨ t.tail % 4 = 1) ∧ (t.head % 4 = 0 ∨ t.head % 4 = 1) :=
    fun t h => by
      rcases h with h | h
      · have := h.zone; exact ⟨.inl this.1, .inr this.2⟩
      · have := h.zone; exact ⟨.inr this.2, .inl this.1⟩
  have zB : ∀ t, ¬ PA t → (t.tail % 4 = 2 ∨ t.tail % 4 = 3 ∨ t.tail = 4 * a) ∧
      (t.head % 4 = 2 ∨ t.head % 4 = 3 ∨ t.head = 4 * a) := fun t h => by
    obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
    rcases hlinks ⟨v, w, hv, hw, hd⟩ with H | H | H | H
    · exact (h (.inl H)).elim
    · have := H.zone
      exact ⟨this.1.elim .inl (fun e => .inr (.inr e)), .inr (.inl this.2)⟩
    · exact (h (.inr H)).elim
    · have := H.zone
      exact ⟨.inr (.inl this.2), this.1.elim .inl (fun e => .inr (.inr e))⟩
  have same : ∀ {Ψ : RawConstellation signature} (t : DependencyDart (Gl F T) selectStable),
      (∀ n p, (n = t.tail ∨ n = t.head) → (Gl F T).rayRef n p = Ψ.rayRef n p) →
      ∃ t' : DependencyDart Ψ selectStable, t.Same t' := fun {Ψ} t he => by
    obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
    have hv' := (he t.tailRef.1 t.tailRef.2 (.inl rfl)).symm.trans hv
    have hw' := (he t.headRef.1 t.headRef.2 (.inr rfl)).symm.trans hw
    obtain ⟨d, h1, h2⟩ := DependencyDart.exists_of_linked hv' hw' hd
    exact ⟨d, congrArg Prod.fst h1, congrArg Prod.fst h2, congrArg Prod.snd h1,
      congrArg Prod.snd h2⟩
  have hm₁ : ∀ t, PA t → ∃ t' : DependencyDart (Gl F (tA.disjointUnion E0)) selectStable,
      t.Same t' := fun t h => same t fun n p hn => ref_eq₁ (by
        have := zA t h; rcases hn with rfl | rfl <;> omega)
  have hm₂ : ∀ t, ¬ PA t → ∃ t' : DependencyDart (Gl F (E0.disjointUnion tB)) selectStable,
      t.Same t' := fun t h => same t fun n p hn => ref_eq₂ (by
        have := zB t h; rcases hn with rfl | rfl <;> omega)
  have h₁ := acyc₁ (a := a) (b := b) gA gB.vside hdis pA acA
  have h₂ := acyc₂ (a := a) (b := b) gA.vside gB hdis pB acB
  have hmeet : ∀ n m, (n % 4 = 0 ∨ n % 4 = 1) → (n % 4 = 2 ∨ n % 4 = 3 ∨ n = 4 * a) →
      ((Gl F T) n).isSome → (m % 4 = 0 ∨ m % 4 = 1) → (m % 4 = 2 ∨ m % 4 = 3 ∨ m = 4 * a) →
      ((Gl F T) m).isSome → n = m := fun n m h1 h2 _ h3 h4 _ => by omega
  have hac : DependencyAcyclic (Gl F T) selectStable := by
    intro t l w hcl
    by_cases ht : PA t
    · exact DependencyAcyclic.of_sides (P := PA) (P' := fun t => ¬ PA t)
        (Z := fun n => n % 4 = 0 ∨ n % 4 = 1) (Z' := fun n => n % 4 = 2 ∨ n % 4 = 3 ∨ n = 4 * a)
        (fun t => Classical.em _) zA zB hmeet hm₁ hm₂ h₁ h₂ t l w ht hcl
    · exact DependencyAcyclic.of_sides (P := fun t => ¬ PA t) (P' := PA)
        (Z := fun n => n % 4 = 2 ∨ n % 4 = 3 ∨ n = 4 * a) (Z' := fun n => n % 4 = 0 ∨ n % 4 = 1)
        (fun t => (Classical.em (PA t)).symm) zB zA
        (fun n m h1 h2 hn h3 h4 hm => hmeet n m h2 h1 hn h4 h3 hm) hm₂ hm₁ h₂ h₁ t l w ht hcl
  -- every star reaches the fused star
  let gA' : Nat → Nat := fun n => 2 * n - n % 2
  let gB' : Nat → Nat := fun n => if n % 2 = 1 then 2 * n + 1 else if n = 2 * b then 4 * a
    else 2 * n + 2
  have mapA : ∀ i j, (Gl G₁ tA).Linked selectStable i j →
      (Gl F T).Linked selectStable (gA' i) (gA' j) := by
    have key : ∀ c d, VT G₁ tA σ c d → (Gl F T).Linked selectStable (gA' c.1) (gA' d.1) := by
      rintro _ _ ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
      have r1 := fuse_refX' (a := a) hG₂b h1
      rw [rA_ray] at r1
      have r2 : T.rayRef (2 * k') p' = some (ray (!σ ℓ) ℓ t) := (gl_refV k' p').trans h2
      have := gl_link gF.vside pT r1 r2 (gF.typed r1 r2)
      simp only [gA']
      rwa [show 2 * (2 * k) - 2 * k % 2 = 2 * (2 * k) by omega,
        show 2 * (2 * k' + 1) - (2 * k' + 1) % 2 = 2 * (2 * k') + 1 by omega]
    rintro i j ⟨r, s, hd⟩
    rcases gl_links gA.vside pA (a := (i, r.index.val)) (b := (j, s.index.val))
      ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩ with H | H
    · exact key _ _ H
    · exact (key _ _ H).symm
  have mapB : ∀ i j, (Gl G₂ tB).Linked selectStable i j →
      (Gl F T).Linked selectStable (gB' i) (gB' j) := by
    have key : ∀ c d, VT G₂ tB σ c d → (Gl F T).Linked selectStable (gB' c.1) (gB' d.1) := by
      rintro _ _ ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
      have r2 : T.rayRef (2 * k' + 1) p' = some (ray (!σ ℓ) ℓ t) := (gl_refT k' p').trans h2
      have e2 : gB' (2 * k' + 1) = 2 * (2 * k' + 1) + 1 := by
        simp only [gB', show (2 * k' + 1) % 2 = 1 by omega, ↓reduceIte]
      by_cases hk : k = b
      · rw [hk] at h1
        have r1 := fuse_refYb (X := G₁) (a := a) hG₁a h1
        rw [ren_ray] at r1
        have := gl_link gF.vside pT (k := 2 * a) r1 r2 (gF.typed r1 r2)
        have e1 : gB' (2 * k) = 2 * (2 * a) := by
          rw [hk]
          simp only [gB', show 2 * b % 2 ≠ 1 by omega, ↓reduceIte]
          omega
        simp only at e1 ⊢
        rwa [e1, e2]
      · have r1 : F.rayRef (2 * k + 1) p = some (ray (σ ℓ) ℓ w) := (fuse_refY hk).trans h1
        have := gl_link gF.vside pT r1 r2 (gF.typed r1 r2)
        have e1 : gB' (2 * k) = 2 * (2 * k + 1) := by
          simp only [gB', show 2 * k % 2 ≠ 1 by omega, show 2 * k ≠ 2 * b by omega, ↓reduceIte]
          omega
        simp only at e1 ⊢
        rwa [e1, e2]
    rintro i j ⟨r, s, hd⟩
    rcases gl_links gB.vside pB (a := (i, r.index.val)) (b := (j, s.index.val))
      ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩ with H | H
    · exact key _ _ H
    · exact (key _ _ H).symm
  have oF : ((Gl F T) (2 * (2 * a))).isSome :=
    gl_occV ((fuse_occ_iff (2 * a)).mpr (.inl ⟨rfl, hG₁a, hG₂b⟩))
  have oA₀ : ((Gl G₁ tA) (2 * a)).isSome := gl_occV hG₁a
  have oB₀ : ((Gl G₂ tB) (2 * b)).isSome := gl_occV hG₂b
  have gA₀ : gA' (2 * a) = 2 * (2 * a) := by simp only [gA']; omega
  have gB₀ : gB' (2 * b) = 2 * (2 * a) := by
    simp only [gB', show 2 * b % 2 ≠ 1 by omega, ↓reduceIte]; omega
  have hreach : ∀ o' : (Gl F T).Occurrence, (Gl F T).LinkReach selectStable (2 * (2 * a)) o'.val := by
    intro ⟨o, ho⟩
    show (Gl F T).LinkReach selectStable (2 * (2 * a)) o
    rcases gl_occ ho with ⟨e, h⟩ | ⟨e, h⟩
    · rcases fuse_occ h with ⟨hm, -, -⟩ | ⟨e2, hm, h'⟩ | ⟨e2, hm, h'⟩
      · rw [show o = 2 * (2 * a) by omega]; exact .refl
      · have r := reach_map gA' mapA (reachA ⟨_, oA₀⟩ ⟨_, gl_occV (T := tA) h'⟩)
        rw [gA₀, show gA' (2 * (o / 2 / 2)) = o by simp only [gA']; omega] at r
        exact r
      · have r := reach_map gB' mapB (reachB ⟨_, oB₀⟩ ⟨_, gl_occV (T := tB) h'⟩)
        rw [gB₀, show gB' (2 * (o / 2 / 2)) = o by
          simp only [gB', show 2 * (o / 2 / 2) % 2 ≠ 1 by omega,
            show 2 * (o / 2 / 2) ≠ 2 * b by omega, ↓reduceIte]; omega] at r
        exact r
    · rcases gl_occ h with ⟨e2, h'⟩ | ⟨e2, h'⟩
      · have r := reach_map gA' mapA (reachA ⟨_, oA₀⟩ ⟨_, gl_occT (V := G₁) h'⟩)
        rw [gA₀, show gA' (2 * (o / 2 / 2) + 1) = o by simp only [gA']; omega] at r
        exact r
      · have r := reach_map gB' mapB (reachB ⟨_, oB₀⟩ ⟨_, gl_occT (V := G₂) h'⟩)
        rw [gB₀, show gB' (2 * (o / 2 / 2) + 1) = o by
          simp only [gB', show (2 * (o / 2 / 2) + 1) % 2 = 1 by omega, ↓reduceIte]; omega] at r
        exact r
  obtain ⟨hsc, hfin⟩ := tree_singleClass hN hone hsol hac oF hreach
  exact ⟨⟨⟨⟨_, hN⟩, hone, hfin⟩, gl_loc gF.vside pT⟩, hsc⟩

theorem unif_ren (f g : Nat → Nat) (hg : ∀ x, g (f x) = x) {w t : Term signature}
    (h : Unif w t) : Unif (ren f w) t := by
  obtain ⟨α, β, e⟩ := h
  refine ⟨fun y => α (g y), β, ?_⟩
  rw [subst_ren]
  simp only [hg]
  exact e

theorem unif_rA (a k : Nat) {w t : Term signature} (h : Unif w t) : Unif (rA a k w) t := by
  unfold rA; split
  · exact unif_ren evn (· / 2) (fun x => by simp only [evn]; omega) h
  · exact h

/-- **The fused witness against a union of tests**: typed and jointly solved halves give a typed,
jointly solved whole (one substitution for the fused star, from the two halves' substitutions
on the renamed variables), and `bridge` gives one class. -/
theorem fuse_glue {W₁ W₂ : RawConstellation signature} (vW₁ : VSide W₁ SA σ)
    (vW₂ : VSide W₂ SB σ) (gA : GenSide G₁ SA σ) (gB : GenSide G₂ SB σ) (t₁ : Twin W₁ G₁)
    (t₂ : Twin W₂ G₂) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (hG₁a : (G₁ a).isSome)
    (hG₂b : (G₂ b).isSome) (uG₁ : OU SA G₁) (uG₂ : OU SB G₂) (uA : OU SA tA) (uB : OU SB tB)
    (pA : PreTest tA SA σ) (pB : PreTest tB SB σ) (oA : OOneAt SA G₁ tA) (oB : OOneAt SB G₂ tB)
    (tyA : Typed W₁ tA σ) (tyB : Typed W₂ tB σ) (cA : Cons W₁ tA σ) (cB : Cons W₂ tB σ) :
    OOneAt (sitesUnion SA SB) (fuse W₁ a W₂ b) (tA.disjointUnion tB) := by
  have hW₁a := (t₁.occ a).mpr hG₁a
  have hW₂b := (t₂.occ b).mpr hG₂b
  let T := tA.disjointUnion tB
  have vF := vside_fuse (a := a) (b := b) vW₁ vW₂ hdis
  have gF := genSide_fuse (a := a) (b := b) gA gB hdis hG₁a hG₂b
  have tw := twin_fuse (a := a) (b := b) t₁ t₂ vW₁ vW₂ gA.vside gB.vside hW₁a hW₂b
  have pT : PreTest T (sitesUnion SA SB) σ := PreTest.union pA pB hdis fun _ h => h
  have hsp : Split T SA SB := split_of pA.loc pB.loc
  have hGT := fuse_glue_gen (a := a) (b := b) gA gB hdis hG₁a hG₂b uG₁ uG₂ uA uB pA pB oA oB
  have hty : Typed (fuse W₁ a W₂ b) T σ := fun {ℓ m p m' p' w t} hv ht => by
    rcases fuse_ray_cases vW₁ vW₂ hv with ⟨k, ℓ₁, w₁, h₁, -, e⟩ | ⟨k, q, ℓ₁, w₁, h₁, H⟩
    · obtain ⟨-, e2, rfl⟩ := ray_inj e
      subst e2
      rcases hsp ht with ⟨-, hm⟩ | ⟨hB, -⟩
      · rw [show m' = 2 * (m' / 2) by omega, gl_refV] at ht
        exact unif_rA a k (tyA h₁ ht)
      · exact (hdis _ (vray_plain vW₁ h₁).2.1 hB).elim
    · have hℓ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (ray_inj e).2.1.symm
      subst hℓ
      rcases hsp ht with ⟨hA', -⟩ | ⟨-, hm⟩
      · exact (hdis _ hA' (vray_plain vW₂ h₁).2.1).elim
      · rw [show m' = 2 * (m' / 2) + 1 by omega, gl_refT] at ht
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
        · obtain ⟨-, -, rfl⟩ := ray_inj e
          exact unif_ren odd (· / 2) (fun x => by simp only [odd]; omega) (tyB h₁ ht)
        · obtain ⟨-, -, rfl⟩ := ray_inj e
          exact tyB h₁ ht
  obtain ⟨κA, hκA⟩ := cA
  obtain ⟨κB, hκB⟩ := cB
  let κ : Nat → Nat → Term signature := fun n =>
    if n % 2 = 1 then (if n / 2 % 2 = 0 then κA (2 * (n / 2 / 2) + 1) else κB (2 * (n / 2 / 2) + 1))
    else if n / 2 = 2 * a then (fun y => if y % 2 = 0 then κA (2 * a) (y / 2) else κB (2 * b) (y / 2))
    else if n / 2 % 2 = 0 then κA (2 * (n / 2 / 2)) else κB (2 * (n / 2 / 2))
  refine (bridge vF gF tw pT hGT hty).mpr ⟨κ, fun ℓ m p m' p' w t hv ht => ?_⟩
  rcases fuse_ray_cases vW₁ vW₂ hv with ⟨k, ℓ₁, w₁, h₁, hm, e⟩ | ⟨k, q, ℓ₁, w₁, h₁, H⟩
  · obtain ⟨-, e2, rfl⟩ := ray_inj e
    subst e2 hm
    rcases hsp ht with ⟨-, hm'⟩ | ⟨hB, -⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m' = 2 * j := ⟨m' / 2, by omega⟩
      rw [gl_refV] at ht
      have eq := hκA _ _ _ _ _ _ _ h₁ ht
      have r : κ (2 * (2 * j) + 1) = κA (2 * j + 1) := by
        simp only [κ, show (2 * (2 * j) + 1) % 2 = 1 by omega,
          show (2 * (2 * j) + 1) / 2 % 2 = 0 by omega, show (2 * (2 * j) + 1) / 2 / 2 = j by omega,
          ↓reduceIte]
      rw [r, ← eq]
      by_cases hk : k = a
      · subst hk
        simp only [κ, rA, show 2 * (2 * k) % 2 ≠ 1 by omega, show 2 * (2 * k) / 2 = 2 * k by omega,
          ↓reduceIte, subst_ren]
        congr 1; funext x
        simp only [evn, show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega, ↓reduceIte]
      · simp only [κ, rA, hk, show 2 * (2 * k) % 2 ≠ 1 by omega,
          show 2 * (2 * k) / 2 = 2 * k by omega, show 2 * k ≠ 2 * a by omega,
          show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]
    · exact (hdis _ (vray_plain vW₁ h₁).2.1 hB).elim
  · have hℓ : ℓ₁ = ℓ := by
      rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (ray_inj e).2.1.symm
    subst hℓ
    rcases hsp ht with ⟨hA', -⟩ | ⟨-, hm'⟩
    · exact (hdis _ hA' (vray_plain vW₂ h₁).2.1).elim
    · obtain ⟨j, rfl⟩ : ∃ j, m' = 2 * j + 1 := ⟨m' / 2, by omega⟩
      rw [gl_refT] at ht
      have eq := hκB _ _ _ _ _ _ _ h₁ ht
      have r : κ (2 * (2 * j + 1) + 1) = κB (2 * j + 1) := by
        simp only [κ, show (2 * (2 * j + 1) + 1) % 2 = 1 by omega,
          show ¬ ((2 * (2 * j + 1) + 1) / 2 % 2 = 0) by omega,
          show (2 * (2 * j + 1) + 1) / 2 / 2 = j by omega, ↓reduceIte]
      rw [r, ← eq]
      rcases H with ⟨rfl, rfl, -, e⟩ | ⟨hk, rfl, -, e⟩
      · obtain ⟨-, -, rfl⟩ := ray_inj e
        simp only [κ, show 2 * (2 * a) % 2 ≠ 1 by omega, show 2 * (2 * a) / 2 = 2 * a by omega,
          ↓reduceIte, subst_ren]
        congr 1; funext x
        simp only [odd, show (2 * x + 1) % 2 ≠ 0 by omega, show (2 * x + 1) / 2 = x by omega,
          ↓reduceIte]
      · obtain ⟨-, -, rfl⟩ := ray_inj e
        simp only [κ, show 2 * (2 * k + 1) % 2 ≠ 1 by omega,
          show 2 * (2 * k + 1) / 2 = 2 * k + 1 by omega, show 2 * k + 1 ≠ 2 * a by omega,
          show ¬ ((2 * k + 1) % 2 = 0) by omega, show (2 * k + 1) / 2 = k by omega, ↓reduceIte]

end ParGlue

/-! ## M. The `⅋` step -/

section ParStep

variable {MA MB : PreBehaviour signature} {SA SB : StableSite → Prop} {σ : StableSite → Bool}
  {WA WB : RawConstellation signature → RawConstellation signature → Prop}

/-- `A ⅋ B = (¬A ⊙ ¬B)^⊥` in `𝒰ᵒ` (the shape of `ointerp`'s `par` clause, `⊥⊥⊥ = ⊥` aside). -/
def ppar (SA SB : StableSite → Prop) (MA MB : PreBehaviour signature) : PreBehaviour signature :=
  oneg (sitesUnion SA SB) (oitensor SA SB (oneg SA MA) (oneg SB MB))

/-- Witnesses of `A ⅋ B`: a witness of `A` and one of `B` with one star of each fused, and the
same fusion of their twins. Every choice of the two stars is allowed (different partitions). -/
def WitP (WA WB : RawConstellation signature → RawConstellation signature → Prop)
    (W G : RawConstellation signature) : Prop :=
  ∃ W₁ G₁ W₂ G₂ a b, WA W₁ G₁ ∧ WB W₂ G₂ ∧ (G₁ a).isSome ∧ (G₂ b).isSome ∧
    W = fuse W₁ a W₂ b ∧ G = fuse G₁ a G₂ b

/-- **A one-off member is typed against every test** orthogonal to it and to its generic twin. -/
theorem oneoff_typed {X G T : RawConstellation signature} {S : StableSite → Prop} {k p : Nat}
    {ℓ : StableSite} {w : Term signature} (gG : GenSide G S σ) (pT : PreTest T S σ)
    (oGT : OOneAt S G T) (vX : VSide X S σ) (o : OneOff X G σ k p ℓ w) (oXT : OOneAt S X T) :
    Typed X T σ := fun {ℓ' k' p' k'' p'' w' t} hx ht => by
  by_cases e : (k', p') = (k, p)
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [o.at₀] at hx
    obtain ⟨-, rfl, rfl⟩ := ray_inj (Option.some.inj hx)
    exact forcing gG pT oGT vX o oXT ht
  · rw [o.other k' p' e] at hx
    exact gG.typed hx ht

/-- **A fusion of members, each a typed twin of a generic member, is a member of `A ⅋ B`.** -/
theorem par_mem (hA : Iface MA SA σ WA) (hB : Iface MB SB σ WB)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) {W₁ G₁ W₂ G₂ : RawConstellation signature} {a b : Nat}
    (mG₁ : MA G₁) (gA : GenSide G₁ SA σ) (mW₁ : MA W₁) (vW₁ : VSide W₁ SA σ) (t₁ : Twin W₁ G₁)
    (ty₁ : ∀ tA, oneg SA MA tA → Typed W₁ tA σ)
    (mG₂ : MB G₂) (gB : GenSide G₂ SB σ) (mW₂ : MB W₂) (vW₂ : VSide W₂ SB σ) (t₂ : Twin W₂ G₂)
    (ty₂ : ∀ tB, oneg SB MB tB → Typed W₂ tB σ)
    (hG₁a : (G₁ a).isSome) (hG₂b : (G₂ b).isSome) :
    ppar SA SB MA MB (fuse W₁ a W₂ b) := by
  have uF := OU_fuse (a := a) (b := b) vW₁ vW₂ hdis (hA.inU _ mW₁) (hB.inU _ mW₂)
  refine ⟨uF, fun Y hY => (hY.2 _ ⟨uF, fun X hX => ?_⟩).symm⟩
  obtain ⟨tA, tB, htA, htB, rfl⟩ := hX
  have pA := (hA.tests htA).1
  have pB := (hB.tests htB).1
  have oA := htA.2 _ mG₁
  have oB := htB.2 _ mG₂
  exact (fuse_glue vW₁ vW₂ gA gB t₁ t₂ hdis hG₁a hG₂b (hA.inU _ mG₁) (hB.inU _ mG₂) htA.1 htB.1
    pA pB oA oB (ty₁ _ htA) (ty₂ _ htB)
    ((bridge vW₁ gA t₁ pA oA (ty₁ _ htA)).mp (htA.2 _ mW₁))
    ((bridge vW₂ gB t₂ pB oB (ty₂ _ htB)).mp (htB.2 _ mW₂))).symm

theorem GenSide.occ_of {G : RawConstellation signature} {S : StableSite → Prop}
    (g : GenSide G S σ) (ne : ∃ ℓ, S ℓ) : ∃ a, (G a).isSome := by
  obtain ⟨ℓ, hℓ⟩ := ne
  obtain ⟨k, p, v, h⟩ := g.cover ℓ hℓ
  exact ⟨k, occ_of_rayRef h⟩

/-- **The `⅋` step.** Interfaces of `A` at `SA` and of `B` at `SB`, on disjoint non-empty sites,
give one of `A ⅋ B = (¬A ⊙ ¬B)^⊥` at `SA ∪ SB` (in `𝒰ᵒ`), whose witnesses are fusions of
witnesses at any two stars. Generic in `A` and `B`. -/
theorem Iface.par (hA : Iface MA SA σ WA) (hB : Iface MB SB σ WB)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (neA : ∃ ℓ, SA ℓ) (neB : ∃ ℓ, SB ℓ) :
    Iface (ppar SA SB MA MB) (sitesUnion SA SB) σ (WitP WA WB) := by
  have genTy : ∀ {M : PreBehaviour signature} {S : StableSite → Prop} {G : RawConstellation signature},
      GenSide G S σ → ∀ T, oneg S M T → Typed G T σ := fun g _ _ => g.typed
  refine ⟨fun Φ h => h.1, ?_, fun {W G} hw => ?_, fun {W G} hw => ?_, fun {W G} hw => ?_⟩
  · obtain ⟨G₁, h₁⟩ := hA.base
    obtain ⟨G₂, h₂⟩ := hB.base
    obtain ⟨a, ha⟩ := (hA.gen h₁).2.occ_of neA
    obtain ⟨b, hb⟩ := (hB.gen h₂).2.occ_of neB
    exact ⟨_, _, _, _, _, _, _, h₁, h₂, ha, hb, rfl, rfl⟩
  · obtain ⟨W₁, G₁, W₂, G₂, a, b, h₁, h₂, ha, hb, rfl, rfl⟩ := hw
    obtain ⟨mG₁, gG₁⟩ := hA.gen h₁
    obtain ⟨mG₂, gG₂⟩ := hB.gen h₂
    exact ⟨par_mem hA hB hdis mG₁ gG₁ mG₁ gG₁.vside Twin.refl (genTy gG₁) mG₂ gG₂ mG₂
      gG₂.vside Twin.refl (genTy gG₂) ha hb, genSide_fuse gG₁ gG₂ hdis ha hb⟩
  · obtain ⟨W₁, G₁, W₂, G₂, a, b, h₁, h₂, ha, hb, rfl, rfl⟩ := hw
    obtain ⟨mG₁, gG₁⟩ := hA.gen h₁
    obtain ⟨mG₂, gG₂⟩ := hB.gen h₂
    obtain ⟨mW₁, vW₁, t₁⟩ := hA.mem h₁
    obtain ⟨mW₂, vW₂, t₂⟩ := hB.mem h₂
    exact ⟨par_mem hA hB hdis mG₁ gG₁ mW₁ vW₁ t₁ (fun _ h => ((hA.tests h).2.2 h₁).1) mG₂ gG₂
      mW₂ vW₂ t₂ (fun _ h => ((hB.tests h).2.2 h₂).1) ha hb, vside_fuse vW₁ vW₂ hdis,
      twin_fuse t₁ t₂ vW₁ vW₂ gG₁.vside gG₂.vside ((t₁.occ a).mpr ha) ((t₂.occ b).mpr hb)⟩
  · obtain ⟨W₁, G₁, W₂, G₂, a, b, h₁, h₂, ha, hb, rfl, rfl⟩ := hw
    obtain ⟨mG₁, gG₁⟩ := hA.gen h₁
    obtain ⟨mG₂, gG₂⟩ := hB.gen h₂
    obtain ⟨mW₁, vW₁, t₁⟩ := hA.mem h₁
    obtain ⟨mW₂, vW₂, t₂⟩ := hB.mem h₂
    intro n p ℓ w hv
    rcases fuse_ray_cases vW₁ vW₂ hv with ⟨k, ℓ₁, w₁, h₁', rfl, e⟩ | ⟨k, q, ℓ₁, w₁, h₂', H⟩
    · obtain ⟨-, e2, rfl⟩ := ray_inj e
      subst e2
      obtain ⟨X, mX, vX, oX⟩ := hA.oneoff h₁ h₁'
      have tyX : ∀ tA, oneg SA MA tA → Typed X tA σ := fun tA h =>
        oneoff_typed gG₁ (hA.tests h).1 (h.2 _ mG₁) vX oX (h.2 _ mX)
      exact ⟨fuse X a G₂ b, par_mem hA hB hdis mG₁ gG₁ mX vX oX.twin tyX mG₂ gG₂ mG₂ gG₂.vside
        Twin.refl (genTy gG₂) ha hb, vside_fuse vX gG₂.vside hdis,
        oneOff_fuseL oX vX gG₁.vside ha hb⟩
    · have hℓ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (ray_inj e).2.1.symm
      subst hℓ
      obtain ⟨X, mX, vX, oX⟩ := hB.oneoff h₂ h₂'
      have tyX : ∀ tB, oneg SB MB tB → Typed X tB σ := fun tB h =>
        oneoff_typed gG₂ (hB.tests h).1 (h.2 _ mG₂) vX oX (h.2 _ mX)
      have hsz := twin_sz (a := a) t₁ vW₁ gG₁.vside
      refine ⟨fuse G₁ a X b, par_mem hA hB hdis mG₁ gG₁ mG₁ gG₁.vside Twin.refl (genTy gG₁) mG₂
        gG₂ mX vX oX.twin tyX ha hb, vside_fuse gG₁.vside vX hdis, ?_⟩
      have o := oneOff_fuseR (X := G₁) (a := a) oX ha hb
      rcases H with ⟨rfl, rfl, rfl, e⟩ | ⟨hk, rfl, rfl, e⟩
      · obtain ⟨-, -, rfl⟩ := ray_inj e
        simp only [↓reduceIte] at o
        rw [hsz]; exact o
      · obtain ⟨-, -, rfl⟩ := ray_inj e
        simp only [hk, ↓reduceIte] at o
        exact o

end ParStep

/-! ## N. The atoms' interfaces -/

section Atoms

variable {σ : StableSite → Bool}

theorem one_ref00 (c : Bool) (ℓ : StableSite) (t : Term signature) :
    (one c ℓ t).rayRef 0 0 = some (ray c ℓ t) := rfl

theorem one_occ {c : Bool} {ℓ : StableSite} {t : Term signature} (k : Nat) :
    ((one c ℓ t) k).isSome ↔ k = 0 :=
  ⟨one_star_occ k, fun h => by subst h; rfl⟩

theorem vside_one {c : Bool} {ℓ : StableSite} {t : Term signature} (hσ : σ ℓ = c)
    (ht : PlainTerm t) : VSide (one c ℓ t) (· = ℓ) σ := by
  refine ⟨fun {k p x} h => ?_, fun {ℓ' k p k' p' w w'} h h' => ?_⟩
  · obtain ⟨-, -, rfl⟩ := unary_rayRef h
    exact ⟨ℓ, t, rfl, ht, by rw [hσ]⟩
  · obtain ⟨rfl, rfl, -⟩ := unary_rayRef h
    obtain ⟨rfl, rfl, -⟩ := unary_rayRef h'
    rfl

theorem genSide_one {c : Bool} {ℓ : StableSite} (hσ : σ ℓ = c) :
    GenSide (one c ℓ X) (· = ℓ) σ := by
  refine ⟨vside_one hσ plainTerm_X, fun {k p x} h => ?_, fun {k p p' v ℓ₁ ℓ₂} h h' => ?_,
    fun ℓ' hℓ => ⟨0, 0, 0, by subst hℓ; rw [hσ]; rfl⟩⟩
  · obtain ⟨-, -, rfl⟩ := unary_rayRef h
    exact ⟨ℓ, 0, by rw [hσ]; rfl⟩
  · obtain ⟨-, rfl, -⟩ := unary_rayRef h
    obtain ⟨-, rfl, -⟩ := unary_rayRef h'
    rfl

theorem oneOff_one {c : Bool} {ℓ : StableSite} {w : Term signature} (hσ : σ ℓ = c) :
    OneOff (one c ℓ w) (one c ℓ X) σ 0 0 ℓ w := by
  refine ⟨fun k => by rw [one_occ, one_occ], by rw [hσ]; rfl, ⟨X, by rw [hσ]; rfl⟩,
    fun k p hne => ?_⟩
  cases h1 : (one c ℓ w).rayRef k p with
  | none =>
    cases h2 : (one c ℓ X).rayRef k p with
    | none => rfl
    | some y => obtain ⟨rfl, rfl, -⟩ := unary_rayRef h2; exact (hne rfl).elim
  | some y => obtain ⟨rfl, rfl, -⟩ := unary_rayRef h1; exact (hne rfl).elim

/-- **The atom's interface**, for a behaviour `M` at the one site `ℓ`, members of sign `c`: the
generic member `[cℓ(X)]`, and as witnesses every one-ray member `[cℓ(w)]` with `w` plain. -/
def WitAtom (M : PreBehaviour signature) (c : Bool) (ℓ : StableSite)
    (W G : RawConstellation signature) : Prop :=
  G = one c ℓ X ∧ ∃ w, PlainTerm w ∧ M (one c ℓ w) ∧ W = one c ℓ w

theorem Iface.atom {M : PreBehaviour signature} {c : Bool} {ℓ : StableSite} (hσ : σ ℓ = c)
    (inU : ∀ Φ, M Φ → OU (· = ℓ) Φ) (mX : M (one c ℓ X)) :
    Iface M (· = ℓ) σ (WitAtom M c ℓ) := by
  refine ⟨inU, ⟨_, rfl, X, plainTerm_X, mX, rfl⟩, fun {W G} hw => ?_, fun {W G} hw => ?_,
    fun {W G} hw => ?_⟩
  · obtain ⟨rfl, -⟩ := hw; exact ⟨mX, genSide_one hσ⟩
  · obtain ⟨rfl, w, pw, mw, rfl⟩ := hw
    exact ⟨mw, vside_one hσ pw, (oneOff_one hσ).twin⟩
  · obtain ⟨rfl, w, pw, mw, rfl⟩ := hw
    intro k p ℓ' w' h
    obtain ⟨rfl, rfl, e⟩ := unary_rayRef h
    obtain ⟨-, rfl, rfl⟩ := ray_inj e
    exact ⟨_, mw, vside_one hσ pw, oneOff_one hσ⟩

/-- **`Xᵢ` at `u`**: `Ωᵒ_i`, positive members. -/
theorem iface_atom (i : Nat) (u : SequentVertex) (hσ : σ (.address u) = true) :
    Iface (ointerp (.atom i) u) (formulaSites (.atom i) u) σ
      (WitAtom (ointerp (.atom i) u) true (.address u)) :=
  Iface.atom hσ (fun _ h => h.1) (gens_memO _ (.inl rfl))

/-- **`Xᵢ^⊥` at `v`**: `¬Ωᵒ_i`, negative members. -/
theorem iface_negAtom (i : Nat) (v : SequentVertex) (hσ : σ (.address v) = false) :
    Iface (ointerp (.negAtom i) v) (formulaSites (.negAtom i) v) σ
      (WitAtom (ointerp (.negAtom i) v) false (.address v)) :=
  Iface.atom hσ (fun _ h => h.1) (negS_testO plainTerm_X (unif_X _))

end Atoms

/-! ## O. Sanity check: the earlier shape lemmas from the generic steps and the atoms -/

section Sanity

abbrev σT : StableSite → Bool := fun _ => true

theorem unif_of_ren {f : Nat → Nat} {w t : Term signature} (h : Unif (ren f w) t) : Unif w t := by
  obtain ⟨α, β, e⟩ := h
  exact ⟨fun x => α (f x), β, by rw [← e, subst_ren]⟩

/-- **The interface of `X₀ ⊗ X₁` at `r₀`**, by the generic `⊗` step from the atoms. -/
theorem iface01 : Iface (ointerp (.tensor (.atom 0) (.atom 1)) r₀)
    (formulaSites (.tensor (.atom 0) (.atom 1)) r₀) σT
    (WitT (WitAtom (ointerp (.atom 0) lu₀) true (.address lu₀))
      (WitAtom (ointerp (.atom 1) lu₁) true (.address lu₁))) :=
  Iface.tensor (iface_atom 0 lu₀ rfl) (iface_atom 1 lu₁ rfl)
    (fun _ h h' => lu_ne (h.symm.trans h'))

/-- **`V0Tree`'s joint clause, recovered** (`tside_joint` for `tensor_test_shape`): a star of a test
of `X₀ ⊗ X₁` holding `−u₀(t₀)` and `−u₁(t₁)` has one substitution solving both against `0·X`,
`1·X`. From `iface01` and the witness `[+u₀(0·X)] ⊎ [+u₁(1·X)]`. -/
theorem tensor_joint {A : RawConstellation signature}
    (h : oitests (.tensor (.atom 0) (.atom 1)) r₀ A) {k q₀ q₁ : Nat} {t₀ t₁ : Term signature}
    (h₀ : A.rayRef k q₀ = some (ray false (.address lu₀) t₀))
    (h₁ : A.rayRef k q₁ = some (ray false (.address lu₁) t₁)) :
    ∃ α β₀ β₁ : Nat → Term signature, Term.subst α t₀ = Term.subst β₀ (dot (idxTerm 0) X) ∧
      Term.subst α t₁ = Term.subst β₁ (dot (idxTerm 1) X) := by
  have w : WitT (WitAtom (ointerp (.atom 0) lu₀) true (.address lu₀))
      (WitAtom (ointerp (.atom 1) lu₁) true (.address lu₁))
      ((one true (.address lu₀) (dot (idxTerm 0) X)).disjointUnion
        (one true (.address lu₁) (dot (idxTerm 1) X)))
      ((one true (.address lu₀) X).disjointUnion (one true (.address lu₁) X)) :=
    ⟨_, _, _, _, ⟨rfl, _, plainTerm_idxX 0, gens_memO _ (.inr rfl), rfl⟩,
      ⟨rfl, _, plainTerm_idxX 1, gens_memO _ (.inr rfl), rfl⟩, rfl, rfl⟩
  obtain ⟨-, -, hc⟩ := iface01.tests h
  obtain ⟨-, κ, hκ⟩ := hc w
  exact ⟨κ (2 * k + 1), κ (2 * 0), κ (2 * 1),
    (hκ _ 0 0 k q₀ _ _ ((gl_refV 0 0).trans (one_ref00 _ _ _)) h₀).symm,
    (hκ _ 1 0 k q₁ _ _ ((gl_refT 0 0).trans (one_ref00 _ _ _)) h₁).symm⟩

abbrev W01 (w₀ w₁ : Term signature) : RawConstellation signature :=
  (one true u0 w₀).disjointUnion (one true u1 w₁)

abbrev WitFL : RawConstellation signature → RawConstellation signature → Prop :=
  WitP (WitT (WitAtom (ointerp (.atom 0) (child wL .left)) true u0)
    (WitAtom (ointerp (.atom 1) (child wL .right)) true u1))
    (WitAtom (ointerp (.atom 2) (child r₀ .right)) true u2)

/-- **The interface of `(X₀ ⊗ X₁) ⅋ X₂` at `r₀`**, by the generic `⅋` step over the `⊗` step. -/
theorem ifaceFL : Iface (ointerp FL r₀) (formulaSites FL r₀) σT WitFL :=
  Iface.par
    (Iface.tensor (iface_atom 0 (child wL .left) rfl) (iface_atom 1 (child wL .right) rfl)
      (fun ℓ h h' => absurd (h.symm.trans h') (by decide)))
    (iface_atom 2 (child r₀ .right) rfl)
    (fun ℓ h h' => by rcases h with h | h <;> exact absurd (h.symm.trans h') (by decide))
    ⟨u0, .inl rfl⟩ ⟨u2, rfl⟩

theorem witFL (w₀ w₁ w₂ : Term signature) (p₀ : PlainTerm w₀) (p₁ : PlainTerm w₁)
    (p₂ : PlainTerm w₂) (m₀ : ointerp (.atom 0) (child wL .left) (one true u0 w₀))
    (m₁ : ointerp (.atom 1) (child wL .right) (one true u1 w₁))
    (m₂ : ointerp (.atom 2) (child r₀ .right) (one true u2 w₂)) (a : Nat) (ha : a = 0 ∨ a = 1) :
    WitFL (fuse (W01 w₀ w₁) a (one true u2 w₂) 0) (fuse (W01 X X) a (one true u2 X) 0) :=
  ⟨_, _, _, _, a, 0, ⟨_, _, _, _, ⟨rfl, _, p₀, m₀, rfl⟩, ⟨rfl, _, p₁, m₁, rfl⟩, rfl, rfl⟩,
    ⟨rfl, _, p₂, m₂, rfl⟩, by rcases ha with rfl | rfl <;> rfl, rfl, rfl, rfl⟩

/-- **`V0Nested`'s `left_shape`, its joint clause recovered**: a star of a test of
`(X₀ ⊗ X₁) ⅋ X₂` holding `−u₀(t₀)` and `−u₁(t₁)` has one substitution solving both against `0·X`,
`1·X`. From `ifaceFL` and the fused witness `[+u₀(0·X), +u₂(2·X)] ⊎ [+u₁(1·X)]` (variables
renamed apart in the fused star). -/
theorem left_joint {A : RawConstellation signature} (h : oitests FL r₀ A) {k q₀ q₁ : Nat}
    {t₀ t₁ : Term signature} (h₀ : A.rayRef k q₀ = some (ray false u0 t₀))
    (h₁ : A.rayRef k q₁ = some (ray false u1 t₁)) :
    ∃ α β₀ β₁ : Nat → Term signature, Term.subst α t₀ = Term.subst β₀ (dot (idxTerm 0) X) ∧
      Term.subst α t₁ = Term.subst β₁ (dot (idxTerm 1) X) := by
  have w := witFL _ _ _ (plainTerm_idxX 0) (plainTerm_idxX 1) (plainTerm_idxX 2)
    (gens_memO _ (.inr rfl)) (gens_memO _ (.inr rfl)) (gens_memO _ (.inr rfl)) 0 (.inl rfl)
  obtain ⟨-, -, hc⟩ := ifaceFL.tests h
  obtain ⟨-, κ, hκ⟩ := hc w
  have r₀' := fuse_refXa (a := 0) (Y := one true u2 (dot (idxTerm 2) X)) (b := 0) rfl
    ((gl_refV 0 0).trans (one_ref00 true u0 (dot (idxTerm 0) X)) :
      (W01 (dot (idxTerm 0) X) (dot (idxTerm 1) X)).rayRef (2 * 0) 0 = _)
  rw [ren_ray] at r₀'
  have r₁' : (fuse (W01 (dot (idxTerm 0) X) (dot (idxTerm 1) X)) 0
      (one true u2 (dot (idxTerm 2) X)) 0).rayRef (2 * 1) 0 =
      some (ray true u1 (dot (idxTerm 1) X)) :=
    (fuse_refX (by decide)).trans ((gl_refT 0 0).trans (one_ref00 _ _ _))
  have e₀ := hκ _ _ _ k q₀ _ _ r₀' h₀
  have e₁ := hκ _ _ _ k q₁ _ _ r₁' h₁
  rw [subst_ren] at e₀
  exact ⟨κ (2 * k + 1), _, _, e₀.symm, e₁.symm⟩

/-- **`left_shape`'s typing clause recovered**: every `−u₂(t₂)` of a test of `(X₀ ⊗ X₁) ⅋ X₂`
unifies with `2·X`. -/
theorem left_typed {A : RawConstellation signature} (h : oitests FL r₀ A) {k q : Nat}
    {t : Term signature} (ht : A.rayRef k q = some (ray false u2 t)) :
    Unif (dot (idxTerm 2) X) t := by
  have w := witFL _ _ _ (plainTerm_idxX 0) (plainTerm_idxX 1) (plainTerm_idxX 2)
    (gens_memO _ (.inr rfl)) (gens_memO _ (.inr rfl)) (gens_memO _ (.inr rfl)) 0 (.inl rfl)
  obtain ⟨-, -, hc⟩ := ifaceFL.tests h
  obtain ⟨hty, -⟩ := hc w
  have r := fuse_refYb (X := W01 (dot (idxTerm 0) X) (dot (idxTerm 1) X)) (a := 0) (b := 0)
    (q := 0) rfl (one_ref00 true u2 (dot (idxTerm 2) X))
  rw [ren_ray] at r
  exact unif_of_ren (hty r ht)

/-- **`left_shape`'s exclusions recovered**: no star of a test of `(X₀ ⊗ X₁) ⅋ X₂` holds both a
`−uᵢ` (`i = 0, 1`) and a `−u₂`: with the generic member whose fused star is `[+uᵢ, +u₂]`, two links
would join the same two stars (`no_double`), against the tree of `Iface.tests` (i). -/
theorem left_exclusion {A : RawConstellation signature} (h : oitests FL r₀ A) (i : Nat)
    (hi : i = 0 ∨ i = 1) {k q q' : Nat} {t t' : Term signature}
    (hq : A.rayRef k q = some (ray false (if i = 0 then u0 else u1) t))
    (hq' : A.rayRef k q' = some (ray false u2 t')) : False := by
  have w := witFL X X X plainTerm_X plainTerm_X plainTerm_X (gens_memO _ (.inl rfl))
    (gens_memO _ (.inl rfl)) (gens_memO _ (.inl rfl)) i hi
  obtain ⟨pA, hT, -⟩ := ifaceFL.tests h
  obtain ⟨hac, -⟩ := hT w
  let G := fuse (W01 X X) i (one true u2 X) 0
  have occ : ((W01 X X) i).isSome := by rcases hi with rfl | rfl <;> rfl
  have rW : (W01 X X).rayRef i 0 = some (ray true (if i = 0 then u0 else u1) X) := by
    rcases hi with rfl | rfl
    · exact (gl_refV 0 0).trans (one_ref00 _ _ _)
    · exact (gl_refT 0 0).trans (one_ref00 _ _ _)
  have szp : 0 < sz (W01 X X) i := sz_gt rW
  have rX := fuse_refXa (a := i) (Y := one true u2 X) (b := 0) rfl rW
  have rY := fuse_refYb (X := W01 X X) (a := i) (b := 0) (q := 0) occ (one_ref00 true u2 X)
  rw [ren_ray] at rX rY
  have d1 := dual_pn (ℓ := if i = 0 then u0 else u1) (ren_plain evn plainTerm_X)
    (loc_ray pA.loc hq).1 (unif_var (2 * 0) t)
  have d2 := dual_pn (ℓ := u2) (ren_plain odd plainTerm_X) (loc_ray pA.loc hq').1
    (unif_var (2 * 0 + 1) t')
  exact no_double hac ((gl_refV (T := A) (2 * i) 0).trans rX) ((gl_refT k q).trans hq) d1
    ((gl_refV (T := A) (2 * i) _).trans rY) ((gl_refT k q').trans hq') d2 (by omega)

abbrev σF : StableSite → Bool := fun _ => false

abbrev WitFR : RawConstellation signature → RawConstellation signature → Prop :=
  WitT (WitP (WitAtom (ointerp (.negAtom 0) (child wR .left)) false v0)
    (WitAtom (ointerp (.negAtom 1) (child wR .right)) false v1))
    (WitAtom (ointerp (.negAtom 2) (child r₁ .right)) false v2)

/-- **The interface of `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥` at `r₁`**, by the `⊗` step over the `⅋` step. -/
theorem ifaceFR : Iface (ointerp FR r₁) (formulaSites FR r₁) σF WitFR :=
  Iface.tensor
    (Iface.par (iface_negAtom 0 (child wR .left) rfl) (iface_negAtom 1 (child wR .right) rfl)
      (fun _ h h' => absurd (h.symm.trans h') (by decide)) ⟨v0, rfl⟩ ⟨v1, rfl⟩)
    (iface_negAtom 2 (child r₁ .right) rfl)
    (fun _ h h' => by rcases h with h | h <;> exact absurd (h.symm.trans h') (by decide))

theorem ground_idx {i : Nat} {g : Term signature} (hg : Ground g) : Ground (dot (idxTerm i) g) :=
  fun θ => by rw [subst_dot, subst_idxTerm, hg θ]

theorem ren_ground {f : Nat → Nat} {g : Term signature} (hg : Ground g) : ren f g = g := hg _

/-- **`V0Nested`'s `right_shape`, its joint clause recovered** (`kk_ground`'s conclusion): for
ground plain `g₀`, `g₁` and any plain `q₂ ~ 2·X`, every star of a test of
`(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥` has one substitution sending its `+v₀`, `+v₁`, `+v₂` payloads to `0·g₀`,
`1·g₁` and an instance of `q₂`. From `ifaceFR` and the witness
`[−v₀(0·g₀), −v₁(1·g₁)] ⊎ [−v₂(q₂)]`. Unlike `kk_ground`, no shape hypothesis is needed. -/
theorem right_joint {B : RawConstellation signature} (h : oitests FR r₁ B)
    {g₀ g₁ q₂ : Term signature} (gg₀ : Ground g₀) (gg₁ : Ground g₁) (pg₀ : PlainTerm g₀)
    (pg₁ : PlainTerm g₁) (pq : PlainTerm q₂) (uq : Unif q₂ (dot (idxTerm 2) X)) (kb : Nat) :
    ∃ β γ : Nat → Term signature,
      (∀ q s, B.rayRef kb q = some (ray true v0 s) → Term.subst β s = dot (idxTerm 0) g₀) ∧
      (∀ q s, B.rayRef kb q = some (ray true v1 s) → Term.subst β s = dot (idxTerm 1) g₁) ∧
      (∀ q s, B.rayRef kb q = some (ray true v2 s) → Term.subst β s = Term.subst γ q₂) := by
  have un : ∀ (i : Nat) {g : Term signature}, Ground g →
      Unif (dot (idxTerm i) g) (dot (idxTerm i) X) := fun i g hg =>
    ⟨Term.var, fun _ => g, by rw [subst_var_self, subst_idx]⟩
  let q₀ := dot (idxTerm 0) g₀
  let q₁ := dot (idxTerm 1) g₁
  have w : WitFR ((fuse (one false v0 q₀) 0 (one false v1 q₁) 0).disjointUnion (one false v2 q₂))
      ((fuse (one false v0 X) 0 (one false v1 X) 0).disjointUnion (one false v2 X)) :=
    ⟨_, _, _, _, ⟨_, _, _, _, 0, 0, ⟨rfl, _, plain_idx 0 pg₀, negS_testO (plain_idx 0 pg₀)
      (un 0 gg₀), rfl⟩, ⟨rfl, _, plain_idx 1 pg₁, negS_testO (plain_idx 1 pg₁) (un 1 gg₁), rfl⟩,
      rfl, rfl, rfl, rfl⟩, ⟨rfl, _, pq, negS_testO pq uq, rfl⟩, rfl, rfl⟩
  obtain ⟨-, -, hc⟩ := ifaceFR.tests h
  obtain ⟨-, κ, hκ⟩ := hc w
  have r0 : ((fuse (one false v0 q₀) 0 (one false v1 q₁) 0).disjointUnion
      (one false v2 q₂)).rayRef (2 * 0) 0 = some (ray false v0 q₀) := by
    rw [gl_refV, fuse_refXa (a := 0) (b := 0) rfl (one_ref00 false v0 q₀), ren_ray,
      ren_ground (ground_idx gg₀)]
  have r1 : ((fuse (one false v0 q₀) 0 (one false v1 q₁) 0).disjointUnion
      (one false v2 q₂)).rayRef (2 * 0) (sz (one false v0 q₀) 0 + 0) =
      some (ray false v1 q₁) := by
    rw [gl_refV, fuse_refYb (a := 0) (b := 0) rfl (one_ref00 false v1 q₁), ren_ray,
      ren_ground (ground_idx gg₁)]
  have r2 : ((fuse (one false v0 q₀) 0 (one false v1 q₁) 0).disjointUnion
      (one false v2 q₂)).rayRef (2 * 0 + 1) 0 = some (ray false v2 q₂) := by
    rw [gl_refT]; rfl
  refine ⟨κ (2 * kb + 1), κ (2 * (2 * 0 + 1)), fun q s hs => ?_, fun q s hs => ?_,
    fun q s hs => (hκ _ _ _ kb q _ _ r2 hs).symm⟩
  · rw [← hκ _ _ _ kb q _ _ r0 hs]; exact ground_idx gg₀ _
  · rw [← hκ _ _ _ kb q _ _ r1 hs]; exact ground_idx gg₁ _

/-- **`V0Nested`'s Q3 witness `B₃` is excluded by the interface's joint clause** (`right_joint`
with `g₀ = g₁ = 0`, `q₂ = 2·(1·X)`): its star `[+v₀(0·X), +v₂(2·X)]` would need `X ↦ 0` and
`2·X` an instance of `2·(1·X)`. As `B3_not_test`, now from the generic interface. -/
theorem B3_excluded : ¬ oitests FR r₁ B3 := fun h => by
  have g0 : Ground (idxTerm 0 : Term signature) := fun θ => subst_idxTerm θ 0
  obtain ⟨β, γ, h0, -, h2⟩ := right_joint h g0 g0 (plainTerm_idxTerm 0) (plainTerm_idxTerm 0)
    (oneVar_idx2 2 1).1 ⟨Term.var, fun _ => dot (idxTerm 1) X, by rw [subst_var_self, subst_idx]⟩ 0
  have e0 := h0 0 _ rfl
  have e2 := h2 1 _ rfl
  rw [subst_idx] at e0 e2
  rw [subst_dot, subst_idxTerm, subst_idx] at e2
  have f := ((dot_inj e0).2).symm.trans (dot_inj e2).2
  exact dot_ne_branchTerm _ _ .right f.symm

end Sanity

/-! ## P. Corollary: every MLL formula has an interface (induction on formulas, not proof nets) -/

section AllFormulas

/-- `σ` gives each leaf of `C` at `w` the sign of its members: `+` for `Xᵢ`, `−` for `Xᵢ^⊥`. -/
def PolOK (σ : StableSite → Bool) : Formula → SequentVertex → Prop
  | .atom _, w => σ (.address w) = true
  | .negAtom _, w => σ (.address w) = false
  | .tensor a b, w => PolOK σ a (child w .left) ∧ PolOK σ b (child w .right)
  | .par a b, w => PolOK σ a (child w .left) ∧ PolOK σ b (child w .right)

theorem sites_nonempty : ∀ (C : Formula) (w : SequentVertex), ∃ ℓ, formulaSites C w ℓ
  | .atom _, w => ⟨.address w, rfl⟩
  | .negAtom _, w => ⟨.address w, rfl⟩
  | .tensor a _, w => let ⟨ℓ, h⟩ := sites_nonempty a (child w .left); ⟨ℓ, .inl h⟩
  | .par a _, w => let ⟨ℓ, h⟩ := sites_nonempty a (child w .left); ⟨ℓ, .inl h⟩

/-- **Every MLL formula has an interaction interface in `𝒰ᵒ`**, by `Iface.atom`, `Iface.tensor`
and `Iface.par` along the formula. -/
theorem iface_all {σ : StableSite → Bool} : ∀ (C : Formula) (w : SequentVertex), PolOK σ C w →
    ∃ Wit, Iface (ointerp C w) (formulaSites C w) σ Wit
  | .atom i, w, h => ⟨_, iface_atom i w h⟩
  | .negAtom i, w, h => ⟨_, iface_negAtom i w h⟩
  | .tensor a b, w, ⟨ha, hb⟩ =>
      let ⟨_, Ia⟩ := iface_all a _ ha
      let ⟨_, Ib⟩ := iface_all b _ hb
      ⟨_, Iface.tensor Ia Ib (formulaSites_apart a b w)⟩
  | .par a b, w, ⟨ha, hb⟩ =>
      let ⟨_, Ia⟩ := iface_all a _ ha
      let ⟨_, Ib⟩ := iface_all b _ hb
      ⟨_, Iface.par Ia Ib (formulaSites_apart a b w) (sites_nonempty a _) (sites_nonempty b _)⟩

/-- The negative leaves of `C` at `w`. -/
def negLeaf : Formula → SequentVertex → StableSite → Bool
  | .atom _, _, _ => false
  | .negAtom _, w, ℓ => decide (ℓ = .address w)
  | .tensor a b, w, ℓ => negLeaf a (child w .left) ℓ || negLeaf b (child w .right) ℓ
  | .par a b, w, ℓ => negLeaf a (child w .left) ℓ || negLeaf b (child w .right) ℓ

theorem negLeaf_sites : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    negLeaf C w ℓ = true → formulaSites C w ℓ
  | .atom _, _, _, h => by simp [negLeaf] at h
  | .negAtom _, w, ℓ, h => by simp only [negLeaf, decide_eq_true_eq] at h; exact h
  | .tensor a b, w, ℓ, h => by
      simp only [negLeaf, Bool.or_eq_true] at h
      exact h.elim (fun h => .inl (negLeaf_sites a _ ℓ h)) (fun h => .inr (negLeaf_sites b _ ℓ h))
  | .par a b, w, ℓ, h => by
      simp only [negLeaf, Bool.or_eq_true] at h
      exact h.elim (fun h => .inl (negLeaf_sites a _ ℓ h)) (fun h => .inr (negLeaf_sites b _ ℓ h))

theorem polOK_aux (σ : StableSite → Bool) :
    ∀ (C : Formula) (w : SequentVertex), (∀ ℓ, formulaSites C w ℓ → σ ℓ = !negLeaf C w ℓ) →
      PolOK σ C w
  | .atom _, w, h => by have := h _ rfl; simp only [negLeaf, Bool.not_false] at this; exact this
  | .negAtom _, w, h => by
      have := h _ rfl; simp only [negLeaf, decide_true, Bool.not_true] at this; exact this
  | .tensor a b, w, h => ⟨polOK_aux σ a _ fun ℓ hℓ => by
        rw [h ℓ (.inl hℓ)]; simp only [negLeaf]
        cases hb : negLeaf b (child w .right) ℓ
        · simp
        · exact (formulaSites_apart a b w ℓ hℓ (negLeaf_sites b _ ℓ hb)).elim,
      polOK_aux σ b _ fun ℓ hℓ => by
        rw [h ℓ (.inr hℓ)]; simp only [negLeaf]
        cases ha : negLeaf a (child w .left) ℓ
        · simp
        · exact (formulaSites_apart a b w ℓ (negLeaf_sites a _ ℓ ha) hℓ).elim⟩
  | .par a b, w, h => ⟨polOK_aux σ a _ fun ℓ hℓ => by
        rw [h ℓ (.inl hℓ)]; simp only [negLeaf]
        cases hb : negLeaf b (child w .right) ℓ
        · simp
        · exact (formulaSites_apart a b w ℓ hℓ (negLeaf_sites b _ ℓ hb)).elim,
      polOK_aux σ b _ fun ℓ hℓ => by
        rw [h ℓ (.inr hℓ)]; simp only [negLeaf]
        cases ha : negLeaf a (child w .left) ℓ
        · simp
        · exact (formulaSites_apart a b w ℓ (negLeaf_sites a _ ℓ ha) hℓ).elim⟩

/-- **(i) and (ii) for the tests of every MLL formula** in `𝒰ᵒ`: with the signs of its leaves,
every test of `C` at `w` is a test side, a tree with each generic member, and typed and jointly
solved against each witness of `C`'s interface. -/
theorem tests_all (C : Formula) (w : SequentVertex) :
    ∃ Wit, Iface (ointerp C w) (formulaSites C w) (fun ℓ => !negLeaf C w ℓ) Wit ∧
      ∀ T, oitests C w T → PreTest T (formulaSites C w) (fun ℓ => !negLeaf C w ℓ) ∧
        ∀ {W G}, Wit W G → DependencyAcyclic (Gl G T) selectStable ∧
          Typed W T (fun ℓ => !negLeaf C w ℓ) ∧ Cons W T (fun ℓ => !negLeaf C w ℓ) := by
  obtain ⟨Wit, I⟩ := iface_all C w (polOK_aux _ C w fun _ _ => rfl)
  refine ⟨Wit, I, fun T hT => ?_⟩
  obtain ⟨hP, hTr, hC⟩ := I.tests hT
  exact ⟨hP, fun hw => ⟨(hTr hw).1, (hC hw).1, (hC hw).2⟩⟩

end AllFormulas

end TranscendentalSyntax.MLL.ProbeV0Generic
