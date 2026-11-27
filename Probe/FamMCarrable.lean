import Probe.FamM

/-!
# Research probe (#58, C3): F3.4, the carrable maps of `Fam_×(M)`

**Never merged into main.** A probe of review 29 (#58, issuecomment-7226312781), on the research
branch `research/c3-free-term-lifts`. It proves agent F's F3.4 (agent F's report, §4; record
issuecomment-7225925637, §1) in `Fam_×(M)` (`Probe.FamM`), with agent E's concrete form of it,
Theorem S (issuecomment-7225524588, §1).

**F3.4.** A map `p : E → Γ` has a pullback along every `σ : Δ → Γ` exactly when `p` is
isomorphic over `Γ` to a product projection `π₁ : Γ ⅋ B → Γ`, or is an isomorphism.
- In `Fam_×(M)`, on nonempty families: `carrable_iff_projection`.
- In `C⁺`, with the empty family as the terminal object: `carrablePlus_iff_projection`.
- In every slice over an object `B₀`: `sliceCarrable_iff_projection`, by `sliceCarrable_iff`: cones
  in the slice are the cones in `Fam_×(M)`.
- Concretely (agent E's Theorem S): `p = (φ, t)` is carrable exactly when `φ` is injective and every
  `t_k` is `x` (`carrable_iff_injective_X`).

**The proof** (agent F's, re-derived; agent E's Theorem S has the same steps).
- Step 1 (`no_cone_of_term_ne_X`): if `t_{k₀} ≠ x`, the constant map `σ : Y₀ → Γ` with
  `(indexTerm γ_{k₀})·l` at `k₀`, or `(indexTerm γ_{k₀})·(l·l)` if `t_{k₀}` is the former, admits
  no cone. A cone needs `w ∈ M` with `t_{k₀}[w/x]` that constant. If `t_{k₀}` contains `x`, then `w`
  is a subterm of `l` or of `l·l`, against (M-b); if it is ground, it differs from the constant.
- Step 2 (`no_cone_of_not_injective`): if two outputs come from one component, the two distinct
  constants of (M-a) at them admit no cone.
- Step 3 (`exists_projection_of_injective`): then `p` is `π₁` after the permutation of components
  that lists `φ`'s image first and the unused components after it (`withUnused`).
- Conversely (`carrable_fst`, `carrable_of_isIso`, `Carrable.comp_isIso`): the pullback of
  `π₁ : Γ ⅋ B → Γ` along `σ` is `Δ ⅋ B` (`fstCone`), isomorphisms are carrable, and carrability is
  invariant under an isomorphism of the source.
- "Has a pullback" is `HasPullback`: a universal cone, with apex and stages in the class of objects.
  Steps 1 and 2 show more: no cone exists at all, from any stage.
-/

namespace TranscendentalSyntax.MLL.ProbeFamM

open SourceStellar
open LocalisedStellar (indexTerm)
open SourceStellar.FreeTermLifts (HasVar Ground Subterm subterm_subst_of_hasVar)

variable {E E' Γ Δ : Ctx}

/-! ## Steps 1 and 2: constant maps with no cone -/

section NoCone

/-- The constant `(indexTerm γ)·b` is ground when `b` is. -/
theorem ground_indexDot {γ : Nat} {b : Term signature} (hb : Ground b) :
    Ground (dot (indexTerm γ) b) :=
  ground_dot (ground_indexTerm γ) hb

theorem ground_ll : Ground (dot (branchTerm .left) (branchTerm .left)) :=
  ground_dot (ground_branchTerm .left) (ground_branchTerm .left)

/-- **A map out of `Y₀` with ground terms** at every output: precomposition does not change its
terms. -/
theorem comp_term_of_ground {σ : Hom (single 0) Γ} (hσ : ∀ k, Ground (σ.term k)) {D : Ctx}
    (τ : Hom D (single 0)) (k : Fin Γ.len) : (σ.comp τ).term k = σ.term k :=
  inst_of_ground (hσ k) _

/-- **A map `Y₀ → Γ` with the terms `(indexTerm γ_k)·(b k)`**, for `b k` in `T({x})`. -/
def constMap (Γ : Ctx) (b : Fin Γ.len → Term signature) (hb : ∀ k, OneVar (b k)) :
    Hom (single 0) Γ where
  att _ := ⟨0, Nat.one_pos⟩
  term k := dot (indexTerm (Γ.sort k)) (b k)
  typed k := M_dot 0 (Γ.sort k) (hb k)

/-- **Precomposition does not change a constant map's terms**, when the `b k` are ground. -/
theorem constMap_comp_term (Γ : Ctx) (b : Fin Γ.len → Term signature) (hb : ∀ k, OneVar (b k))
    (hg : ∀ k, Ground (b k)) {D : Ctx} (τ : Hom D (single 0)) (k : Fin Γ.len) :
    ((constMap Γ b hb).comp τ).term k = dot (indexTerm (Γ.sort k)) (b k) :=
  inst_of_ground (ground_indexDot (hg k)) _

/-- **One of the two constants differs from `t`**: `(indexTerm γ)·l`, or `(indexTerm γ)·(l·l)`
if `t` is the former. -/
theorem exists_const_ne (t : Term signature) (γ : Nat) :
    ∃ b, (b = branchTerm .left ∨ b = dot (branchTerm .left) (branchTerm .left)) ∧
      t ≠ dot (indexTerm γ) b := by
  by_cases h : t = dot (indexTerm γ) (branchTerm .left)
  · refine ⟨_, .inr rfl, fun h' => ?_⟩
    rw [h] at h'
    exact dot_ne_branchTerm _ _ .left (dot_inj h').2.symm
  · exact ⟨_, .inl rfl, h⟩

/-- **The core of step 1**: if `t ∈ M(e, γ)` is not `x`, and `c = (indexTerm γ)·b` is a constant of
(M-a) other than `t`, then `t[w/x] = c` has no solution `w` in `M`. If `t` contains `x`, then `w`
would be a subterm of `l` or of `l·l`, against (M-b); if `t` is ground, then `t[w/x] = t ≠ c`. -/
theorem inst_ne_const {e γ d e' : Nat} {t w b : Term signature} (ht : M e γ t) (htX : t ≠ X)
    (hb : b = branchTerm .left ∨ b = dot (branchTerm .left) (branchTerm .left))
    (hne : t ≠ dot (indexTerm γ) b) (hw : M d e' w) : inst w t ≠ dot (indexTerm γ) b := by
  intro h
  rcases ht with ⟨-, hX⟩ | ⟨b', -, rfl⟩
  · exact htX hX
  · rw [inst_dot, inst_indexTerm] at h
    have h' := (dot_inj h).2
    by_cases hg : Ground b'
    · rw [inst_of_ground hg] at h'
      exact hne (by rw [h'])
    · obtain ⟨y, hy⟩ := Classical.not_forall.mp hg
      have hs := subterm_subst_of_hasVar (fun _ => w) (Classical.not_not.mp hy)
      change Subterm w (inst w b') at hs
      rw [h'] at hs
      rcases hb with rfl | rfl
      · exact hw.ne_l_ll.1 (subterm_branchTerm hs)
      · rcases subterm_ll hs with h1 | h1
        · exact hw.ne_l_ll.2 h1
        · exact hw.ne_l_ll.1 h1

/-- **F3.4, step 1** (agent F): if an output `t_{k₀}` of `p` is not `x`, a constant map
`σ : Y₀ → Γ` admits no cone over `p` and `σ`, from any stage. -/
theorem no_cone_of_term_ne_X (p : Hom E Γ) {k₀ : Fin Γ.len} (hk₀ : p.term k₀ ≠ X) :
    ∃ σ : Hom (single 0) Γ, ∀ D, Cone p σ D → False := by
  classical
  obtain ⟨b₀, hb₀, hne⟩ := exists_const_ne (p.term k₀) (Γ.sort k₀)
  have hb₀' : OneVar b₀ ∧ Ground b₀ := by
    rcases hb₀ with rfl | rfl
    · exact ⟨oneVar_branchTerm _, ground_branchTerm _⟩
    · exact ⟨oneVar_dot (oneVar_branchTerm _) (oneVar_branchTerm _), ground_ll⟩
  let b : Fin Γ.len → Term signature := fun k => if k = k₀ then b₀ else branchTerm .left
  have hb : ∀ k, OneVar (b k) ∧ Ground (b k) := fun k => by
    by_cases h : k = k₀
    · simp only [b, ite_eq_left h]
      exact hb₀'
    · simp only [b, ite_eq_right h]
      exact ⟨oneVar_branchTerm _, ground_branchTerm _⟩
  refine ⟨constMap Γ b fun k => (hb k).1, fun D d => ?_⟩
  have h : inst (d.fst.term (p.att k₀)) (p.term k₀) = dot (indexTerm (Γ.sort k₀)) (b k₀) :=
    (congrArg (fun f : Hom D Γ => f.term k₀) d.comm).trans
      (constMap_comp_term Γ b _ (fun k => (hb k).2) d.snd k₀)
  have hbk : b k₀ = b₀ := ite_eq_left rfl
  rw [hbk] at h
  exact inst_ne_const (p.typed k₀) hk₀ hb₀ hne (d.fst.typed (p.att k₀)) h

/-- **F3.4, step 2** (agent F): if every output of `p` is `x` and two outputs come from one
component, the map `σ : Y₀ → Γ` with the two distinct constants of (M-a) at them admits no cone. -/
theorem no_cone_of_not_injective (p : Hom E Γ) (hX : ∀ k, p.term k = X) {k₁ k₂ : Fin Γ.len}
    (hne : k₁ ≠ k₂) (heq : p.att k₁ = p.att k₂) :
    ∃ σ : Hom (single 0) Γ, ∀ D, Cone p σ D → False := by
  classical
  let b : Fin Γ.len → Term signature := fun k =>
    if k = k₁ then branchTerm .left else dot (branchTerm .left) (branchTerm .left)
  have hb : ∀ k, OneVar (b k) ∧ Ground (b k) := fun k => by
    by_cases h : k = k₁
    · simp only [b, ite_eq_left h]
      exact ⟨oneVar_branchTerm _, ground_branchTerm _⟩
    · simp only [b, ite_eq_right h]
      exact ⟨oneVar_dot (oneVar_branchTerm _) (oneVar_branchTerm _), ground_ll⟩
  refine ⟨constMap Γ b fun k => (hb k).1, fun D d => ?_⟩
  have hk : ∀ k, d.fst.term (p.att k) = dot (indexTerm (Γ.sort k)) (b k) := fun k => by
    have h := (congrArg (fun f : Hom D Γ => f.term k) d.comm).trans
      (constMap_comp_term Γ b _ (fun k => (hb k).2) d.snd k)
    simp only [Hom.comp_term, hX, inst_X] at h
    exact h
  have h₂ := hk k₂
  rw [← heq, hk k₁] at h₂
  have h := (dot_inj h₂).2
  change b k₁ = b k₂ at h
  simp only [b, ite_eq_left rfl, ite_eq_right (Ne.symm hne)] at h
  exact dot_ne_branchTerm _ _ .left h.symm

/-- **A carrable map has injective attachments and the term `x` everywhere** (agent E's Theorem S,
`⇒`), when the stage `Y₀` is an object. -/
theorem Carrable.injective_and_X {Ob : Ctx → Prop} (hY : Ob (single 0)) {p : Hom E Γ}
    (hp : Carrable Ob p) : Function.Injective p.att ∧ ∀ k, p.term k = X := by
  have hX : ∀ k, p.term k = X := fun k => Classical.byContradiction fun hk => by
    obtain ⟨σ, hσ⟩ := no_cone_of_term_ne_X p hk
    obtain ⟨P, -, c, -⟩ := hp _ hY σ
    exact hσ P c
  refine ⟨fun k₁ k₂ heq => Classical.byContradiction fun hne => ?_, hX⟩
  obtain ⟨σ, hσ⟩ := no_cone_of_not_injective p hX hne heq
  obtain ⟨P, -, c, -⟩ := hp _ hY σ
  exact hσ P c

end NoCone

/-! ## Step 3, and the converse -/

section Projections

/-- **F3.4, step 3**: a map with injective attachments and the term `x` everywhere is `π₁` after
an isomorphism, onto `Γ ⅋ B` with `B` the unused components of its source. -/
theorem exists_projection_of_injective {p : Hom E Γ} (hX : ∀ k, p.term k = X)
    (hi : Function.Injective p.att) :
    ∃ θ : Hom E (Γ.append (E.unused p.att)), θ.IsIso ∧ (fst Γ _).comp θ = p := by
  have hsort : ∀ k, E.sort (p.att k) = Γ.sort k := fun k => by
    have := p.typed k
    rw [hX k] at this
    exact M_X_iff.mp this
  let θ : Hom E (Γ.append (E.unused p.att)) :=
    { att := withUnused p.att
      term := fun _ => X
      typed := fun i => M_X_iff.mpr (by
        induction i using Fin.addCases with
        | left k =>
            simp only [withUnused, Fin.addCases_left]
            exact hsort k
        | right j =>
            simp only [withUnused, Fin.addCases_right]) }
  refine ⟨θ, Hom.isIso_of_bijective θ (fun _ => rfl) (withUnused_injective hi)
    (withUnused_surjective _), Hom.ext ?_ (funext fun k => (hX k).symm)⟩
  funext k
  exact Fin.addCases_left (motive := fun _ => Fin E.len) k

/-- **`π₁ : Γ ⅋ B → Γ` is an isomorphism when `B` is empty.** -/
theorem fst_isIso_of_len_zero (Γ B : Ctx) (h : B.len = 0) : (fst Γ B).IsIso := by
  refine Hom.isIso_of_bijective _ (fun _ => rfl) (fun a b hab => Fin.ext ?_) (fun j => ?_)
  · have := congrArg Fin.val hab
    simpa [fst] using this
  · have hj : j.val < Γ.len := by
      have := j.isLt
      simp only [Ctx.append, h, Nat.add_zero] at this
      exact this
    exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩

/-- **The pullback cone of a projection**: along `σ : Δ → Γ`, the square with apex `Δ ⅋ B` and legs
`σ ⅋ B` and `π₁`. -/
def fstCone (σ : Hom Δ Γ) (B : Ctx) : Cone (fst Γ B) σ (Δ.append B) where
  fst := σ.parId B
  snd := fst Δ B
  comm := Hom.ext (funext fun k => by simp [Hom.parId, fst])
    (funext fun k => by simp [Hom.parId, fst, (σ.typed k).oneVar.inst_X])

/-- **The pullback of a projection** (agent K's Theorem F, agent E's Theorem S `⇐`): `fstCone` is a
pullback cone, for every class of stages. -/
theorem fstCone_isPullback (Ob : Ctx → Prop) (σ : Hom Δ Γ) (B : Ctx) :
    (fstCone σ B).IsPullback Ob := by
  intro D _ d
  have hatt : ∀ k, d.fst.att (Fin.castAdd B.len k) = d.snd.att (σ.att k) := fun k =>
    congrArg (fun f : Hom D Γ => f.att k) d.comm
  have hterm : ∀ k, d.fst.term (Fin.castAdd B.len k) = inst (d.snd.term (σ.att k)) (σ.term k) :=
    fun k => congrArg (fun f : Hom D Γ => f.term k) d.comm
  let m : Hom D (Δ.append B) :=
    { att := Fin.addCases d.snd.att fun j => d.fst.att (Fin.natAdd Γ.len j)
      term := Fin.addCases d.snd.term fun j => d.fst.term (Fin.natAdd Γ.len j)
      typed := fun i => by
        induction i using Fin.addCases with
        | left a =>
            simp only [Fin.addCases_left]
            exact d.snd.typed a
        | right j =>
            simp only [Fin.addCases_right]
            have h := d.fst.typed (Fin.natAdd Γ.len j)
            rw [Ctx.append_sort_natAdd] at h
            exact h }
  refine ⟨m, ⟨?_, ?_⟩, fun m' h₁ h₂ => ?_⟩
  · refine Hom.ext (funext_addCases (fun k => ?_) (fun j => ?_))
      (funext_addCases (fun k => ?_) (fun j => ?_))
    · simp only [Hom.comp_att, fstCone, Hom.parId, Fin.addCases_left, m]
      exact (hatt k).symm
    · simp only [Hom.comp_att, fstCone, Hom.parId, Fin.addCases_right, m]
    · simp only [Hom.comp_term, fstCone, Hom.parId, Fin.addCases_left, m]
      exact (hterm k).symm
    · simp only [Hom.comp_term, fstCone, Hom.parId, Fin.addCases_right, m, inst_X]
  · refine Hom.ext (funext fun a => ?_) (funext fun a => ?_)
    · simp only [Hom.comp_att, fstCone, fst, Fin.addCases_left, m]
    · simp only [Hom.comp_term, fstCone, fst, Fin.addCases_left, m, inst_X]
  · have e₁ : ∀ j, m'.att (Fin.natAdd Δ.len j) = d.fst.att (Fin.natAdd Γ.len j) := fun j => by
      have := congrArg (fun f : Hom D (Γ.append B) => f.att (Fin.natAdd Γ.len j)) h₁
      simpa [fstCone, Hom.parId] using this
    have e₂ : ∀ j, m'.term (Fin.natAdd Δ.len j) = d.fst.term (Fin.natAdd Γ.len j) := fun j => by
      have := congrArg (fun f : Hom D (Γ.append B) => f.term (Fin.natAdd Γ.len j)) h₁
      simpa [fstCone, Hom.parId] using this
    have e₃ : ∀ a, m'.att (Fin.castAdd B.len a) = d.snd.att a := fun a =>
      congrArg (fun f : Hom D Δ => f.att a) h₂
    have e₄ : ∀ a, m'.term (Fin.castAdd B.len a) = d.snd.term a := fun a =>
      congrArg (fun f : Hom D Δ => f.term a) h₂
    refine Hom.ext (funext_addCases (fun a => ?_) (fun j => ?_))
      (funext_addCases (fun a => ?_) (fun j => ?_))
    · simp only [m, Fin.addCases_left]
      exact e₃ a
    · simp only [m, Fin.addCases_right]
      exact e₁ j
    · simp only [m, Fin.addCases_left]
      exact e₄ a
    · simp only [m, Fin.addCases_right]
      exact e₂ j

/-- **Product projections are carrable**, when the stages are closed under `⅋`. -/
theorem carrable_fst {Ob : Ctx → Prop} (hOb : ∀ Δ B, Ob Δ → Ob (Δ.append B)) (Γ B : Ctx) :
    Carrable Ob (fst Γ B) :=
  fun Δ hΔ σ => ⟨Δ.append B, hOb Δ B hΔ, fstCone σ B, fstCone_isPullback Ob σ B⟩

/-- **Isomorphisms are carrable**: the pullback along `σ` is `Δ`. -/
theorem carrable_of_isIso (Ob : Ctx → Prop) {p : Hom E Γ} (hp : p.IsIso) : Carrable Ob p := by
  obtain ⟨q, hpq, hqp⟩ := hp
  intro Δ hΔ σ
  refine ⟨Δ, hΔ, ⟨q.comp σ, Hom.id Δ, ?_⟩, fun D _ d => ⟨d.snd, ⟨?_, Hom.id_comp _⟩,
    fun m' _ h₂ => by rw [← h₂, Hom.id_comp]⟩⟩
  · rw [← Hom.comp_assoc, hpq, Hom.id_comp, Hom.comp_id]
  · rw [Hom.comp_assoc, ← d.comm, ← Hom.comp_assoc, hqp, Hom.id_comp]

/-- **Carrability is invariant under an isomorphism of the source.** -/
theorem Carrable.comp_isIso {Ob : Ctx → Prop} {p : Hom E Γ} (hp : Carrable Ob p) {θ : Hom E' E}
    (hθ : θ.IsIso) : Carrable Ob (p.comp θ) := by
  obtain ⟨θ', hθθ', hθ'θ⟩ := hθ
  intro Δ hΔ σ
  obtain ⟨P, hP, c, hc⟩ := hp Δ hΔ σ
  have hcomm : (p.comp θ).comp (θ'.comp c.fst) = σ.comp c.snd := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc θ, hθθ', Hom.id_comp, c.comm]
  refine ⟨P, hP, ⟨θ'.comp c.fst, c.snd, hcomm⟩, fun D hD d => ?_⟩
  obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ :=
    hc D hD ⟨θ.comp d.fst, d.snd, by rw [← Hom.comp_assoc]; exact d.comm⟩
  have hm₁' : c.fst.comp m = θ.comp d.fst := hm₁
  refine ⟨m, ⟨?_, hm₂⟩, fun m' h₁ h₂ => hu m' ?_ h₂⟩
  · change (θ'.comp c.fst).comp m = d.fst
    rw [Hom.comp_assoc, hm₁', ← Hom.comp_assoc, hθ'θ, Hom.id_comp]
  · change (θ'.comp c.fst).comp m' = d.fst at h₁
    show c.fst.comp m' = θ.comp d.fst
    rw [← h₁, ← Hom.comp_assoc, ← Hom.comp_assoc, hθθ', Hom.id_comp]

end Projections

/-! ## F3.4 -/

section F34

/-- **Agent E's Theorem S, concretely**: when `Y₀` is a stage and the stages are closed under `⅋`,
`p = (φ, t)` is carrable exactly when `φ` is injective and every `t_k` is `x`. -/
theorem carrable_iff_injective_X {Ob : Ctx → Prop} (hY : Ob (single 0))
    (hOb : ∀ Δ B, Ob Δ → Ob (Δ.append B)) (p : Hom E Γ) :
    Carrable Ob p ↔ Function.Injective p.att ∧ ∀ k, p.term k = X := by
  refine ⟨Carrable.injective_and_X hY, fun ⟨hi, hX⟩ => ?_⟩
  obtain ⟨θ, hθ, hp⟩ := exists_projection_of_injective hX hi
  rw [← hp]
  exact (carrable_fst hOb Γ _).comp_isIso hθ

theorem obC_append {Δ : Ctx} (B : Ctx) (h : ObC Δ) : ObC (Δ.append B) :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

/-- **F3.4 in `Fam_×(M)`** (agent F): `p` has a pullback along every `σ` exactly when `p` is
isomorphic over `Γ` to a product projection `π₁ : Γ ⅋ B → Γ`, with `B` an object, or is an
isomorphism. -/
theorem carrable_iff_projection (p : Hom E Γ) :
    Carrable ObC p ↔
      (∃ B, ObC B ∧ ∃ θ : Hom E (Γ.append B), θ.IsIso ∧ (fst Γ B).comp θ = p) ∨ p.IsIso := by
  constructor
  · intro hp
    obtain ⟨hi, hX⟩ := Carrable.injective_and_X (Ob := ObC) Nat.one_pos hp
    obtain ⟨θ, hθ, hpθ⟩ := exists_projection_of_injective hX hi
    by_cases hB : 0 < (E.unused p.att).len
    · exact .inl ⟨_, hB, θ, hθ, hpθ⟩
    · refine .inr ?_
      rw [← hpθ]
      exact (fst_isIso_of_len_zero Γ _ (Nat.eq_zero_of_not_pos hB)).comp hθ
  · rintro (⟨B, -, θ, hθ, rfl⟩ | hp)
    · exact (carrable_fst (fun _ B h => obC_append B h) Γ B).comp_isIso hθ
    · exact carrable_of_isIso ObC hp

/-- **F3.4 in `C⁺`**: with the empty family as the terminal object, the same characterisation; the
empty `B` gives the isomorphisms. -/
theorem carrablePlus_iff_projection (p : Hom E Γ) :
    Carrable ObCPlus p ↔
      (∃ B, ∃ θ : Hom E (Γ.append B), θ.IsIso ∧ (fst Γ B).comp θ = p) ∨ p.IsIso := by
  constructor
  · intro hp
    obtain ⟨hi, hX⟩ := Carrable.injective_and_X (Ob := ObCPlus) trivial hp
    exact .inl ⟨_, exists_projection_of_injective hX hi⟩
  · rintro (⟨B, θ, hθ, rfl⟩ | hp)
    · exact (carrable_fst (fun _ _ _ => trivial) Γ B).comp_isIso hθ
    · exact carrable_of_isIso ObCPlus hp

end F34

/-! ## Slices -/

section Slices

variable {B₀ : Ctx}

/-- **A cone in the slice over `B₀`**, from the stage `(D, d)`, over `p : (E, γ ∘ p) → (Γ, γ)` and
`σ : (Δ, γ ∘ σ) → (Γ, γ)`: a cone whose first leg is a map over `B₀`. Its second leg then is one
too (`SliceCone.over_snd`). -/
structure SliceCone (γ : Hom Γ B₀) (p : Hom E Γ) (σ : Hom Δ Γ) (D : Ctx) (d : Hom D B₀)
    extends Cone p σ D where
  over : (γ.comp p).comp fst = d

theorem SliceCone.over_snd {γ : Hom Γ B₀} {p : Hom E Γ} {σ : Hom Δ Γ} {D : Ctx} {d : Hom D B₀}
    (c : SliceCone γ p σ D d) : (γ.comp σ).comp c.snd = d :=
  (show (γ.comp σ).comp c.snd = (γ.comp p).comp c.fst by
    rw [Hom.comp_assoc, Hom.comp_assoc, c.comm]).trans c.over

/-- **A pullback cone in the slice**: every slice cone from an object over `B₀` factors through it
by a unique map over `B₀`. -/
def SliceCone.IsPullback (Ob : Ctx → Prop) {γ : Hom Γ B₀} {p : Hom E Γ} {σ : Hom Δ Γ} {P : Ctx}
    {π : Hom P B₀} (c : SliceCone γ p σ P π) : Prop :=
  ∀ D, Ob D → ∀ (d : Hom D B₀) (e : SliceCone γ p σ D d), ∃ m : Hom D P,
    (π.comp m = d ∧ c.fst.comp m = e.fst ∧ c.snd.comp m = e.snd) ∧
    ∀ m' : Hom D P, π.comp m' = d → c.fst.comp m' = e.fst → c.snd.comp m' = e.snd → m' = m

/-- **`p` has a pullback along `σ` in the slice over `B₀`.** -/
def HasSlicePullback (Ob : Ctx → Prop) (γ : Hom Γ B₀) (p : Hom E Γ) (σ : Hom Δ Γ) : Prop :=
  ∃ P, Ob P ∧ ∃ (π : Hom P B₀) (c : SliceCone γ p σ P π), c.IsPullback Ob

/-- **`p : (E, γ ∘ p) → (Γ, γ)` is carrable in the slice over `B₀`**: it has a pullback along
every map `σ : (Δ, γ ∘ σ) → (Γ, γ)`. -/
def SliceCarrable (Ob : Ctx → Prop) (γ : Hom Γ B₀) (p : Hom E Γ) : Prop :=
  ∀ Δ, Ob Δ → ∀ σ : Hom Δ Γ, HasSlicePullback Ob γ p σ

/-- **Pullbacks in a slice are the pullbacks in `Fam_×(M)`** (agent F: "cones in C/B₀ are the
cones in C"). -/
theorem hasSlicePullback_iff (Ob : Ctx → Prop) (γ : Hom Γ B₀) (p : Hom E Γ) (σ : Hom Δ Γ) :
    HasSlicePullback Ob γ p σ ↔ HasPullback Ob p σ := by
  constructor
  · rintro ⟨P, hP, π, c, hc⟩
    refine ⟨P, hP, c.toCone, fun D hD e => ?_⟩
    obtain ⟨m, ⟨-, hm₁, hm₂⟩, hu⟩ := hc D hD _ ⟨e, rfl⟩
    refine ⟨m, ⟨hm₁, hm₂⟩, fun m' h₁ h₂ => hu m' ?_ h₁ h₂⟩
    rw [← c.over, Hom.comp_assoc]
    exact congrArg (fun f => (γ.comp p).comp f) h₁
  · rintro ⟨P, hP, c, hc⟩
    refine ⟨P, hP, (γ.comp p).comp c.fst, ⟨c, rfl⟩, fun D hD d e => ?_⟩
    obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := hc D hD e.toCone
    refine ⟨m, ⟨?_, hm₁, hm₂⟩, fun m' _ h₁ h₂ => hu m' h₁ h₂⟩
    rw [Hom.comp_assoc]
    change (γ.comp p).comp (c.fst.comp m) = d
    rw [hm₁]
    exact e.over

/-- **Carrability in a slice is carrability in `Fam_×(M)`.** -/
theorem sliceCarrable_iff (Ob : Ctx → Prop) (γ : Hom Γ B₀) (p : Hom E Γ) :
    SliceCarrable Ob γ p ↔ Carrable Ob p :=
  ⟨fun h Δ hΔ σ => (hasSlicePullback_iff Ob γ p σ).mp (h Δ hΔ σ),
    fun h Δ hΔ σ => (hasSlicePullback_iff Ob γ p σ).mpr (h Δ hΔ σ)⟩

/-- **F3.4 in every slice** over an object `B₀`: the carrable maps over `(Γ, γ)` are those of
`Fam_×(M)`, the projections up to isomorphism and the isomorphisms. The isomorphism `θ` and its
inverse are maps over `B₀` automatically. -/
theorem sliceCarrable_iff_projection (γ : Hom Γ B₀) (p : Hom E Γ) :
    SliceCarrable ObC γ p ↔
      (∃ B, ObC B ∧ ∃ θ : Hom E (Γ.append B), θ.IsIso ∧ (fst Γ B).comp θ = p) ∨ p.IsIso :=
  (sliceCarrable_iff ObC γ p).trans (carrable_iff_projection p)

end Slices

end TranscendentalSyntax.MLL.ProbeFamM
