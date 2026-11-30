import Experiments.LocalisedStellar.TermCategoryData

/-!
# R00's term category Fam_×(M): the carrable maps (F3.4)

**F3.4** (agent F; agent E's Theorem S is its concrete form). A map `p : E → Γ` of Fam_×(M)
(`LocalisedStellar.TermCategory`) has a pullback along every arrow into `Γ` from a stage exactly
when it is isomorphic over `Γ` to a product projection `fst Γ B : Γ ⅋ B → Γ`, or is an isomorphism.
The pullbacks are `TermCategory`'s, relative to a class of stages (`Carrable Ob p`).

**The headlines**, in the namespace `TranscendentalSyntax.MLL.TermCategory`, each with its exact
hypotheses (beyond the families and arrows it names):
- `carrable_iff_projection p`, in Fam_×(M), with the nonempty families as stages: `Carrable ObC p`
  exactly when `∃ B, ObC B ∧ ∃ θ : Hom E (Γ.append B), θ.IsIso ∧ (fst Γ B).comp θ = p`, or
  `p.IsIso`. No hypothesis.
- `carrablePlus_iff_projection p`, in C⁺, with every family as a stage: `Carrable ObCPlus p` exactly
  when `∃ B θ, θ.IsIso ∧ (fst Γ B).comp θ = p`, or `p.IsIso`; the empty `B` gives the
  isomorphisms. No hypothesis.
- `sliceCarrable_iff_projection γ p`, in the slice over `B₀`, for `γ : Hom Γ B₀`:
  `SliceCarrable ObC γ p` exactly when the right-hand side of `carrable_iff_projection` holds. No
  hypothesis.
- `carrable_iff_injective_X hY hOb p` (agent E's Theorem S, concretely), for any class `Ob` of
  stages with `hY : Ob (single 0)` and `hOb : ∀ Δ B, Ob Δ → Ob (Δ.append B)`: `Carrable Ob p`
  exactly when `p.att` is injective and every `p.term k` is `x`.

**The proof** (agent F's, re-derived; agent E's Theorem S has the same steps).
- Step 1 (`no_cone_of_term_ne_X`): if `p.term k₀ ≠ x`, a constant map `σ : Y₀ → Γ` (`constMap`),
  with `(indexTerm γ_{k₀})·l` at `k₀`, or `(indexTerm γ_{k₀})·(l·l)` if `p.term k₀` is the former
  (`exists_const_ne`), admits no cone over `p` and `σ`, from any stage. A cone would need `w ∈ M`
  with `inst w (p.term k₀)` that constant: if `p.term k₀` contains `x`, then `w` is a subterm of `l`
  or of `l·l`, against (M-b); if it is ground, it differs from the constant (`inst_ne_const`). The
  step uses that precomposition does not change the terms of such a constant map
  (`constMap_comp_term`); `comp_term_of_ground` states it for every map out of `Y₀` with ground
  terms, the behaviour that F3.7 and F3.8 rest on.
- Step 2 (`no_cone_of_not_injective`): if every output is `x` and two outputs come from one
  component, the two distinct constants of (M-a) at them admit no cone. So a carrable map, when
  `Y₀` is a stage, has injective attachments and the term `x` everywhere
  (`Carrable.injective_and_X`).
- Step 3 (`exists_projection_of_injective`): such a map is `fst Γ _` after an isomorphism onto
  `Γ ⅋ E.unused p.att`, a permutation of components (`withUnused`), which is an isomorphism by
  `Hom.isIso_of_bijective`; when nothing is unused, `fst` itself is one (`fst_isIso_of_len_zero`).
- Conversely: the pullback of `fst Γ B` along `σ` is `Δ ⅋ B` (`fstCone`, with `fstCone_isPullback`
  for every class of stages), so projections are carrable when the stages are closed under `⅋`
  (`carrable_fst`); isomorphisms are carrable (`carrable_of_isIso`); and carrability is invariant
  under an isomorphism of the source (`Carrable.comp_isIso`). From #468's S2 on, these two are
  `LocalisedStellar.CategoryData`'s, read in `TermCategoryBridge.termCat`.
- Slices: a cone in the slice over `B₀` (`SliceCone`) is a cone whose first leg lies over `B₀`; its
  second leg then does too (`SliceCone.over_snd`). Pullbacks in a slice are the pullbacks of
  Fam_×(M) (`hasSlicePullback_iff`), and so is carrability (`sliceCarrable_iff`). From #468's S3
  on, these three are `LocalisedStellar.CategoryData`'s slice lemmas, read in
  `TermCategoryBridge.termCat`, through the repacking of TermCategory's slice notions
  (`TermCategoryBridge.termHasSlicePullback_iff`).
- Steps 1 and 2 show more than the absence of a pullback: no cone exists at all, from any stage.

**The hypotheses**, exactly. Beyond the families, arrows, terms and classes of stages that each
statement names, the theorems assume:
- `comp_term_of_ground`: `∀ k, Term.Ground (σ.term k)`, for `σ : Hom (single 0) Γ`;
- `constMap_comp_term`: `∀ k, OneVar (b k)` (also the definition `constMap`'s) and
  `∀ k, Term.Ground (b k)`;
- `inst_ne_const`: `M e γ t`, `t ≠ X`, `b = l ∨ b = l·l`, `t ≠ dot (indexTerm γ) b` and `M d e' w`;
- `no_cone_of_term_ne_X`: `p.term k₀ ≠ X`; `no_cone_of_not_injective`: `∀ k, p.term k = X`,
  `k₁ ≠ k₂` and `p.att k₁ = p.att k₂`;
- `Carrable.injective_and_X`: `Ob (single 0)` and `Carrable Ob p`;
- `exists_projection_of_injective`: `∀ k, p.term k = X`, and `p.att` injective;
- `fst_isIso_of_len_zero`: `B.len = 0`;
- `carrable_fst`: `∀ Δ B, Ob Δ → Ob (Δ.append B)`; `carrable_of_isIso`: `p.IsIso`;
  `Carrable.comp_isIso`: `Carrable Ob p` and `θ.IsIso`;
- `carrable_iff_injective_X`: `Ob (single 0)` and `∀ Δ B, Ob Δ → Ob (Δ.append B)`;
- `obC_append`: `ObC Δ`;
- the others, the three other headlines among them: nothing.

No `hMGU`.

**Source contract.** As `LocalisedStellar.TermCategory`'s: terms, families and arrows only, with no
constellation, no execution and no `hMGU`; Fam_×(M) is the term level of the localised stellar
model's regime R00 ((V0) in #58, C3), and the bridge, `LocalisedStellar.TermCategoryBridge` (E12),
carries F3.4 to R00's `C` through K3. An experimental alternative (role X), not ES2022 as printed;
(c) stays the established reconstruction. R00 is one of the regimes investigated (R00, R10, R01 and
R11; `docs/phase-report-foundational.md`, §2.4); nothing here claims that R00 is the correct
interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus without
qualification.

**What is not claimed.**
- F3.4 in R00's `C`: that is `LocalisedStellar.TermCategoryBridge`'s (E12), through K3.
- Pullbacks among all objects: the stages are a class `Ob`, which each headline fixes (`ObC`,
  `ObCPlus`), or which contains `Y₀` and is closed under `⅋`.
- More carrable maps in a slice: `sliceCarrable_iff_projection` says that a slice has exactly those
  of Fam_×(M).
- Agent E's Theorem P, on when a given pullback exists, through most general unifiers: not
  formalised.
- Closure of the carrable maps under composition and pullback: not stated.
- A result of the sources: this is new mathematics from #58's research.

**The public surface** (review 33): all 29 declarations, the 28 that the promotion's map keeps and
the one that #468's S3 adds; none is private. With the fields of the structure `SliceCone`
(`toCone`, `over`):
- the four headlines above;
- the definitions: `constMap`, `fstCone`, `SliceCone`, `SliceCone.IsPullback`, `HasSlicePullback`
  and `SliceCarrable`;
- the steps: `ground_ll`, `comp_term_of_ground`, `constMap_comp_term`, `exists_const_ne`,
  `inst_ne_const`, `no_cone_of_term_ne_X`, `no_cone_of_not_injective`, `Carrable.injective_and_X`,
  `exists_projection_of_injective`, `fst_isIso_of_len_zero`, `fstCone_isPullback`, `carrable_fst`,
  `carrable_of_isIso`, `Carrable.comp_isIso`, `obC_append`, `SliceCone.over_snd`,
  `hasSlicePullback_iff` and `sliceCarrable_iff`;
- the bridge of the slice notions, from #468's S3 on: `TermCategoryBridge.termHasSlicePullback_iff`,
  in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, as TermCategory's other bridges
  are (`LocalisedStellar.TermCategoryData`).

`comp_term_of_ground` and `SliceCone.over_snd` are kept by the promotion's re-audit of the public
API: the behaviour that F3.7 and F3.8 rest on, and the commutation over the base of `SliceCone`.

**Its place.** An experimental alternative (role X), in `Experiments`, beside the term category it
is about. The formal empty object and F3.6–F3.8 are in `LocalisedStellar.TermCategoryZero`.

**The records** (#58). F3.4 is agent F's, by hand, with agent E's Theorem S
(issuecomment-7225925637, §1; issuecomment-7225524588, §1). Agent L4 proved both in Lean, on
`research/c3-free-term-lifts` at 34de672 (issuecomment-7227228119). Review 32
(issuecomment-7235747978) decided to promote them; agent PP's package (issuecomment-7236523004),
review 33 (issuecomment-7236752909) and PP's addendum (issuecomment-7237456343) set their names,
contract and public surface.

**Changes from the research proofs.** The source is the probe `Probe/FamMCarrable.lean` of branch
`research/c3-r00-products` at 408998d (blob 4d83ec9, unchanged since its one commit, e1ef7c2 on
`research/c3-free-term-lifts`). Of its 29 declarations, 28 are here, with statements and proofs
unchanged but for the following.
- *The namespace* is `MLL.TermCategory`, for the probe's `MLL.ProbeFamM`. No other name changes.
- *One duplicate is dropped.* A comparison of type hashes with the main branch found that the
  probe's `ground_indexDot` (`(indexTerm γ)·b` is ground when `b` is) is stated by the model's
  `LocalisedStellar.ground_dot_indexTerm` (`LocalisedStellar.TestFrames`), whose index `i` is
  explicit where the probe's `γ` is implicit. Its two uses, in `constMap_comp_term` here and in
  `encode_not_injective` (`LocalisedStellar.TermCategoryZero`), take the model's lemma.
- *G2's vocabulary*, as in `LocalisedStellar.TermCategory`: `Term.Ground` for the probe's
  `FreeTermLifts.Ground` in three statements, `ground_ll`, `comp_term_of_ground` and
  `constMap_comp_term`, and in one proof, `inst_ne_const`'s, through
  `Term.ground_iff_forall_not_hasVar`.
- *Docstrings.* The module header is new.

**Changes in #468's S2** (the plan of #468's section 2, issuecomment-7278319056, S2, approved with
its constraints in issuecomment-7285254931). No statement or name changes.
- *Two wrappers.* `carrable_of_isIso` and `Carrable.comp_isIso` are
  `CategoryData.carrable_of_isIso` and `CategoryData.Carrable.comp_iso`
  (`LocalisedStellar.CarrableTransfer`), read in `TermCategoryBridge.termCat` through
  `TermCategoryBridge.termCarrable_iff` (`LocalisedStellar.TermCategoryData`), with their
  statements unchanged; their own proofs here are deleted. Their axioms are unchanged, `propext`
  and `Quot.sound`, which `termCat` and `termCarrable_iff` use: `CategoryData.carrable_of_isIso`
  uses none, and so does `CategoryData.Carrable.comp_iso`, which S2 proves without choice so that
  this wrapper gains no axiom (`LocalisedStellar.CarrableTransfer`'s header).
- *The import* is `LocalisedStellar.TermCategoryData`, for `LocalisedStellar.TermCategory`, which
  it imports: `termCat` and `termCarrable_iff` are that module's, and so is TermCategory's
  `Hom.IsIso.comp` from S2 on, which `carrable_iff_projection` uses. The proof of
  `carrable_iff_projection` is unchanged.
- *Docstrings*: the two wrappers' say what they read, and the paragraph on the converse of F3.4
  says it too.

**Changes in #468's S3** (the plan of #468's section 2, issuecomment-7278319056, S3, approved with
its constraints in issuecomment-7285254931). One lemma is new; no other statement and no name
changes, and the import is unchanged.
- *The repacking*, new: `TermCategoryBridge.termHasSlicePullback_iff`, TermCategory's
  `HasSlicePullback` is `CategoryData.HasSlicePullback` in `TermCategoryBridge.termCat`, the slice
  cones repacked field for field, as `TermCategoryBridge.termHasPullback_iff` repacks the cones. It
  is here, beside the slice notions it repacks, in the namespace of TermCategory's other bridges.
- *Three wrappers.* `SliceCone.over_snd`, `hasSlicePullback_iff` and `sliceCarrable_iff` are
  `CategoryData.SliceCone.over_snd`, `CategoryData.hasSlicePullback_iff` and
  `CategoryData.sliceCarrable_iff` (`LocalisedStellar.CarrableTransfer`, new in S3), read in
  `termCat`: the first on the slice cone repacked, the other two through
  `termHasSlicePullback_iff`, with `TermCategoryBridge.termHasPullback_iff` and `termCarrable_iff`.
  Their statements are unchanged, and their own proofs here are deleted. Their axioms are
  unchanged, `propext` and `Quot.sound`, which `termCat` uses; the generic lemmas use none.
- *Unchanged*: TermCategory's slice notions, `SliceCone`, `SliceCone.IsPullback`,
  `HasSlicePullback` and `SliceCarrable`, which stay its own, as views of the generic ones, and
  `sliceCarrable_iff_projection`.
- *Docstrings*: the three wrappers' say what they read (`SliceCone.over_snd` had none), and so does
  the paragraph on slices.

**Imports.** `LocalisedStellar.TermCategoryData`, from #468's S2 on, for
`TermCategoryBridge.termCat`, `termHasPullback_iff`, `termCarrable_iff` and `Hom.IsIso.comp`; it
imports `LocalisedStellar.TermCategory`, which this module imported until then, as the probe
imported `Probe.FamM`, and `LocalisedStellar.CarrableTransfer`, which owns
`CategoryData.carrable_of_isIso` and `CategoryData.Carrable.comp_iso`, and, from #468's S3 on,
`CategoryData.SliceCone`, `HasSlicePullback`, `SliceCone.over_snd`, `hasSlicePullback_iff` and
`sliceCarrable_iff`. Everything else that the proofs use is in TermCategory's import closure:
`FreeTermLifts.Subterm` and `FreeTermLifts.subterm_subst_of_hasVar`, `Term.Ground` and
`Term.ground_iff_forall_not_hasVar`, `LocalisedStellar.indexTerm` and
`LocalisedStellar.ground_dot_indexTerm`, and the vehicle terms.
-/

namespace TranscendentalSyntax.MLL.TermCategory

open SourceStellar
open LocalisedStellar (indexTerm ground_dot_indexTerm)
open SourceStellar.FreeTermLifts (Subterm subterm_subst_of_hasVar)

variable {E E' Γ Δ : Ctx}

/-! ## Steps 1 and 2: constant maps with no cone -/

section NoCone

theorem ground_ll : Term.Ground (dot (branchTerm .left) (branchTerm .left)) :=
  ground_dot (ground_branchTerm .left) (ground_branchTerm .left)

/-- **A map out of `Y₀` with ground terms** at every output: precomposition does not change its
terms. -/
theorem comp_term_of_ground {σ : Hom (single 0) Γ} (hσ : ∀ k, Term.Ground (σ.term k)) {D : Ctx}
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
    (hg : ∀ k, Term.Ground (b k)) {D : Ctx} (τ : Hom D (single 0)) (k : Fin Γ.len) :
    ((constMap Γ b hb).comp τ).term k = dot (indexTerm (Γ.sort k)) (b k) :=
  inst_of_ground (ground_dot_indexTerm _ (hg k)) _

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
    by_cases hg : Term.Ground b'
    · rw [inst_of_ground hg] at h'
      exact hne (by rw [h'])
    · rw [Term.ground_iff_forall_not_hasVar] at hg
      obtain ⟨y, hy⟩ := Classical.not_forall.mp hg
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
  have hb₀' : OneVar b₀ ∧ Term.Ground b₀ := by
    rcases hb₀ with rfl | rfl
    · exact ⟨oneVar_branchTerm _, ground_branchTerm _⟩
    · exact ⟨oneVar_dot (oneVar_branchTerm _) (oneVar_branchTerm _), ground_ll⟩
  let b : Fin Γ.len → Term signature := fun k => if k = k₀ then b₀ else branchTerm .left
  have hb : ∀ k, OneVar (b k) ∧ Term.Ground (b k) := fun k => by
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
  have hb : ∀ k, OneVar (b k) ∧ Term.Ground (b k) := fun k => by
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

/-- **Isomorphisms are carrable**: the pullback along `σ` is `Δ`. `CategoryData.carrable_of_isIso`,
read in `TermCategoryBridge.termCat` through `TermCategoryBridge.termCarrable_iff`. -/
theorem carrable_of_isIso (Ob : Ctx → Prop) {p : Hom E Γ} (hp : p.IsIso) : Carrable Ob p :=
  (LocalisedStellar.TermCategoryBridge.termCarrable_iff Ob p).mpr
    (LocalisedStellar.CategoryData.carrable_of_isIso
      (𝒞 := LocalisedStellar.TermCategoryBridge.termCat) Ob hp)

/-- **Carrability is invariant under an isomorphism of the source.**
`CategoryData.Carrable.comp_iso`, read in `TermCategoryBridge.termCat` through
`TermCategoryBridge.termCarrable_iff`. -/
theorem Carrable.comp_isIso {Ob : Ctx → Prop} {p : Hom E Γ} (hp : Carrable Ob p) {θ : Hom E' E}
    (hθ : θ.IsIso) : Carrable Ob (p.comp θ) :=
  (LocalisedStellar.TermCategoryBridge.termCarrable_iff Ob (p.comp θ)).mpr
    (LocalisedStellar.CategoryData.Carrable.comp_iso
      ((LocalisedStellar.TermCategoryBridge.termCarrable_iff Ob p).mp hp) hθ)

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

/-- **The second leg of a slice cone is a map over `B₀` too**: `CategoryData.SliceCone.over_snd`,
read in `TermCategoryBridge.termCat`, on the same cone repacked as a cone in its slice. -/
theorem SliceCone.over_snd {γ : Hom Γ B₀} {p : Hom E Γ} {σ : Hom Δ Γ} {D : Ctx} {d : Hom D B₀}
    (c : SliceCone γ p σ D d) : (γ.comp σ).comp c.snd = d :=
  LocalisedStellar.CategoryData.SliceCone.over_snd
    (⟨⟨c.fst, c.snd, c.comm⟩, c.over⟩ :
      LocalisedStellar.TermCategoryBridge.termCat.SliceCone γ p σ D d)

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

/-- **TermCategory's `HasSlicePullback` is `HasSlicePullback` in `TermCategoryBridge.termCat`**:
the slice cones repacked, field for field, as `TermCategoryBridge.termHasPullback_iff` repacks the
cones. -/
theorem _root_.TranscendentalSyntax.MLL.LocalisedStellar.TermCategoryBridge.termHasSlicePullback_iff
    (Ob : TermCategory.Ctx → Prop) (γ : TermCategory.Hom Γ B₀) (p : TermCategory.Hom E Γ)
    (σ : TermCategory.Hom Δ Γ) :
    TermCategory.HasSlicePullback Ob γ p σ ↔
      LocalisedStellar.TermCategoryBridge.termCat.HasSlicePullback Ob γ p σ := by
  constructor
  · rintro ⟨P, hP, π, c, hc⟩
    exact ⟨P, hP, π, ⟨⟨c.fst, c.snd, c.comm⟩, c.over⟩,
      fun D hD d e => hc D hD d ⟨⟨e.fst, e.snd, e.comm⟩, e.over⟩⟩
  · rintro ⟨P, hP, π, c, hc⟩
    exact ⟨P, hP, π, ⟨⟨c.fst, c.snd, c.comm⟩, c.over⟩,
      fun D hD d e => hc D hD d ⟨⟨e.fst, e.snd, e.comm⟩, e.over⟩⟩

/-- **Pullbacks in a slice are the pullbacks in `Fam_×(M)`** (agent F: "cones in C/B₀ are the
cones in C"). `CategoryData.hasSlicePullback_iff`, read in `TermCategoryBridge.termCat` through
`TermCategoryBridge.termHasSlicePullback_iff` and `TermCategoryBridge.termHasPullback_iff`. -/
theorem hasSlicePullback_iff (Ob : Ctx → Prop) (γ : Hom Γ B₀) (p : Hom E Γ) (σ : Hom Δ Γ) :
    HasSlicePullback Ob γ p σ ↔ HasPullback Ob p σ :=
  (LocalisedStellar.TermCategoryBridge.termHasSlicePullback_iff Ob γ p σ).trans
    ((LocalisedStellar.CategoryData.hasSlicePullback_iff
      (𝒞 := LocalisedStellar.TermCategoryBridge.termCat) Ob γ p σ).trans
      (LocalisedStellar.TermCategoryBridge.termHasPullback_iff Ob p σ).symm)

/-- **Carrability in a slice is carrability in `Fam_×(M)`.** `CategoryData.sliceCarrable_iff`, read
in `TermCategoryBridge.termCat` through `TermCategoryBridge.termHasSlicePullback_iff`, at every
`σ`, and `TermCategoryBridge.termCarrable_iff`. -/
theorem sliceCarrable_iff (Ob : Ctx → Prop) (γ : Hom Γ B₀) (p : Hom E Γ) :
    SliceCarrable Ob γ p ↔ Carrable Ob p :=
  ⟨fun h => (LocalisedStellar.TermCategoryBridge.termCarrable_iff Ob p).mpr
      ((LocalisedStellar.CategoryData.sliceCarrable_iff
        (𝒞 := LocalisedStellar.TermCategoryBridge.termCat) Ob γ p).mp fun Δ hΔ σ =>
          (LocalisedStellar.TermCategoryBridge.termHasSlicePullback_iff Ob γ p σ).mp (h Δ hΔ σ)),
    fun h Δ hΔ σ => (LocalisedStellar.TermCategoryBridge.termHasSlicePullback_iff Ob γ p σ).mpr
      ((LocalisedStellar.CategoryData.sliceCarrable_iff
        (𝒞 := LocalisedStellar.TermCategoryBridge.termCat) Ob γ p).mpr
          ((LocalisedStellar.TermCategoryBridge.termCarrable_iff Ob p).mp h) Δ hΔ σ)⟩

/-- **F3.4 in every slice** over an object `B₀`: the carrable maps over `(Γ, γ)` are those of
`Fam_×(M)`, the projections up to isomorphism and the isomorphisms. The isomorphism `θ` and its
inverse are maps over `B₀` automatically. -/
theorem sliceCarrable_iff_projection (γ : Hom Γ B₀) (p : Hom E Γ) :
    SliceCarrable ObC γ p ↔
      (∃ B, ObC B ∧ ∃ θ : Hom E (Γ.append B), θ.IsIso ∧ (fst Γ B).comp θ = p) ∨ p.IsIso :=
  (sliceCarrable_iff ObC γ p).trans (carrable_iff_projection p)

end Slices

end TranscendentalSyntax.MLL.TermCategory
