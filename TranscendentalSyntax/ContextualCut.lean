import TranscendentalSyntax.CorrectionGraphsCuts
import TranscendentalSyntax.DerivationTransport
import TranscendentalSyntax.LinearCutTransport

/-!
# The contextual cut in the linear located semantics: one-variable tests and a located modus ponens

#58's C3 programme, the gate that #326's review (section 2) sets: the located denotational cut with
a non-empty right context `Δ`. A reconstruction (#58's evidence label 6), on the library's
ray-injective execution, which ES2022 Def 2.16 does not ask for, under `hMGU`, at #294's stable
sites, in #292's linear base (finite support, at most one partner for each ray, finitely many
correct saturated classes; the counting-classes reading). No source item states these results.
The derivation-generated instance, over flip-closed located bases realising every atomic axiom,
is `DerivationCutContext`.

**Two replacements of a test by one seen alike**, each a theorem that keeps `𝒰_L`, so that no
test is restricted and no ray is dropped without a preservation theorem:
- **The one-variable form** (`oneVariableForm`): every ray of a site colour with its variables
  renamed to `0`, every other ray the variable `0`. A located constellation and its form have one
  pattern of links (`linkPattern_oneVariableForm`): two located rays are dual exactly when their
  forms are (`dual_oneVariableRay_iff`, as a ray at a stable site has one variable). So they have
  at most one partner, and an acyclic dependency graph, together; with #292's reading of finitely
  many classes as acyclicity, they lie in `𝒰_L` together (`universeAt_oneVariableForm_iff`). In
  any located union, a test may be replaced by its form (`universeAt_iff_of_oneVariableForm_eq`).
  This replaces every test by a one-variable one inside the proof; the tests of a behaviour are
  not restricted. It is observation-preserving for this located linear pole only: it is not a theorem that the form of a test of `D^⊥` is again in `D^⊥`, nor that it preserves execution, multiplicities, or the source's execution-defined `⊥^fin`, `⊥^1` or `⊥^R`. The same holds of `eraseFree` below: link-pattern
  preservation in `𝒰_L`, not preservation of a constellation's execution or test membership.
- **The erasure of partnerless rays at given sites** (`eraseFree`): the rays at `D`'s sites with
  no partner colour-erased. It corresponds link for link (#205, `linkCorrespondence_eraseFree`),
  so it keeps `𝒰_L` both ways (`universeAt_eraseFree_iff`); afterwards `D` is consumed
  (`consumes_eraseFree`); and it commutes with a union with a constellation away from `D`
  (`eraseFree_disjointUnion`).

**The located modus ponens** (`mem_of_modusPonens`). For indexed behaviours `C` and `D` at apart
sites, `Y ∈ C ⅋ D` objective with one variable in every ray, and any `T ∈ D^⊥`:
`Ex((Y ⊎ T♮)°) ∈ C`, `T♮` the one-variable form and `°` the erasure at `D`. #320's freezing is
applied to `(Y ⊎ T♮)°`, which has one variable in every ray.

**The cut of pars** (`testedAt_disjointUnion`, `par_mem_of_testedAt`, `cut_mem_of_three`). For
indexed behaviours `C₁`, `C₂`, `G`, `D` at pairwise apart sites, `P ∈ C₁ ⅋ G`,
`K ∈ C₁^⊥ ⅋ C₂` and `Q ∈ C₂^⊥ ⅋ D`, each objective with one variable in every ray, with at most
one partner for each ray in `P ⊎ K` and in `P ⊎ K ⊎ Q`, and `P ⊎ K ⊎ Q` consuming the sites of
`C₁` and `C₂`: `Ex(P ⊎ K ⊎ Q) ∈ D ⅋ G`. For a pair of tests `T_D ⊎ T_G`, the modus ponens on `Q`
gives a member of `C₂^⊥`, and then the one on `K` a member of `C₁^⊥`, against which `P` is
tested. #292's execution invariance (which asks for no one-variable condition) carries finitely
many classes back at each step, and at most one partner holds site by site
(`atMostOnePartner_three`). Freezing is applied only to `(K ⊎ S♮)°`, `(Q ⊎ T_D♮)°` and
`P ⊎ K ⊎ Q`, all with one variable in every ray.

**The arrangement, against the note's plan.** `docs/located-linear-semantics.md` planned to move
`Q` through `K_A` first (a transport keeping `Δ`'s rays, with flip-closure at `A`'s sites only).
That is not used here: `K_A` enters as a member of `⟦A⟧^⊥ ⅋ ⟦A⟧`, and the modus ponens is applied
twice. Partial flip-closure is neither proved nor needed, and `Ex(K_A ⊎ Q)` is not computed when
`Δ` is non-empty.

**What is not claimed.** The three members must be objective with one variable in every ray, and
their union must have at most one partner for each ray and consume both interfaces: arbitrary
members of the behaviours are not covered (#317's counterexample is about those). Nothing about
the execution beyond membership: not `Ex(σR) ≃ σ(Ex R)` and not `Ex(flip R) ≃ flip(Ex R)`. Not
ES2022 Thm 6.12 or Thm 4.19, not a syntactic cut rule, and not cut elimination.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Ray-level facts -/

section Rays

variable {t : Term signature}

/-- **Duality is reflected by renaming each side.** A unifier of the renamed rays gives one of the
rays. -/
theorem dual_of_dual_rename {A : Bool → Nat → Prop} {a b : Term signature} (ρ ρ' : Nat → Nat)
    (h : Dual A (Term.rename ρ a) (Term.rename ρ' b)) : Dual A a b := by
  obtain ⟨ha, hb, θ, hθ⟩ := h
  refine ⟨(hasSelectedColour_rename A ρ a).mp ha, (hasSelectedColour_rename A ρ' b).mp hb,
    fun v => if v % 2 = 0 then θ (2 * ρ (v / 2)) else θ (2 * ρ' (v / 2) + 1), ?_⟩
  rw [Term.opposite_rename, Term.opposite_rename, Term.rename_comp, Term.rename_comp,
    Term.subst_rename, Term.subst_rename] at hθ
  rw [Term.opposite_rename, Term.subst_rename, Term.subst_rename]
  have e₁ : (fun x => (fun v => if v % 2 = 0 then θ (2 * ρ (v / 2)) else
      θ (2 * ρ' (v / 2) + 1)) (2 * x)) = fun x => θ (((fun x => 2 * x) ∘ ρ) x) := by
    funext x
    simp
  have e₂ : (fun x => (fun v => if v % 2 = 0 then θ (2 * ρ (v / 2)) else
      θ (2 * ρ' (v / 2) + 1)) (2 * x + 1)) = fun x => θ (((fun x => 2 * x + 1) ∘ ρ') x) := by
    funext x
    have h₁ : (2 * x + 1) % 2 ≠ 0 := by omega
    have h₂ : (2 * x + 1) / 2 = x := by omega
    simp only [h₁, h₂, ↓reduceIte, Function.comp]
  rw [e₁, e₂]
  exact hθ

/-- A term whose colour-erased term has a variable has it. -/
theorem hasVar_of_underlying {x : Nat} : ∀ {t : Term signature},
    (Term.underlying t).HasVar x → t.HasVar x := by
  intro t
  induction t with
  | var y => exact id
  | app head args ih =>
      cases head with
      | plain f =>
          rintro ⟨i, hi⟩
          exact ⟨i, ih i hi⟩
      | colour p f hf =>
          rintro ⟨i, hi⟩
          exact ⟨i, ih i hi⟩

/-- **A ray at a stable site has one variable**, the image of the pattern's. -/
theorem var_of_stableAt {ℓ : StableSite} (h : stableLocations.At ℓ t) :
    ∃ x, t.HasVar x ∧ ∀ v, t.HasVar v → v = x := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π.forward 0, hasVar_of_underlying ?_, fun v hv => ?_⟩
  · rw [hπ]
    have hpos : 0 < signature.arity ℓ.colour := by
      rw [arity_of_colourable ℓ.colour_colourable]
      exact Nat.one_pos
    exact ⟨⟨0, hpos⟩, rfl⟩
  · have h' := hv.underlying
    rw [hπ] at h'
    obtain ⟨i, hi⟩ := h'
    exact hi.symm

/-- Every variable of a term renamed to `0` is `0`. -/
theorem hasVar_rename_zero {x : Nat} : ∀ {t : Term signature},
    (Term.rename (fun _ => 0) t).HasVar x → x = 0 := by
  intro t
  induction t with
  | var y => exact fun h => h.symm
  | app head args ih =>
      rintro ⟨i, hi⟩
      exact ih i hi

end Rays

/-! ## The one-variable form of a constellation -/

section OneVariableForm

open Classical in
/-- **The one-variable form of a ray**: a ray of a site colour with every variable renamed to `0`,
any other ray the variable `0`. At a stable site this is `±ℓ(X)`; a ray of no site colour has no
partner, and its term does not matter to a test. -/
noncomputable def oneVariableRay (t : Term signature) : Term signature :=
  if HasSelectedColour selectStable t then Term.rename (fun _ => 0) t else .var 0

/-- **The one-variable form of a constellation**: every ray replaced by its one-variable form. -/
noncomputable abbrev oneVariableForm (Φ : RawConstellation signature) : RawConstellation signature :=
  Φ.mapRays oneVariableRay

variable {t : Term signature}

theorem oneVariableRay_of_selected (h : HasSelectedColour selectStable t) :
    oneVariableRay t = Term.rename (fun _ => 0) t := by
  simp [oneVariableRay, h]

theorem oneVariableRay_of_not_selected (h : ¬ HasSelectedColour selectStable t) :
    oneVariableRay t = .var 0 := by
  simp [oneVariableRay, h]

theorem not_hasSelectedColour_var (x : Nat) :
    ¬ HasSelectedColour selectStable (.var x : Term signature) := id

theorem hasSelectedColour_oneVariableRay :
    HasSelectedColour selectStable (oneVariableRay t) ↔ HasSelectedColour selectStable t := by
  by_cases h : HasSelectedColour selectStable t
  · rw [oneVariableRay_of_selected h, hasSelectedColour_rename]
  · rw [oneVariableRay_of_not_selected h]
    exact ⟨fun h' => (not_hasSelectedColour_var 0 h').elim, fun h' => (h h').elim⟩

theorem oneVariableRay_oneVariableRay (t : Term signature) :
    oneVariableRay (oneVariableRay t) = oneVariableRay t := by
  by_cases h : HasSelectedColour selectStable t
  · rw [oneVariableRay_of_selected h,
      oneVariableRay_of_selected ((hasSelectedColour_rename _ _ _).mpr h), Term.rename_comp]
    rfl
  · rw [oneVariableRay_of_not_selected h, oneVariableRay_of_not_selected (not_hasSelectedColour_var 0)]

/-- **A located ray is its one-variable form, renamed**, and so the two are dual to the same rays
in their one-variable forms. -/
theorem eq_rename_oneVariableRay {ℓ : StableSite} (h : stableLocations.At ℓ t)
    (hs : HasSelectedColour selectStable t) :
    ∃ x, t = Term.rename (fun _ => x) (oneVariableRay t) := by
  obtain ⟨x, -, hx⟩ := var_of_stableAt h
  refine ⟨x, ?_⟩
  rw [oneVariableRay_of_selected hs, Term.rename_comp]
  exact (Term.rename_eq_self fun v hv => (hx v hv).symm).symm

/-- **Two located rays are dual exactly when their one-variable forms are.** -/
theorem dual_oneVariableRay_iff {a b : Term signature}
    (ha : HasSelectedColour selectStable a → ∃ ℓ, stableLocations.At ℓ a)
    (hb : HasSelectedColour selectStable b → ∃ ℓ, stableLocations.At ℓ b) :
    Dual selectStable a b ↔ Dual selectStable (oneVariableRay a) (oneVariableRay b) := by
  constructor
  · intro hd
    obtain ⟨ℓ, hℓ⟩ := ha hd.1
    obtain ⟨ℓ', hℓ'⟩ := hb hd.2.1
    obtain ⟨x, ex⟩ := eq_rename_oneVariableRay hℓ hd.1
    obtain ⟨y, ey⟩ := eq_rename_oneVariableRay hℓ' hd.2.1
    rw [ex, ey] at hd
    exact dual_of_dual_rename _ _ hd
  · intro hd
    have h₁ := hasSelectedColour_oneVariableRay.mp hd.1
    have h₂ := hasSelectedColour_oneVariableRay.mp hd.2.1
    rw [oneVariableRay_of_selected h₁, oneVariableRay_of_selected h₂] at hd
    exact dual_of_dual_rename _ _ hd

/-- **The one-variable form of a located ray stays at its site.** -/
theorem at_oneVariableRay {ℓ : StableSite} (h : stableLocations.At ℓ t)
    (hs : HasSelectedColour selectStable t) : stableLocations.At ℓ (oneVariableRay t) := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨VariablePermutation.identity, ?_⟩
  rw [oneVariableRay_of_selected hs, Term.underlying_rename, hπ, Term.rename_comp]
  show Term.rename _ (Term.app _ _) = Term.rename id (Term.app _ _)
  rw [Term.rename_id]
  rfl

variable {Φ Ψ : RawConstellation signature} {L : StableSite → Prop}

theorem oneVariableForm_disjointUnion (Φ Ψ : RawConstellation signature) :
    oneVariableForm (Φ.disjointUnion Ψ) = (oneVariableForm Φ).disjointUnion (oneVariableForm Ψ) :=
  RawConstellation.mapRays_disjointUnion _ _ _

theorem oneVariableForm_oneVariableForm (Φ : RawConstellation signature) :
    oneVariableForm (oneVariableForm Φ) = oneVariableForm Φ := by
  funext i
  show ((Φ i).map _).map _ = (Φ i).map _
  cases Φ i <;> simp [RawStar.mapRays, oneVariableRay_oneVariableRay]

/-- **A located constellation and its one-variable form have the same pattern of links**
(`RawConstellation.LinkPattern`). -/
theorem linkPattern_oneVariableForm (h : stableLocations.LocatedAt L selectStable Φ) :
    Φ.LinkPattern (oneVariableForm Φ) selectStable selectStable where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact dual_oneVariableRay_iff (fun h' => let ⟨ℓ, _, hℓ⟩ := h r h'; ⟨ℓ, hℓ⟩)
      (fun h' => let ⟨ℓ, _, hℓ⟩ := h s h'; ⟨ℓ, hℓ⟩)

theorem locatedAt_oneVariableForm (h : stableLocations.LocatedAt L selectStable Φ) :
    stableLocations.LocatedAt L selectStable (oneVariableForm Φ) := by
  intro i r hr
  obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
  rw [hv] at hr ⊢
  have h₀ := hasSelectedColour_oneVariableRay.mp hr
  obtain ⟨ℓ, hℓ, hat⟩ := h r₀ h₀
  exact ⟨ℓ, hℓ, at_oneVariableRay hat h₀⟩

/-- **The one-variable form of a located constellation has one variable in every ray.** -/
theorem oneVariable_oneVariableForm (h : stableLocations.LocatedAt L selectStable Φ) :
    (oneVariableForm Φ).OneVariable := by
  intro i r
  obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
  rw [hv]
  by_cases hs : HasSelectedColour selectStable r₀.value
  · rw [oneVariableRay_of_selected hs]
    obtain ⟨ℓ, -, hat⟩ := h r₀ hs
    obtain ⟨x, hx, -⟩ := var_of_stableAt hat
    exact ⟨hx.rename (fun _ => 0), fun _ h' => hasVar_rename_zero h'⟩
  · rw [oneVariableRay_of_not_selected hs]
    exact ⟨rfl, fun _ h' => h'.symm⟩

/-- **And it is objective.** -/
theorem objective_oneVariableForm (h : stableLocations.LocatedAt L selectStable Φ) :
    (oneVariableForm Φ).Objective := by
  intro i r
  obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
  rw [hv]
  by_cases hs : HasSelectedColour selectStable r₀.value
  · obtain ⟨ℓ, -, hat⟩ := h r₀ hs
    exact objectiveRay_of_stableAt (at_oneVariableRay hat hs)
  · rw [oneVariableRay_of_not_selected hs]
    exact .inl (.var 0)

/-- **At most one partner is reflected by a pattern of links.** -/
theorem atMostOnePartner_of_linkPattern {R R' : RawConstellation signature}
    {S S' : Bool → Nat → Prop} (h : R.LinkPattern R' S S') (h' : R'.AtMostOnePartner S') :
    R.AtMostOnePartner S := fun r s s' hs hs' =>
  h' (r.across h.shape) (s.across h.shape) (s'.across h.shape)
    ((h.dual_iff r s _ _ rfl rfl).mp hs) ((h.dual_iff r s' _ _ rfl rfl).mp hs')

theorem atMostOnePartner_oneVariableForm_iff (h : stableLocations.LocatedAt L selectStable Φ) :
    (oneVariableForm Φ).AtMostOnePartner selectStable ↔ Φ.AtMostOnePartner selectStable :=
  ⟨atMostOnePartner_of_linkPattern (linkPattern_oneVariableForm h),
    atMostOnePartner_of_linkPattern (linkPattern_oneVariableForm h).symm⟩

/-- **A located constellation lies in `𝒰_L` exactly when its one-variable form does**: the same
support, the same pattern of links, so at most one partner and acyclicity together, and finitely
many classes as acyclicity (#292), both being located and so renaming-linked. -/
theorem universeAt_oneVariableForm_iff (h : stableLocations.LocatedAt L selectStable Φ) :
    stableLocations.UniverseAt selectStable linearBase L (oneVariableForm Φ) ↔
      stableLocations.UniverseAt selectStable linearBase L Φ := by
  have p := linkPattern_oneVariableForm h
  have h' : stableLocations.LocatedAt L selectStable (oneVariableForm Φ) :=
    locatedAt_oneVariableForm h
  constructor
  · rintro ⟨⟨⟨N, hN⟩, hone, hf⟩, -⟩
    have hN' : Φ.SupportBelow N := SiteRelocation.supportBelow_mapRays_iff.mp hN
    have hone' : Φ.AtMostOnePartner selectStable := atMostOnePartner_of_linkPattern p hone
    refine ⟨⟨⟨N, hN'⟩, hone', ?_⟩, h⟩
    refine (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN' hone'
      h.renamingLinked).mpr ((DependencyAcyclic.linkPattern_iff p).mpr ?_)
    exact (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN hone
      h'.renamingLinked).mp hf
  · rintro ⟨⟨⟨N, hN⟩, hone, hf⟩, -⟩
    have hN' : (oneVariableForm Φ).SupportBelow N := SiteRelocation.supportBelow_mapRays hN
    have hone' : (oneVariableForm Φ).AtMostOnePartner selectStable :=
      atMostOnePartner_of_linkPattern p.symm hone
    refine ⟨⟨⟨N, hN'⟩, hone', ?_⟩, h'⟩
    refine (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN' hone'
      h'.renamingLinked).mpr ((DependencyAcyclic.linkPattern_iff p).mp ?_)
    exact (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN hone
      h.renamingLinked).mp hf

/-- **Located constellations with one one-variable form lie in `𝒰_L` together.** -/
theorem universeAt_iff_of_oneVariableForm_eq (hΦ : stableLocations.LocatedAt L selectStable Φ)
    (hΨ : stableLocations.LocatedAt L selectStable Ψ) (e : oneVariableForm Φ = oneVariableForm Ψ) :
    stableLocations.UniverseAt selectStable linearBase L Φ ↔
      stableLocations.UniverseAt selectStable linearBase L Ψ := by
  rw [← universeAt_oneVariableForm_iff hΦ, e, universeAt_oneVariableForm_iff hΨ]

/-- **And have at most one partner together.** -/
theorem atMostOnePartner_iff_of_oneVariableForm_eq (hΦ : stableLocations.LocatedAt L selectStable Φ)
    (hΨ : stableLocations.LocatedAt L selectStable Ψ) (e : oneVariableForm Φ = oneVariableForm Ψ) :
    Φ.AtMostOnePartner selectStable ↔ Ψ.AtMostOnePartner selectStable := by
  rw [← atMostOnePartner_oneVariableForm_iff hΦ, e, atMostOnePartner_oneVariableForm_iff hΨ]

/-- **Constellations with one colour erasure of their unselected rays have at most one partner
together.** -/
theorem atMostOnePartner_iff_of_eraseUnselected_eq (e : eraseUnselected Φ = eraseUnselected Ψ) :
    Φ.AtMostOnePartner selectStable ↔ Ψ.AtMostOnePartner selectStable := by
  have hΦ := linkCorrespondence_eraseUnselected Φ
  have hΨ := linkCorrespondence_eraseUnselected Ψ
  rw [e] at hΦ
  exact ⟨fun h => hΨ.symm.atMostOnePartner (hΦ.atMostOnePartner h),
    fun h => hΦ.symm.atMostOnePartner (hΨ.atMostOnePartner h)⟩

/-- **And lie in `𝒰_L` together.** -/
theorem universeAt_iff_of_eraseUnselected_eq (e : eraseUnselected Φ = eraseUnselected Ψ) :
    stableLocations.UniverseAt selectStable linearBase L Φ ↔
      stableLocations.UniverseAt selectStable linearBase L Ψ := by
  rw [← universeAt_eraseUnselected_iff (Φ := Φ), e, universeAt_eraseUnselected_iff]

end OneVariableForm

/-! ## Partnerless rays at given sites, colour-erased -/

section EraseFree

variable (D : StableSite → Prop) (Ψ : RawConstellation signature)

open Classical in
/-- **A ray kept unless it is at a site of `D` with no partner in `Ψ`**, then colour-erased. -/
noncomputable def eraseFreeRay (t : Term signature) : Term signature :=
  if HasSelectedColour selectStable t ∧ (∃ ℓ, D ℓ ∧ stableLocations.At ℓ t) ∧
      ¬ ∃ (j : Nat) (s : IndexedRay Ψ j), Dual selectStable t s.value then Term.underlying t
  else t

/-- **`Ψ` with its rays at the sites of `D` that have no partner in `Ψ` colour-erased.** -/
noncomputable abbrev eraseFree : RawConstellation signature := Ψ.mapRays (eraseFreeRay D Ψ)

variable {D Ψ} {t : Term signature}

theorem eraseFreeRay_of_dual {j : Nat} {s : IndexedRay Ψ j} (h : Dual selectStable t s.value) :
    eraseFreeRay D Ψ t = t :=
  ite_eq_right fun h' => h'.2.2 ⟨j, s, h⟩

theorem underlying_eraseFreeRay (t : Term signature) :
    Term.underlying (eraseFreeRay D Ψ t) = Term.underlying t := by
  unfold eraseFreeRay
  split
  · exact (PlainTerm.underlying_is_plain t).underlying_eq
  · rfl

/-- A ray left with a site colour is the original, and it has a partner if it is at `D`. -/
theorem eraseFreeRay_of_selected (h : HasSelectedColour selectStable (eraseFreeRay D Ψ t)) :
    eraseFreeRay D Ψ t = t := by
  unfold eraseFreeRay at h ⊢
  split at h
  · exact (PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain t) h).elim
  · rename_i hn
    exact ite_eq_right hn

/-- **`Ψ` and its erasure correspond link for link** (#205), as for #292's `eraseUnlinked`. -/
theorem linkCorrespondence_eraseFree :
    Ψ.LinkCorrespondence (eraseFree D Ψ) selectStable selectStable where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    constructor
    · intro hd
      rw [eraseFreeRay_of_dual hd, eraseFreeRay_of_dual hd.symm]
      exact hd
    · intro hd
      rwa [eraseFreeRay_of_selected hd.1, eraseFreeRay_of_selected hd.2.1] at hd
  solutions r s r' s' hr hs _ := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact SameLinkSolutions.of_underlying (underlying_eraseFreeRay _).symm
      (underlying_eraseFreeRay _).symm

variable {L : StableSite → Prop}

theorem locatedAt_eraseFree (h : stableLocations.LocatedAt L selectStable Ψ) :
    stableLocations.LocatedAt L selectStable (eraseFree D Ψ) := by
  intro i r hr
  obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
  rw [hv] at hr ⊢
  have e := eraseFreeRay_of_selected hr
  rw [e] at hr ⊢
  exact h r₀ hr

/-- **The erasure keeps `𝒰_L`, both ways**, for a located `Ψ`. -/
theorem universeAt_eraseFree_iff (h : stableLocations.LocatedAt L selectStable Ψ) :
    stableLocations.UniverseAt selectStable linearBase L (eraseFree D Ψ) ↔
      stableLocations.UniverseAt selectStable linearBase L Ψ := by
  have hc := linkCorrespondence_eraseFree (D := D) (Ψ := Ψ)
  constructor
  · rintro ⟨⟨⟨N, hN⟩, hone, hf⟩, -⟩
    exact ⟨⟨⟨N, SiteRelocation.supportBelow_mapRays_iff.mp hN⟩, hc.symm.atMostOnePartner hone,
      hc.symm.finiteClasses hf⟩, h⟩
  · rintro ⟨⟨⟨N, hN⟩, hone, hf⟩, -⟩
    exact ⟨⟨⟨N, SiteRelocation.supportBelow_mapRays hN⟩, hc.atMostOnePartner hone,
      hc.finiteClasses hf⟩, locatedAt_eraseFree h⟩

theorem atMostOnePartner_eraseFree_iff :
    (eraseFree D Ψ).AtMostOnePartner selectStable ↔ Ψ.AtMostOnePartner selectStable :=
  ⟨linkCorrespondence_eraseFree.symm.atMostOnePartner, linkCorrespondence_eraseFree.atMostOnePartner⟩

/-- **After the erasure every ray at a site of `D` has a partner**: `D` is consumed (#312). -/
theorem consumes_eraseFree : Consumes (eraseFree D Ψ) D := by
  intro i r hr ⟨ℓ, hℓ, hat⟩
  obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
  rw [hv] at hr hat ⊢
  have e := eraseFreeRay_of_selected hr
  rw [e] at hr hat ⊢
  have hp : ∃ (j : Nat) (s : IndexedRay Ψ j), Dual selectStable r₀.value s.value :=
    Classical.byContradiction fun hn => by
      have : eraseFreeRay D Ψ r₀.value = Term.underlying r₀.value := ite_eq_left ⟨hr, ⟨ℓ, hℓ, hat⟩, hn⟩
      rw [e] at this
      exact PlainTerm.not_hasSelectedColour (this ▸ PlainTerm.underlying_is_plain r₀.value) hr
  obtain ⟨j, s, hd⟩ := hp
  refine ⟨j, s.across (RawConstellation.mapRays_shape _ Ψ), ?_⟩
  rw [RawConstellation.mapRays_value _ s rfl, eraseFreeRay_of_dual hd.symm]
  exact hd

theorem oneVariable_eraseFree (h : Ψ.OneVariable) : (eraseFree D Ψ).OneVariable := by
  intro i r
  obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
  rw [hv]
  obtain ⟨h0, honly⟩ := h r₀
  unfold eraseFreeRay
  split
  · exact ⟨h0.underlying, fun x hx => honly x (hasVar_of_underlying hx)⟩
  · exact ⟨h0, honly⟩

theorem objective_eraseFree (h : Ψ.Objective) : (eraseFree D Ψ).Objective := by
  intro i r
  obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
  rw [hv]
  unfold eraseFreeRay
  split
  · exact .inl (PlainTerm.underlying_is_plain _)
  · exact h r₀

/-- Two sites of one ray are one. -/
theorem stableAt_unique {ℓ ℓ' : StableSite} {r : Term signature} (h : stableLocations.At ℓ r)
    (h' : stableLocations.At ℓ' r) : ℓ = ℓ' := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨π', hπ'⟩ := h'
  refine Classical.byContradiction fun hne => stableLocations.pattern_apart hne
    (fun x => .var (π.forward x)) (fun x => .var (π'.forward x)) ?_
  rw [← Term.rename_eq_subst, ← Term.rename_eq_subst, ← hπ, ← hπ']

/-- A map fixing every ray of a constellation fixes it. -/
theorem mapRays_eq_self {f : Term signature → Term signature} {Z : RawConstellation signature}
    (h : ∀ {i : Nat} (r : IndexedRay Z i), f r.value = r.value) : Z.mapRays f = Z := by
  funext i
  unfold RawConstellation.mapRays
  cases hZ : Z i with
  | none => rfl
  | some s =>
      obtain ⟨n, star⟩ := s
      show some (⟨n, fun k => f (star k)⟩ : RawStar signature) = some ⟨n, star⟩
      congr 2
      funext k
      exact h ⟨n, star, hZ, k⟩

/-- **The erasure of a union with a constellation away from `D` is the union of the erasure**:
no ray of `Z` is at `D`, and no ray at `D` has a partner in `Z`. -/
theorem eraseFree_disjointUnion {Z : RawConstellation signature} {M : StableSite → Prop}
    (hZ : stableLocations.LocatedAt M selectStable Z) (hMD : Apart M D) :
    eraseFree D (Ψ.disjointUnion Z) = (eraseFree D Ψ).disjointUnion Z := by
  have hf : eraseFreeRay D (Ψ.disjointUnion Z) = eraseFreeRay D Ψ := by
    funext t
    unfold eraseFreeRay
    congr 1
    refine propext (and_congr_right fun hs => and_congr_right fun ⟨ℓ, hℓ, hat⟩ => not_congr ?_)
    constructor
    · rintro ⟨j, s, hd⟩
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj
      · exact ⟨j / 2, s.relabel (RawConstellation.disjointUnion_of_even Ψ Z hj).symm, hd⟩
      · obtain ⟨ℓ', hℓ', hat'⟩ := hZ (s.relabel (RawConstellation.disjointUnion_of_odd Ψ Z hj).symm)
          hd.2.1
        exact (Locations.not_dual_of_ne hat hat' (fun e => hMD ℓ' hℓ' (e ▸ hℓ)) hd).elim
    · rintro ⟨j, s, hd⟩
      exact ⟨2 * j, s.relabel (RawConstellation.disjointUnion_even Ψ Z j), hd⟩
  unfold eraseFree
  rw [hf, RawConstellation.mapRays_disjointUnion]
  congr 1
  refine mapRays_eq_self fun r => ite_eq_right fun ⟨hs, ⟨ℓ, hℓ, hat⟩, _⟩ => ?_
  obtain ⟨ℓ', hℓ', hat'⟩ := hZ r hs
  exact hMD ℓ' hℓ' (stableAt_unique hat hat' ▸ hℓ)

end EraseFree

/-! ## Unions at sites -/

section Sites

/-- The site of a selected ray at a reference of a located constellation. -/
theorem site_of_rayRef_located {L : StableSite → Prop} {X : RawConstellation signature} {i t : Nat}
    {w : Term signature} (hX : stableLocations.LocatedAt L selectStable X)
    (h : X.rayRef i t = some w) (hs : HasSelectedColour selectStable w) :
    ∃ ℓ, L ℓ ∧ stableLocations.At ℓ w := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef h
  exact hX r hs

/-- **At most one partner for three constellations by their sites**: from `P ⊎ R` and `P ⊎ T`,
when `R` and `T` are at apart sites (#322's `disjointUnion_three`). -/
theorem atMostOnePartner_three {P R T : RawConstellation signature} {Lp Lr Lt : StableSite → Prop}
    (hPR : (P.disjointUnion R).AtMostOnePartner selectStable)
    (hPT : (P.disjointUnion T).AtMostOnePartner selectStable)
    (hP : stableLocations.LocatedAt Lp selectStable P)
    (hR : stableLocations.LocatedAt Lr selectStable R)
    (hT : stableLocations.LocatedAt Lt selectStable T) (hRT : Apart Lr Lt) :
    ((P.disjointUnion R).disjointUnion T).AtMostOnePartner selectStable := by
  refine RawConstellation.AtMostOnePartner.disjointUnion_three hPR hPT ?_ ?_
  · intro i t j u w w' hw hw'
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · obtain ⟨ℓ, hℓ, hat⟩ := site_of_rayRef_located hR hw hd.1
      obtain ⟨ℓ', hℓ', hat'⟩ := site_of_rayRef_located hT hw' hd.2.1
      exact Locations.not_dual_of_ne hat hat' (fun e => hRT ℓ hℓ (e ▸ hℓ')) hd
    · obtain ⟨ℓ, hℓ, hat⟩ := site_of_rayRef_located hR hw hd.2.1
      obtain ⟨ℓ', hℓ', hat'⟩ := site_of_rayRef_located hT hw' hd.1
      exact Locations.not_dual_of_ne hat' hat (fun e => hRT ℓ hℓ (e ▸ hℓ')) hd
  · intro i t j u k m v w w' hv hw hw' hd hd'
    obtain ⟨ℓ, -, hat⟩ := site_of_rayRef_located hP hv hd.1
    obtain ⟨ℓ₁, hℓ₁, hat₁⟩ := site_of_rayRef_located hR hw hd.2.1
    obtain ⟨ℓ₂, hℓ₂, hat₂⟩ := site_of_rayRef_located hT hw' hd'.2.1
    have e₁ : ℓ = ℓ₁ := Classical.byContradiction fun hne =>
      Locations.not_dual_of_ne hat hat₁ hne hd
    have e₂ : ℓ = ℓ₂ := Classical.byContradiction fun hne =>
      Locations.not_dual_of_ne hat hat₂ hne hd'
    exact hRT ℓ₁ hℓ₁ (e₁ ▸ e₂ ▸ hℓ₂)

end Sites

/-! ## Tests by pairs -/

section Tested

/-- **`X` passes every pair of tests of `G` and `H`** at the sites `L`: for `T₁` in `G^⊥` and `T₂`
in `H^⊥`, `(T₁ ⊎ T₂) ⊎ X` lies in `𝒰_L`. For `X` at the sites of `G` and `H` this is membership
of `G ⅋ H` (`testedAt_of_par`, `par_of_testedAt`); `L` may hold further sites, those of a cut
still inside `X`. -/
def TestedAt (L : StableSite → Prop) (G H : IndexedBehaviour linearBase)
    (X : RawConstellation signature) : Prop :=
  ∀ T₁ T₂, G.neg.carrier T₁ → H.neg.carrier T₂ →
    stableLocations.UniverseAt selectStable linearBase L ((T₁.disjointUnion T₂).disjointUnion X)

variable {L L' : StableSite → Prop} {G H : IndexedBehaviour linearBase} {X : RawConstellation signature}

theorem TestedAt.mono (hL : ∀ ℓ, L ℓ → L' ℓ) (h : TestedAt L G H X) : TestedAt L' G H X :=
  fun T₁ T₂ h₁ h₂ => Locations.UniverseAt.mono hL (h T₁ T₂ h₁ h₂)

/-- **A member of `G ⅋ H` passes every pair of tests.** -/
theorem testedAt_of_par (hGH : Apart G.sites H.sites) (h : (G.par H hGH).carrier X) :
    TestedAt (sitesUnion G.sites H.sites) G H X := fun T₁ T₂ h₁ h₂ =>
  h.2 _ (Locations.pretensor_subset_tensorIn_universeAt
    (baseUniverse_linearConstellations selectStable) hGH (fun _ => Or.inl) (fun _ => Or.inr)
    (fun _ h => h.1) (fun _ h => h.1) _ ⟨T₁, T₂, h₁, h₂, rfl⟩)

/-- The empty pair of tests. -/
theorem TestedAt.empty (h : TestedAt L G H X) :
    stableLocations.UniverseAt selectStable linearBase L X :=
  ((Locations.isPole_universeAt (baseUniverse_linearConstellations selectStable) L).congr
    (((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl X)).trans
      (RawConstellation.disjointUnion_empty_left X))).mp
    (h _ _ (IndexedBehaviour.empty_mem baseUniverse_linearBase G.neg)
      (IndexedBehaviour.empty_mem baseUniverse_linearBase H.neg))

/-- One test of `H` alone. -/
theorem TestedAt.right (h : TestedAt L G H X) {T : RawConstellation signature} (hT : H.neg.carrier T) :
    stableLocations.UniverseAt selectStable linearBase L (X.disjointUnion T) :=
  ((Locations.isPole_universeAt (baseUniverse_linearConstellations selectStable) L).congr
    (((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl X)).trans
      (RawConstellation.disjointUnion_comm T X))).mp
    (h _ _ (IndexedBehaviour.empty_mem baseUniverse_linearBase G.neg) hT)

end Tested

/-! ## The located modus ponens -/

section ModusPonens

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The pole of `𝒰_L`, by presentations. -/
private theorem pole (L : StableSite → Prop) :
    PreBehaviour.IsPole (stableLocations.UniverseAt selectStable linearBase L)
      (stableLocations.OrthogonalAt selectStable linearBase L) :=
  Locations.isPole_universeAt (Λ := stableLocations) (baseUniverse_linearConstellations selectStable) L

/-- **The located modus ponens** (a reconstruction, linear base, counting classes, ray-injective
execution under `hMGU`). Let `C` and `D` be indexed behaviours of the linear base at apart sites,
`Y ∈ C ⅋ D` objective with one variable in every ray, and `T ∈ D^⊥` any test. With `T♮` its
one-variable form (`oneVariableForm`), and the rays of `Y ⊎ T♮` at `D`'s sites that have no
partner there colour-erased (`eraseFree`), `Ex((Y ⊎ T♮)°) ∈ C`.

For `c ∈ C^⊥`, `(c ⊎ T) ⊎ Y` lies in `𝒰`, as `c ⊎ T` is a test of `C ⅋ D`. The test `T` is replaced
by `T♮` (`universeAt_iff_of_oneVariableForm_eq`) and `c` by `c°` (#322's `eraseUnselected`), both
seen alike; the partnerless rays at `D` are erased (`universeAt_eraseFree_iff`), as `c°` is at
`C`'s sites. Then #320's freezing applies to the input `(Y ⊎ T♮)°`, which has one variable in
every ray, and the execution is at `C`'s sites, `D` being consumed (#312's
`locatedAt_executionRaw_of_consumes`). Nothing is asked of `T` or of `c`: no test is restricted to
one-variable stars, and the erased rays are erased by a theorem that keeps `𝒰_L`. -/
theorem mem_of_modusPonens {C D : IndexedBehaviour linearBase} (hCD : Apart C.sites D.sites)
    {Y T : RawConstellation signature} (hY : (C.par D hCD).carrier Y) (hYo : Y.Objective)
    (hYU : Y.OneVariable) (hT : D.neg.carrier T) :
    C.carrier (rayInjectiveExecutionRaw hMGU
      (eraseFree D.sites (Y.disjointUnion (oneVariableForm T))) selectStable) := by
  have hYloc : stableLocations.LocatedAt (sitesUnion C.sites D.sites) selectStable Y := hY.1.2
  have hTloc : stableLocations.LocatedAt D.sites selectStable T := hT.1.2
  let T' := oneVariableForm T
  let R := Y.disjointUnion T'
  let E := eraseFree D.sites R
  have hT'loc : stableLocations.LocatedAt (sitesUnion C.sites D.sites) selectStable T' :=
    Locations.LocatedAt.mono (fun _ => Or.inr) (locatedAt_oneVariableForm hTloc)
  have hRloc : stableLocations.LocatedAt (sitesUnion C.sites D.sites) selectStable R :=
    Locations.LocatedAt.disjointUnion hYloc hT'loc
  have hEloc : stableLocations.LocatedAt (sitesUnion C.sites D.sites) selectStable E :=
    locatedAt_eraseFree hRloc
  have hEU : E.OneVariable :=
    oneVariable_eraseFree (oneVariable_disjointUnion hYU (oneVariable_oneVariableForm hTloc))
  have hEo : E.Objective :=
    objective_eraseFree (RawConstellation.Objective.disjointUnion hYo (objective_oneVariableForm hTloc))
  have hSloc : stableLocations.LocatedAt C.sites selectStable
      (rayInjectiveExecutionRaw hMGU E selectStable) :=
    locatedAt_executionRaw_of_consumes hMGU hEU hEloc consumes_eraseFree
  have key : ∀ c, C.neg.carrier c → stableLocations.UniverseAt selectStable linearBase C.sites
      ((rayInjectiveExecutionRaw hMGU E selectStable).disjointUnion c) := by
    intro c hc
    have hcloc : stableLocations.LocatedAt C.sites selectStable c := hc.1.2
    have hcloc' : stableLocations.LocatedAt (sitesUnion C.sites D.sites) selectStable c :=
      Locations.LocatedAt.mono (fun _ => Or.inl) hcloc
    have hceloc : stableLocations.LocatedAt C.sites selectStable (eraseUnselected c) :=
      locatedAt_eraseUnselected_iff.mpr hcloc
    have hW : stableLocations.UniverseAt selectStable linearBase (sitesUnion C.sites D.sites)
        ((c.disjointUnion T).disjointUnion Y) := testedAt_of_par hCD hY c T hc hT
    have h₁ : stableLocations.UniverseAt selectStable linearBase (sitesUnion C.sites D.sites)
        ((Y.disjointUnion T).disjointUnion c) :=
      ((pole _).congr ((RawConstellation.disjointUnion_comm _ Y).trans
        (((RawConstellation.PresentationEquiv.refl Y).disjointUnion
          (RawConstellation.disjointUnion_comm c T)).trans
          (RawConstellation.disjointUnion_assoc Y T c).symm))).mp hW
    have h₂ : stableLocations.UniverseAt selectStable linearBase (sitesUnion C.sites D.sites)
        (R.disjointUnion c) := by
      refine (universeAt_iff_of_oneVariableForm_eq
        (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.disjointUnion hYloc
          (Locations.LocatedAt.mono (fun _ => Or.inr) hTloc)) hcloc')
        (Locations.LocatedAt.disjointUnion hRloc hcloc') ?_).mp h₁
      simp only [R, T', oneVariableForm_disjointUnion, oneVariableForm_oneVariableForm]
    have h₃ : stableLocations.UniverseAt selectStable linearBase (sitesUnion C.sites D.sites)
        (E.disjointUnion (eraseUnselected c)) := by
      have e := eraseFree_disjointUnion (Ψ := R) (D := D.sites) hceloc hCD
      rw [← e]
      exact (universeAt_eraseFree_iff (Locations.LocatedAt.disjointUnion hRloc
        (Locations.LocatedAt.mono (fun _ => Or.inl) hceloc))).mpr
        ((universeAt_disjointUnion_eraseUnselected_iff R c).mpr h₂)
    have hF := Locations.OrthogonalLinearAt.executionRaw hMGU selectStable_opClosed
      stableLocations_colourSeparated hEo (objective_eraseUnselected hcloc) hEU h₃
    exact (universeAt_disjointUnion_eraseUnselected_iff _ c).mp
      ⟨hF.1, Locations.LocatedAt.disjointUnion hSloc hceloc⟩
  have hS : stableLocations.UniverseAt selectStable linearBase C.sites
      (rayInjectiveExecutionRaw hMGU E selectStable) :=
    ((pole _).congr (RawConstellation.disjointUnion_empty_right _)).mp
      (key _ (IndexedBehaviour.empty_mem baseUniverse_linearBase C.neg))
  rw [← IndexedBehaviour.neg_neg baseUniverse_linearBase C]
  exact ⟨hS, fun c hc => ((pole _).congr (RawConstellation.disjointUnion_comm _ _)).mp (key c hc)⟩

include hMGU in
/-- **The cut of two pars, before execution** (a reconstruction, linear base, counting classes,
ray-injective execution under `hMGU`). Let `C`, `G`, `D` be indexed behaviours of the linear base
at pairwise apart sites; `X` objective, passing every pair of tests of `C` and `G` at sites `Lx`
(`Lx` holding `C`'s and `G`'s and apart from `D`'s); `Y ∈ C^⊥ ⅋ D` objective with one variable in
every ray; and `X ⊎ Y` with at most one partner for each ray. Then `X ⊎ Y` passes every pair of
tests of `D` and `G`.

For `T₁ ∈ D^⊥` and `T₂ ∈ G^⊥`: by the modus ponens (`mem_of_modusPonens`), `S = Ex((Y ⊎ T₁♮)°)`
lies in `C^⊥`, so `(S ⊎ T₂) ⊎ X ∈ 𝒰`. #292's execution invariance, for the pair
`((Y ⊎ T₁♮)°, X ⊎ T₂°)`, carries finitely many classes back from `S ⊎ X ⊎ T₂°` to
`(Y ⊎ T₁♮)° ⊎ X ⊎ T₂°`; at most one partner holds there site by site
(`atMostOnePartner_three`); the erasure, `T₁♮` and `T₂°` are then undone, each by a theorem that
keeps `𝒰_L`. The modus ponens is the only use of freezing, on an input with one variable in every
ray. -/
theorem testedAt_disjointUnion {C G D : IndexedBehaviour linearBase} {Lx : StableSite → Prop}
    {X Y : RawConstellation signature} (hCG : Apart C.sites G.sites) (hCD : Apart C.sites D.sites)
    (hGD : Apart G.sites D.sites) (hLxD : Apart Lx D.sites) (hCLx : ∀ ℓ, C.sites ℓ → Lx ℓ)
    (hGLx : ∀ ℓ, G.sites ℓ → Lx ℓ) (hX : TestedAt Lx C G X) (hY : (C.neg.par D hCD).carrier Y)
    (hXo : X.Objective) (hYo : Y.Objective) (hYU : Y.OneVariable)
    (hXY : (X.disjointUnion Y).AtMostOnePartner selectStable) :
    TestedAt (sitesUnion Lx D.sites) D G (X.disjointUnion Y) := by
  intro T₁ T₂ h₁ h₂
  let L := sitesUnion Lx D.sites
  have hX₀ := hX.empty
  have hXloc : stableLocations.LocatedAt Lx selectStable X := hX₀.2
  have hYloc : stableLocations.LocatedAt (sitesUnion C.sites D.sites) selectStable Y := hY.1.2
  have hT₁loc : stableLocations.LocatedAt D.sites selectStable T₁ := h₁.1.2
  have hT₂loc : stableLocations.LocatedAt G.sites selectStable T₂ := h₂.1.2
  have hYt := testedAt_of_par (G := C.neg) hCD hY
  let T' := oneVariableForm T₁
  let R := Y.disjointUnion T'
  let E := eraseFree D.sites R
  let S := rayInjectiveExecutionRaw hMGU E selectStable
  let Z := X.disjointUnion (eraseUnselected T₂)
  -- Locations.
  have toL₁ : ∀ ℓ, sitesUnion C.sites D.sites ℓ → L ℓ := fun ℓ h =>
    h.elim (fun h => .inl (hCLx ℓ h)) .inr
  have hT'loc : stableLocations.LocatedAt D.sites selectStable T' := locatedAt_oneVariableForm hT₁loc
  have hRloc : stableLocations.LocatedAt L selectStable R :=
    Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono toL₁ hYloc)
      (Locations.LocatedAt.mono (fun _ => Or.inr) hT'loc)
  have hT₂eloc : stableLocations.LocatedAt G.sites selectStable (eraseUnselected T₂) :=
    locatedAt_eraseUnselected_iff.mpr hT₂loc
  have hZloc' : stableLocations.LocatedAt Lx selectStable Z :=
    Locations.LocatedAt.disjointUnion hXloc (Locations.LocatedAt.mono hGLx hT₂eloc)
  have hZloc : stableLocations.LocatedAt L selectStable Z :=
    Locations.LocatedAt.mono (fun _ => Or.inl) hZloc'
  have hEloc : stableLocations.LocatedAt L selectStable E := locatedAt_eraseFree hRloc
  have hEZ : eraseFree D.sites (R.disjointUnion Z) = E.disjointUnion Z :=
    eraseFree_disjointUnion hZloc' hLxD
  -- The modus ponens, and the test of `X`.
  have hS : C.neg.carrier S := mem_of_modusPonens hMGU (C := C.neg) hCD hY hYo hYU h₁
  have hXS := hX S T₂ hS h₂
  have h1 : stableLocations.UniverseAt selectStable linearBase Lx (S.disjointUnion Z) := by
    have h' := ((pole _).congr ((RawConstellation.disjointUnion_assoc S T₂ X).trans
      ((RawConstellation.PresentationEquiv.refl S).disjointUnion
        (RawConstellation.disjointUnion_comm T₂ X)))).mp hXS
    refine (universeAt_iff_of_eraseUnselected_eq ?_).mp h'
    simp only [Z, eraseUnselected, RawConstellation.mapRays_disjointUnion]
    rw [show (T₂.mapRays keepSelected).mapRays keepSelected = T₂.mapRays keepSelected from
      eraseUnselected_eraseUnselected T₂]
  -- At most one partner, site by site.
  have hXT₂ : (X.disjointUnion T₂).AtMostOnePartner selectStable := (hX.right h₂).1.2.1
  have hYT₁ : (Y.disjointUnion T₁).AtMostOnePartner selectStable := (hYt.right h₁).1.2.1
  have ha : ((X.disjointUnion Y).disjointUnion T₂).AtMostOnePartner selectStable :=
    atMostOnePartner_three hXY hXT₂ hXloc hYloc hT₂loc fun ℓ h h' =>
      h.elim (fun h => hCG ℓ h h') (fun h => hGD ℓ h' h)
  have ha' : (Y.disjointUnion (X.disjointUnion T₂)).AtMostOnePartner selectStable :=
    ha.of_presentationEquiv (((RawConstellation.disjointUnion_comm X Y).disjointUnion
      (RawConstellation.PresentationEquiv.refl T₂)).trans
      (RawConstellation.disjointUnion_assoc Y X T₂))
  have hb : ((Y.disjointUnion (X.disjointUnion T₂)).disjointUnion T₁).AtMostOnePartner
      selectStable :=
    atMostOnePartner_three ha' hYT₁ hYloc
      (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono (fun _ => Or.inl) hXloc)
        (Locations.LocatedAt.mono (fun _ => Or.inr) hT₂loc))
      hT₁loc fun ℓ h h' => h.elim (fun h => hLxD ℓ h h') (fun h => hGD ℓ h h')
  have hYZT₁loc : stableLocations.LocatedAt L selectStable ((Y.disjointUnion Z).disjointUnion T₁) :=
    Locations.LocatedAt.disjointUnion (Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.mono toL₁ hYloc) hZloc) (Locations.LocatedAt.mono (fun _ => Or.inr) hT₁loc)
  have hYZT'loc : stableLocations.LocatedAt L selectStable ((Y.disjointUnion Z).disjointUnion T') :=
    Locations.LocatedAt.disjointUnion (Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.mono toL₁ hYloc) hZloc) (Locations.LocatedAt.mono (fun _ => Or.inr) hT'loc)
  have eOV : oneVariableForm ((Y.disjointUnion Z).disjointUnion T₁) =
      oneVariableForm ((Y.disjointUnion Z).disjointUnion T') := by
    simp only [T', oneVariableForm_disjointUnion, oneVariableForm_oneVariableForm]
  have eEU : eraseUnselected ((Y.disjointUnion (X.disjointUnion T₂)).disjointUnion T₁) =
      eraseUnselected ((Y.disjointUnion Z).disjointUnion T₁) := by
    simp only [Z, eraseUnselected, RawConstellation.mapRays_disjointUnion]
    rw [show (T₂.mapRays keepSelected).mapRays keepSelected = T₂.mapRays keepSelected from
      eraseUnselected_eraseUnselected T₂]
  have pRZ : ((Y.disjointUnion Z).disjointUnion T').PresentationEquiv (R.disjointUnion Z) :=
    (RawConstellation.disjointUnion_assoc Y Z T').trans
      (((RawConstellation.PresentationEquiv.refl Y).disjointUnion
        (RawConstellation.disjointUnion_comm Z T')).trans
        (RawConstellation.disjointUnion_assoc Y T' Z).symm)
  have hone : (E.disjointUnion Z).AtMostOnePartner selectStable := by
    rw [← hEZ]
    refine atMostOnePartner_eraseFree_iff.mpr (RawConstellation.AtMostOnePartner.of_presentationEquiv
      pRZ ((atMostOnePartner_iff_of_oneVariableForm_eq hYZT₁loc hYZT'loc eOV).mp ?_))
    exact (atMostOnePartner_iff_of_eraseUnselected_eq eEU).mp hb
  -- Finitely many classes, back from `S ⊎ Z`.
  have hsupp : ∃ N, (E.disjointUnion Z).SupportBelow N := by
    obtain ⟨⟨⟨⟨N₁, hN₁⟩, -⟩, -⟩, -⟩ := hY
    obtain ⟨⟨⟨⟨N₂, hN₂⟩, -⟩, -⟩, -⟩ := h₁
    obtain ⟨⟨⟨N₃, hN₃⟩, -⟩, -⟩ := hX₀
    obtain ⟨⟨⟨⟨N₄, hN₄⟩, -⟩, -⟩, -⟩ := h₂
    exact ⟨_, RawConstellation.SupportBelow.disjointUnion
      (SiteRelocation.supportBelow_mapRays (RawConstellation.SupportBelow.disjointUnion hN₁
        (SiteRelocation.supportBelow_mapRays (N := N₂) hN₂)))
      (RawConstellation.SupportBelow.disjointUnion hN₃ (SiteRelocation.supportBelow_mapRays hN₄))⟩
  have hEo : E.Objective := objective_eraseFree
    (RawConstellation.Objective.disjointUnion hYo (objective_oneVariableForm hT₁loc))
  have hpair : stableLocations.LinearPair selectStable L E Z :=
    ⟨selectStable_opClosed, stableLocations_colourSeparated, hEo,
      RawConstellation.Objective.disjointUnion hXo (objective_eraseUnselected hT₂loc), hsupp, hone,
      Locations.LocatedAt.disjointUnion hEloc hZloc⟩
  have hf : (E.disjointUnion Z).FiniteClasses selectStable :=
    (hpair.seesExecution_orthogonalFinClasses hMGU).mpr h1.1.2.2
  have hU₁ : stableLocations.UniverseAt selectStable linearBase L (E.disjointUnion Z) :=
    ⟨⟨hsupp, hone, hf⟩, Locations.LocatedAt.disjointUnion hEloc hZloc⟩
  -- Undo the erasure, `T₁♮` and `T₂°`.
  have hU₂ : stableLocations.UniverseAt selectStable linearBase L (R.disjointUnion Z) := by
    rw [← hEZ] at hU₁
    exact (universeAt_eraseFree_iff (Locations.LocatedAt.disjointUnion hRloc hZloc)).mp hU₁
  have hU₃ : stableLocations.UniverseAt selectStable linearBase L
      ((Y.disjointUnion (X.disjointUnion T₂)).disjointUnion T₁) :=
    (universeAt_iff_of_eraseUnselected_eq eEU).mpr
      ((universeAt_iff_of_oneVariableForm_eq hYZT₁loc hYZT'loc eOV).mpr
        (((pole _).congr pRZ).mpr hU₂))
  let rfl' := RawConstellation.PresentationEquiv.refl (σ := signature)
  exact ((pole _).congr ((RawConstellation.disjointUnion_comm _ T₁).trans
    (((rfl' T₁).disjointUnion (RawConstellation.disjointUnion_comm Y _)).trans
    (((rfl' T₁).disjointUnion (RawConstellation.disjointUnion_assoc X T₂ Y)).trans
    (((rfl' T₁).disjointUnion ((rfl' X).disjointUnion (RawConstellation.disjointUnion_comm T₂ Y))).trans
    (((rfl' T₁).disjointUnion (RawConstellation.disjointUnion_assoc X Y T₂).symm).trans
    (((rfl' T₁).disjointUnion (RawConstellation.disjointUnion_comm _ T₂)).trans
    (RawConstellation.disjointUnion_assoc T₁ T₂ _).symm))))))).mp hU₃

/-- **Execution into the par** (a reconstruction, linear base, counting classes, ray-injective
execution under `hMGU`). If `Z` passes every pair of tests of `D` and `G` at the sites of `D`,
`G` and a further set `M`, is objective with one variable in every ray, and consumes `M`, then
`Ex(Z) ∈ D ⅋ G`. For a pair `T₁ ⊎ T₂`, its colour erasure `T°` is objective and seen alike, and
#320's freezing on the input `Z` gives `O_L(Ex Z, T°)`; consumption puts `Ex(Z)` at `D`'s and
`G`'s sites. The pairs suffice, by the tri-orthogonal law
(`Locations.orthogonalIn_tensorIn_universeAt`). -/
theorem par_mem_of_testedAt {D G : IndexedBehaviour linearBase} (hDG : Apart D.sites G.sites)
    {Z : RawConstellation signature} {M : StableSite → Prop}
    (hZ : TestedAt (sitesUnion (sitesUnion D.sites G.sites) M) D G Z) (hZo : Z.Objective)
    (hZU : Z.OneVariable) (hcons : Consumes Z M) :
    (D.par G hDG).carrier (rayInjectiveExecutionRaw hMGU Z selectStable) := by
  have hZloc : stableLocations.LocatedAt (sitesUnion (sitesUnion D.sites G.sites) M) selectStable Z :=
    hZ.empty.2
  have hEloc : stableLocations.LocatedAt (sitesUnion D.sites G.sites) selectStable
      (rayInjectiveExecutionRaw hMGU Z selectStable) :=
    locatedAt_executionRaw_of_consumes hMGU hZU hZloc hcons
  have key : ∀ T₁ T₂, D.neg.carrier T₁ → G.neg.carrier T₂ →
      stableLocations.UniverseAt selectStable linearBase (sitesUnion D.sites G.sites)
        ((rayInjectiveExecutionRaw hMGU Z selectStable).disjointUnion (T₁.disjointUnion T₂)) := by
    intro T₁ T₂ h₁ h₂
    have hTloc : stableLocations.LocatedAt (sitesUnion D.sites G.sites) selectStable
        (T₁.disjointUnion T₂) :=
      Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono (fun _ => Or.inl) h₁.1.2)
        (Locations.LocatedAt.mono (fun _ => Or.inr) h₂.1.2)
    have h := ((pole _).congr (RawConstellation.disjointUnion_comm _ Z)).mp (hZ T₁ T₂ h₁ h₂)
    have h' := (universeAt_disjointUnion_eraseUnselected_iff Z _).mpr h
    have hF := Locations.OrthogonalLinearAt.executionRaw hMGU selectStable_opClosed
      stableLocations_colourSeparated hZo (objective_eraseUnselected hTloc) hZU h'
    exact (universeAt_disjointUnion_eraseUnselected_iff _ _).mp
      ⟨hF.1, Locations.LocatedAt.disjointUnion hEloc (locatedAt_eraseUnselected_iff.mpr hTloc)⟩
  have hE : stableLocations.UniverseAt selectStable linearBase (sitesUnion D.sites G.sites)
      (rayInjectiveExecutionRaw hMGU Z selectStable) :=
    ((pole _).congr ((RawConstellation.PresentationEquiv.refl _).disjointUnion
      (RawConstellation.disjointUnion_empty_left _) |>.trans
        (RawConstellation.disjointUnion_empty_right _))).mp
      (key _ _ (IndexedBehaviour.empty_mem baseUniverse_linearBase D.neg)
        (IndexedBehaviour.empty_mem baseUniverse_linearBase G.neg))
  show negAt linearBase (sitesUnion D.sites G.sites)
    (tensorAt linearBase D.sites G.sites (negAt linearBase D.sites D.carrier)
      (negAt linearBase G.sites G.carrier)) _
  unfold negAt tensorAt
  rw [Locations.orthogonalIn_tensorIn_universeAt (baseUniverse_linearConstellations selectStable)
    hDG (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => h.1) (fun _ h => h.1)]
  refine ⟨hE, ?_⟩
  rintro _ ⟨T₁, T₂, h₁, h₂, rfl⟩
  exact ((pole _).congr (RawConstellation.disjointUnion_comm _ _)).mp (key T₁ T₂ h₁ h₂)

/-- **The contextual cut of three pars** (a reconstruction, linear base, counting classes,
ray-injective execution under `hMGU`). Let `C₁`, `C₂`, `G`, `D` be indexed behaviours of the
linear base at pairwise apart sites, and `P ∈ C₁ ⅋ G`, `K ∈ C₁^⊥ ⅋ C₂`, `Q ∈ C₂^⊥ ⅋ D`, each
objective with one variable in every ray. If `P ⊎ K` and `(P ⊎ K) ⊎ Q` have at most one partner
for each ray, and `(P ⊎ K) ⊎ Q` consumes the sites of `C₁` and `C₂`, then
`Ex((P ⊎ K) ⊎ Q) ∈ D ⅋ G`. Two applications of `testedAt_disjointUnion`, the first with the
modus ponens on `K`, the second on `Q`, then `par_mem_of_testedAt`. No hypothesis on the tests:
they are arbitrary members of `G^⊥` and `D^⊥`. In use `K` is #312's cut wiring, a member of
`⟦A⟧^⊥ ⅋ ⟦A^⊥⟧^⊥` over a flip-closed basis realising every atomic axiom
(`DerivationCutContext`). -/
theorem cut_mem_of_three {C₁ C₂ G D : IndexedBehaviour linearBase}
    (h₁₂ : Apart C₁.sites C₂.sites) (h₁G : Apart C₁.sites G.sites) (h₁D : Apart C₁.sites D.sites)
    (h₂G : Apart C₂.sites G.sites) (h₂D : Apart C₂.sites D.sites) (hGD : Apart G.sites D.sites)
    {P K Q : RawConstellation signature} (hP : (C₁.par G h₁G).carrier P)
    (hK : (C₁.neg.par C₂ h₁₂).carrier K) (hQ : (C₂.neg.par D h₂D).carrier Q)
    (hPo : P.Objective) (hKo : K.Objective) (hQo : Q.Objective) (hKU : K.OneVariable)
    (hU : ((P.disjointUnion K).disjointUnion Q).OneVariable)
    (hPK : (P.disjointUnion K).AtMostOnePartner selectStable)
    (hPKQ : ((P.disjointUnion K).disjointUnion Q).AtMostOnePartner selectStable)
    (hcons : Consumes ((P.disjointUnion K).disjointUnion Q) (sitesUnion C₁.sites C₂.sites)) :
    (D.par G (fun ℓ h h' => hGD ℓ h' h)).carrier
      (rayInjectiveExecutionRaw hMGU ((P.disjointUnion K).disjointUnion Q) selectStable) := by
  have hQU : Q.OneVariable := fun r =>
    hU (r.relabel (RawConstellation.disjointUnion_odd (P.disjointUnion K) Q _))
  have h₁ := testedAt_disjointUnion hMGU (D := C₂) h₁G h₁₂ (fun ℓ h h' => h₂G ℓ h' h)
    (fun ℓ h h' => h.elim (fun h => h₁₂ ℓ h h') (fun h => h₂G ℓ h' h)) (fun _ => Or.inl)
    (fun _ => Or.inr) (testedAt_of_par h₁G hP) hK hPo hKo hKU hPK
  have h₂ := testedAt_disjointUnion hMGU (C := C₂) (G := G) (D := D) h₂G h₂D hGD
    (fun ℓ h h' => h.elim (fun h => h.elim (fun h => h₁D ℓ h h') (fun h => hGD ℓ h h'))
      (fun h => h₂D ℓ h h'))
    (fun _ => Or.inr) (fun _ h => .inl (.inr h)) h₁
    hQ (RawConstellation.Objective.disjointUnion hPo hKo) hQo hQU hPKQ
  refine par_mem_of_testedAt hMGU _ (h₂.mono ?_) (RawConstellation.Objective.disjointUnion
    (RawConstellation.Objective.disjointUnion hPo hKo) hQo) hU hcons
  intro ℓ h
  rcases h with ((h | h) | h) | h
  · exact .inr (.inl h)
  · exact .inl (.inr h)
  · exact .inr (.inr h)
  · exact .inl (.inl h)

end ModusPonens

end TranscendentalSyntax.MLL
