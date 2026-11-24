import Experiments.LocalisedStellar.Core
import TranscendentalSyntax.LocatedOneClassSoundness

/-!
# The localised stellar model: the basis, the connectives, placements and sequents

The interpretation of MLL formulas and sequents in the localised stellar model ((V0) in #58, C3),
over the rays, universe, orthogonality and negation of `LocalisedStellar.Core`, and the
interpretation-level half of the model's independence from the selection of colours.
`LocalisedStellar.Representation` fixes the vehicles that the interpretation is evaluated on and
relocates the model. Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in
the main library.

**Its contract here.**
- Item 7 [H2]. The basis at a leaf site `ℓ` (`basis i ℓ`): `Ωᵒ_i(ℓ) = ¬¬{[+ℓ(X)], [+ℓ(i·Y)]}`, the
  biorthogonal in `𝒰ᵒ_ℓ` of the generators (`generators`), one generic and one typed by the index
  `i·Y` (`indexTerm`). Occurrences of one atom at other sites are relocations of it
  (`LocalisedStellar.Representation`, `image_basis`), not the printed adapter of ES2022 Def 6.1.
  The generators are members (`generators_mem`); `∅` and every `[−ℓ(t)]` with `t` plain and
  unifying with `i·Y` are tests (`empty_test`, `oneRay_test`). A test is no star, or one star with
  one negative ray at `ℓ` whose payload unifies with `i·Y` (`test_side`); a member is one star with
  one positive ray at `ℓ` whose payload unifies with every plain payload that unifies with `i·Y`
  (`member_side_basis`). The bases at distinct sites are disjoint (`basis_disjoint`): Def 6.1's
  disjointness, at distinct sites only, which is all that Def 6.2's interpretation uses.
- Item 8 [H1]. The connectives, at an address `w`, with `L_A` the sites of `A` below `w`
  (`formulaSites`): `Xᵢ ↦ Ωᵒ_i(w)` and `Xᵢ^⊥ ↦ ¬_w Ωᵒ_i(w)`; `A ⊗ B ↦ (⟦A⟧ ⊙ ⟦B⟧)^⊥⊥`, both
  negations at `L_A ∪ L_B` (`tensor`); `A ⅋ B ↦ (¬_{L_A}⟦A⟧ ⊗ ¬_{L_B}⟦B⟧)^⊥` at `L_A ∪ L_B`, each
  operand negated at its own location (`par`, the local par; with the operands' negations taken in
  the joint universe the axiom is not sound: `wire_not_jointPar`, in
  `LocalisedStellar.SourceUniverse`). The interpretation is `interp`, and its tests are `tests`.
- Item 9. The sequents: `⟦⊢ C₁, …, Cₙ⟧ᵒ = (T₁ ⊙ ⋯ ⊙ Tₙ)^⊥` at the sequent's sites, with
  `Tₖ = ¬⟦Cₖ⟧` at `Cₖ`'s root placement (`sequent`, through `placed` and `placedTests`). This
  n-ary form is the definition. That it equals the iterated ⅋ is not claimed here:
  `LocalisedStellar.Associativity` proves it for two conclusions (`sequent_two`), and
  `LocalisedStellar.FormulaAssociativity` for every nonempty sequent and every bracketing of its
  root placement, under `hMGU` (`sequent_eq_iterPar`).
- Item 3, its interpretation-level half: for every selection of the site colours, the basis,
  connectives, tests, placements and sequents are those of the model (`basisFor_eq`, `tensorFor_eq`,
  `parFor_eq`, `interpFor_eq`, `testsFor_eq`, `placedTestsFor_eq`, `placedFor_eq`,
  `sequentFor_eq`).

The basic laws. Every interpretation is a negation in its own universe (`interp_eq_neg`), so its
members lie in the universe at the formula's sites (`interp_sub`), it is closed
(`neg_neg_interp`: `⟦C⟧^⊥⊥ = ⟦C⟧`) and membership does not see the presentation
(`interp_of_equiv`, `tests_of_equiv`, `placed_of_equiv`, `sequent_of_equiv`). Duality at one
address: `⟦C^⊥⟧ = ¬⟦C⟧` (`interp_dual`), and the tests of `C^⊥` are the members of `C`
(`tests_dual`). Def 5.14's hypotheses hold at every connective of the interpretation, in the
library's reading `PreBehaviour.Disjoint` (`tensor_operands_disjoint`, `par_operands_disjoint`,
`conclusions_disjoint`), and so in both readings of Def 3.15 (`LocalisedStellar.SourceUniverse`).

**The hypotheses and their support** (stated in full in `LocalisedStellar.Core`).
- H1, relative orthogonality per formula location, here in the local par: [98] Defs 20–26
  (Seiller, *Interaction graphs: multiplicatives*, APAL 163(12), 2012), a precedent, not a
  correspondence.
- H2, a relocation basis, here: [98] Def 52's locative tradition; it replaces Def 6.1's adapter.
- H3, the linear base and one-class counting, and H4, the site-ray representation, through the
  universe: a new restriction, and an encoding choice.

**Scope.** A localised, restricted reconstruction of ES2022's multiplicative connective formulas
(Defs 5.15–5.18 and 6.2), counting classes, on the library's ray-injective execution, #292's
linear base and stable sites. Not ES2022 as printed, and no equivalence with ES2022's semantics is
claimed. Only root placements are interpreted; Def 6.9's duplicate-pair reading is not treated.

**Not here.** The model's metatheory, in the modules that build on this one: soundness and identity
(`LocalisedStellar.Soundness`, `LocalisedStellar.Identity`); cut (`LocalisedStellar.Cut`, beside the
main library's execution theorems in `PolarisedCutExecution`), and the frozen cut of arbitrary
members (`LocalisedStellar.FrozenCut`, and through the wiring `LocalisedStellar.WiredCut`), with
the equality of composites (`LocalisedStellar.PlainSiteEquivalence`);
completeness (`LocalisedStellar.Completeness`, and on balanced sequents
`LocalisedStellar.BalancedCompleteness`);
the order of a placement, and a placement of one formula (`LocalisedStellar.Placements`); the rays
and the star partitions of the members of sequents, not only of vehicles
(`LocalisedStellar.SequentMembers`, `LocalisedStellar.SequentStarPartitions`), and the coverage of a
cut's leaves by them (`LocalisedStellar.Coverage`); the block decomposition and the associativity of
the connectives on formulas (`LocalisedStellar.BlockDecomposition`,
`LocalisedStellar.FormulaAssociativity`); and the counterexamples, to unrestricted cut
(`LocalisedStellar.Cut`), to associativity on arbitrary behaviours
(`LocalisedStellar.Associativity`), to completeness without balance
(`LocalisedStellar.BalancedCompleteness`), and those behind the hypothesis H1, where the
constructions fail outside the model's universe (`LocalisedStellar.SourceUniverse`). Statements of
the research probes `Probe/V0Objective.lean`, `Probe/V0Ident.lean`, `Probe/V0Associativity.lean`,
`Probe/V0Cut.lean`, `Probe/V0Contraction.lean` and `Probe/V0ColourSelection.lean` (branch
`research/c3-v0-completeness`, unchanged), under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The basis (item 7) -/

section Basis

/-- **The generators of the basis at `ℓ`**: the generic `[+ℓ(X)]` and the typed `[+ℓ(i·Y)]`. -/
def generators (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  fun Φ => Φ = oneRay true ℓ X ∨ Φ = oneRay true ℓ (dot (indexTerm i) X)

/-- **The basis `Ωᵒ_i(ℓ) = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥`**, in `𝒰ᵒ_ℓ`. -/
def basis (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  neg (· = ℓ) (neg (· = ℓ) (generators i ℓ))

theorem generators_universe {i : Nat} {ℓ : StableSite} :
    ∀ Φ, generators i ℓ Φ → Universe (· = ℓ) Φ := by
  rintro _ (rfl | rfl)
  · exact oneRay_universe plainTerm_X
  · exact oneRay_universe (plainTerm_indexX i)

/-- **The generators are members of the basis.** -/
theorem generators_mem {i : Nat} {ℓ : StableSite} : ∀ Φ, generators i ℓ Φ → basis i ℓ Φ :=
  PreBehaviour.subset_biorthogonalIn (fun _ _ => Orthogonal.symm) generators_universe

/-- **A test of the generators is a test of the basis** (`A^⊥ ⊆ A^⊥⊥⊥`). -/
theorem test_of_generatorsTest {i : Nat} {ℓ : StableSite} {a : RawConstellation signature}
    (h : neg (· = ℓ) (generators i ℓ) a) : neg (· = ℓ) (basis i ℓ) a :=
  ⟨h.1, fun _ hm => (hm.2 _ h).symm⟩

/-- **`[−ℓ(t)]` is a test of the generators** for every plain `t`, with any variables, that unifies
with `i·Y`. -/
theorem oneRay_generatorsTest {i : Nat} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t)
    (hu : Unifiable t (dot (indexTerm i) X)) : neg (· = ℓ) (generators i ℓ) (oneRay false ℓ t) := by
  refine ⟨oneRay_universe ht, fun ψ hψ => ?_⟩
  rcases hψ with rfl | rfl
  · exact orthogonal_pair (c := true) plainTerm_X ht (unifiable_X t)
  · exact orthogonal_pair (c := true) (plainTerm_indexX i) ht hu.symm

/-- **`[−ℓ(t)]` is a test of the basis** for every plain `t` unifying with `i·Y`. -/
theorem oneRay_test {i : Nat} {ℓ : StableSite} {t : Term signature} (ht : PlainTerm t)
    (hu : Unifiable t (dot (indexTerm i) X)) : neg (· = ℓ) (basis i ℓ) (oneRay false ℓ t) :=
  test_of_generatorsTest (oneRay_generatorsTest ht hu)

/-- **`∅` is a test of the generators**: each generator is one star, so one class alone. -/
theorem empty_generatorsTest {i : Nat} {ℓ : StableSite} :
    neg (· = ℓ) (generators i ℓ) (emptyConstellation signature) := by
  refine ⟨empty_universe _, fun ψ hψ => ?_⟩
  have hsc : ψ.SingleClass selectStable := by
    rcases hψ with rfl | rfl
    · exact oneRay_singleClass plainTerm_X
    · exact oneRay_singleClass (plainTerm_indexX i)
  exact ⟨(generators_universe ψ hψ).of_equiv (fun _ h => h)
      (RawConstellation.disjointUnion_empty_right ψ).symm,
    RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_empty_right ψ).symm hsc⟩

/-- **`∅` is a test of the basis.** -/
theorem empty_test {i : Nat} {ℓ : StableSite} :
    neg (· = ℓ) (basis i ℓ) (emptyConstellation signature) :=
  test_of_generatorsTest empty_generatorsTest

/-- **The bases at distinct sites are disjoint** (ES2022 Def 6.1's disjointness, at distinct sites),
in the library's reading `PreBehaviour.Disjoint`, for every selection and any atoms. -/
theorem basis_disjoint (i j : Nat) {ℓ ℓ' : StableSite} (hℓ : ℓ ≠ ℓ') (S : Bool → Nat → Prop) :
    PreBehaviour.Disjoint S (basis i ℓ) (basis j ℓ') :=
  disjoint_of_apart (fun _ h₁ h₂ => hℓ (h₁.symm.trans h₂)) (fun _ h => h.1.2) (fun _ h => h.1.2) S

end Basis

/-! ## The members and tests of the basis are one star with one special ray

`Side X ℓ c t r`: every star of `X` is at `r.1`; if present, it has the ray `c ℓ(t)` at `r`, its
only ray of sign `c`, and no ray of the other sign unifies with `t`. Every ray is located at `ℓ`.
With no star, the conditions are vacuous. -/

section Shapes

/-- **One star with one special ray `c ℓ(t)` at `r`**, or no star. -/
structure Side (X : RawConstellation signature) (ℓ : StableSite) (c : Bool) (t : Term signature)
    (r : Nat × Nat) : Prop where
  plain : PlainTerm t
  loc : Located (· = ℓ) X
  occ : ∀ k, (X k).isSome → k = r.1
  special : (X r.1).isSome → X.rayRef r.1 r.2 = some (siteRay c ℓ t)
  uniq : ∀ k p t', X.rayRef k p = some (siteRay c ℓ t') → (k, p) = r
  free : ∀ k p s, X.rayRef k p = some (siteRay (!c) ℓ s) → ¬ Unifiable t s

/-- **The shape of `Φ` from its orthogonality to `[∓ℓ(X)]`.** If `[∓ℓ(X)] ⊎ Φ` has bounded
support, at most one partner per ray and one class, and `Φ` is located at `ℓ`, then `Φ` has no
star, or one star with exactly one ray of sign `c`, linked to `∓ℓ(X)`, and no ray of the other sign
unifying with it. -/
theorem side_of_orth {c : Bool} {ℓ : StableSite} {Φ : RawConstellation signature} {N : Nat}
    (hloc : Located (· = ℓ) Φ)
    (hN : ((oneRay (!c) ℓ X).disjointUnion Φ).SupportBelow N)
    (hone : ((oneRay (!c) ℓ X).disjointUnion Φ).AtMostOnePartner selectStable)
    (hsc : ((oneRay (!c) ℓ X).disjointUnion Φ).SingleClass selectStable) :
    ∃ t r, Side Φ ℓ c t r := by
  let P := (oneRay (!c) ℓ X).disjointUnion Φ
  have hPloc : Located (· = ℓ) P := hloc.oneRay_union plainTerm_X
  have hone' := RawConstellation.atMostOnePartner_iff_refs.mp hone
  by_cases hex : ∃ k p t, Φ.rayRef k p = some (siteRay c ℓ t)
  · obtain ⟨k, p, t, hk⟩ := hex
    have ht : PlainTerm t := by
      rcases hloc _ _ _ hk with ⟨b, ℓ', t', -, ht', he⟩ | hp
      · rw [(siteRay_inj he).2.2]; exact ht'
      · exact absurd hp siteRay_not_plain
    have hspec : P.rayRef (2 * k + 1) p = some (siteRay c ℓ t) := by
      rw [rayRef_oneRay_union_odd]; exact hk
    have dgs : ∀ {t'}, PlainTerm t' → Dual selectStable (siteRay (!c) ℓ X) (siteRay c ℓ t') :=
      fun h' => (dual_siteRay_iff plainTerm_X h').mpr ⟨rfl, rfl, unifiable_X _⟩
    -- the rays of sign `c` in `P`
    have uniqP : ∀ (a : Nat × Nat) t', P.rayRef a.1 a.2 = some (siteRay c ℓ t') → PlainTerm t' →
        a = (2 * k + 1, p) := by
      intro a t' ha ht'
      rcases rayRef_oneRay_union ha with ⟨-, -, he⟩ | ⟨-, -⟩
      · exact absurd (siteRay_inj he).1 (by simp)
      · exact (hone' (0, 0) _ a _ _ _ rayRef_oneRay_union_zero hspec ha (dgs ht) (dgs ht')).symm
    have partnerP : ∀ (b : Nat × Nat) y, P.rayRef b.1 b.2 = some y →
        Dual selectStable (siteRay c ℓ t) y → b = (0, 0) := fun b y hb hd =>
      (hone' (2 * k + 1, p) _ _ _ _ _ hspec hb rayRef_oneRay_union_zero hd (dgs ht).symm)
    have linksP : ∀ a b, P.LinkedRefs selectStable a b →
        (a = (2 * k + 1, p) ∧ b = (0, 0)) ∨ (a = (0, 0) ∧ b = (2 * k + 1, p)) := by
      rintro a b ⟨x, y, hx, hy, hd⟩
      obtain ⟨c', ℓ', t1, t2, hℓ', -, ht1, ht2, rfl, rfl, -⟩ :=
        dual_located (hPloc _ _ _ hx) (hPloc _ _ _ hy) hd
      subst ℓ'
      by_cases hc : c' = c
      · subst hc
        have ha := uniqP a t1 hx ht1
        subst ha
        rw [hspec] at hx
        obtain ⟨-, -, rfl⟩ := siteRay_inj (Option.some.inj hx)
        exact .inl ⟨rfl, partnerP b _ hy hd⟩
      · rw [Bool.not_eq.mpr hc] at hy hd
        have hb := uniqP b t2 hy ht2
        subst hb
        rw [hspec] at hy
        obtain ⟨-, -, rfl⟩ := siteRay_inj (Option.some.inj hy)
        exact .inr ⟨partnerP a _ hx hd.symm, rfl⟩
    -- one substitution per star solves the links
    have hκ : P.LinksSolvedBySubstitutions selectStable
        (fun n => if n = 0 then fun _ => t else Term.var) := by
      intro i j s' s'' hd
      have hv : ∀ {i : Nat} (q : IndexedRay P i), (i, q.index.val) = (2 * k + 1, p) →
          q.value = siteRay c ℓ t := fun q hq => by
        have := q.rayRef_eq
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, hp⟩ := hq
        rw [hp, hspec] at this
        exact (Option.some.inj this).symm
      have hg : ∀ {i : Nat} (q : IndexedRay P i), (i, q.index.val) = (0, 0) →
          q.value = siteRay (!c) ℓ X := fun q hq => by
        have := q.rayRef_eq
        simp only [Prod.mk.injEq] at hq
        obtain ⟨rfl, hp⟩ := hq
        rw [hp, rayRef_oneRay_union_zero] at this
        exact (Option.some.inj this).symm
      rcases linksP (i, s'.index.val) (j, s''.index.val)
          ⟨_, _, s'.rayRef_eq, s''.rayRef_eq, hd⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hv s' h1, hg s'' h2]
        simp only [Prod.mk.injEq] at h1 h2
        rw [h1.1, h2.1, subst_underlying_siteRay _ _ _ ht,
          subst_underlying_siteRay _ _ _ plainTerm_X]
        simp only [show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, Term.subst_var]
        rfl
      · rw [hg s' h1, hv s'' h2]
        simp only [Prod.mk.injEq] at h1 h2
        rw [h1.1, h2.1, subst_underlying_siteRay _ _ _ ht,
          subst_underlying_siteRay _ _ _ plainTerm_X]
        simp only [show 2 * k + 1 ≠ 0 by omega, ↓reduceIte, Term.subst_var]
        rfl
    have hac := hone.dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions hN hκ hsc
    have hreach := ((hone.singleClass_iff_of_linksSolvedBySubstitutions hN hκ hac).mp hsc).2
    have closed : ∀ {n}, P.LinkReach selectStable 0 n → n = 0 ∨ n = 2 * k + 1 := fun h => by
      induction h with
      | refl => exact .inl rfl
      | tail _ hl ih =>
          obtain ⟨r, q, hd⟩ := hl
          rcases linksP (_, r.index.val) (_, q.index.val) ⟨_, _, r.rayRef_eq, q.rayRef_eq, hd⟩
            with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [Prod.mk.injEq] at h2; exact .inl h2.1
          · simp only [Prod.mk.injEq] at h2; exact .inr h2.1
    refine ⟨t, (k, p), ⟨ht, hloc, fun k' hk' => ?_, fun _ => hk, fun k' p' t' h' => ?_,
      fun k' p' s hs hu => ?_⟩⟩
    · have := closed (hreach ⟨0, rfl⟩ ⟨2 * k' + 1, isSome_oneRay_union_odd hk'⟩)
      simp only at this
      show k' = k
      omega
    · have hp' : PlainTerm t' := by
        rcases hloc _ _ _ h' with ⟨b, ℓ', t'', -, ht', he⟩ | hp
        · rw [(siteRay_inj he).2.2]; exact ht'
        · exact absurd hp siteRay_not_plain
      have := uniqP (2 * k' + 1, p') t' (by rw [rayRef_oneRay_union_odd]; exact h') hp'
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (by omega) this.2
    · have hps : PlainTerm s := by
        rcases hloc _ _ _ hs with ⟨b, ℓ', s', -, hs', he⟩ | hp
        · rw [(siteRay_inj he).2.2]; exact hs'
        · exact absurd hp siteRay_not_plain
      have hd : Dual selectStable (siteRay c ℓ t) (siteRay (!c) ℓ s) :=
        (dual_siteRay_iff ht hps).mpr ⟨by simp, rfl, hu⟩
      have := partnerP (2 * k' + 1, p') _ (by rw [rayRef_oneRay_union_odd]; exact hs) hd
      simp only [Prod.mk.injEq] at this
      omega
  · -- no ray of sign `c`: no link, so `Φ` has no star
    have hnd : ∀ (a b : Nat × Nat) (x y : Term signature), P.rayRef a.1 a.2 = some x →
        P.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y := by
      intro a b x y hx hy hd
      obtain ⟨c', ℓ', t1, t2, hℓ', -, -, -, rfl, rfl, -⟩ :=
        dual_located (hPloc _ _ _ hx) (hPloc _ _ _ hy) hd
      subst ℓ'
      have nc : ∀ (a : Nat × Nat) t', P.rayRef a.1 a.2 = some (siteRay c ℓ t') → False := by
        intro a t' ha
        rcases rayRef_oneRay_union ha with ⟨-, -, he⟩ | ⟨-, ha⟩
        · exact absurd (siteRay_inj he).1 (by simp)
        · exact hex ⟨_, _, _, ha⟩
      by_cases hc : c' = c
      · subst hc; exact nc a t1 hx
      · rw [Bool.not_eq.mpr hc] at hy
        exact nc b t2 hy
    have hocc := ((RawConstellation.singleClass_iff_of_noLink hnd hN).mp hsc).2
    have none : ∀ k, (Φ k).isSome → False := fun k hk => by
      have := hocc ⟨0, rfl⟩ ⟨2 * k + 1, isSome_oneRay_union_odd hk⟩
      simp at this
    refine ⟨X, (0, 0), ⟨plainTerm_X, hloc, fun k hk => (none k hk).elim,
      fun h => (none 0 h).elim, fun k p t' h => (none k (RawConstellation.isSome_of_rayRef h)).elim,
      fun k p s h => (none k (RawConstellation.isSome_of_rayRef h)).elim⟩⟩

/-- **The special ray unifies with every payload of the opposite sign that `Φ` passes.** -/
theorem unifiable_of_orth {c : Bool} {ℓ : StableSite} {Φ : RawConstellation signature}
    {t s : Term signature} {r : Nat × Nat} {N : Nat} (hS : Side Φ ℓ c t r) (hr : (Φ r.1).isSome)
    (hs : PlainTerm s) (hN : ((oneRay (!c) ℓ s).disjointUnion Φ).SupportBelow N)
    (hsc : ((oneRay (!c) ℓ s).disjointUnion Φ).SingleClass selectStable) : Unifiable s t := by
  refine Classical.byContradiction fun hu => ?_
  let P := (oneRay (!c) ℓ s).disjointUnion Φ
  have hPloc : Located (· = ℓ) P := hS.loc.oneRay_union hs
  have hnd : ∀ (a b : Nat × Nat) (x y : Term signature), P.rayRef a.1 a.2 = some x →
      P.rayRef b.1 b.2 = some y → ¬ Dual selectStable x y := by
    intro a b x y hx hy hd
    obtain ⟨c', ℓ', t1, t2, hℓ', -, -, -, rfl, rfl, h12⟩ :=
      dual_located (hPloc _ _ _ hx) (hPloc _ _ _ hy) hd
    subst ℓ'
    -- the ray of sign `c` is the special one, the other is `[∓ℓ(s)]` or a ray of `Φ`
    have key : ∀ (a b : Nat × Nat) t1 t2, P.rayRef a.1 a.2 = some (siteRay c ℓ t1) →
        P.rayRef b.1 b.2 = some (siteRay (!c) ℓ t2) → Unifiable t1 t2 → False := by
      intro a b t1 t2 ha hb h
      rcases rayRef_oneRay_union ha with ⟨-, -, he⟩ | ⟨-, ha⟩
      · exact absurd (siteRay_inj he).1 (by simp)
      have hq := hS.uniq _ _ _ ha
      have ht1 : t1 = t := by
        subst hq
        have e := hS.special hr
        simp only at e
        rw [e] at ha
        exact (siteRay_inj (Option.some.inj ha)).2.2.symm
      subst ht1
      rcases rayRef_oneRay_union hb with ⟨-, -, he⟩ | ⟨-, hb⟩
      · rw [(siteRay_inj he).2.2] at h; exact hu h.symm
      · exact hS.free _ _ _ hb h
    by_cases hc : c' = c
    · subst hc; exact key a b t1 t2 hx hy h12
    · rw [Bool.not_eq.mpr hc] at hy
      rw [Bool.eq_not_of_ne hc] at hx
      exact key b a t2 t1 hy hx h12.symm
  have hocc := ((RawConstellation.singleClass_iff_of_noLink hnd hN).mp hsc).2
  have := hocc ⟨0, rfl⟩ ⟨2 * r.1 + 1, isSome_oneRay_union_odd hr⟩
  simp at this

theorem Side.empty {Φ : RawConstellation signature} {ℓ : StableSite} {c : Bool}
    {t : Term signature} {r : Nat × Nat} (h : Side Φ ℓ c t r) (hne : ¬ (Φ r.1).isSome) :
    Side Φ ℓ c X r := by
  have none : ∀ k, ¬ (Φ k).isSome := fun k hk => hne (by rw [← h.occ k hk]; exact hk)
  exact ⟨plainTerm_X, h.loc, h.occ, fun h' => (hne h').elim,
    fun k _ _ h' => (none k (RawConstellation.isSome_of_rayRef h')).elim,
    fun k _ _ h' => (none k (RawConstellation.isSome_of_rayRef h')).elim⟩

/-- **The tests of the basis.** A test of `Ωᵒ_i(ℓ)` is a side with negative special ray `−ℓ(t)`:
no star, or one star whose one negative ray is `−ℓ(t)`, with `t` unifying with `i·Y`, and no
positive ray unifying with `t`. -/
theorem test_side {i : Nat} {ℓ : StableSite} {a : RawConstellation signature}
    (h : neg (· = ℓ) (basis i ℓ) a) :
    ∃ t r, Side a ℓ false t r ∧ ((a r.1).isSome → Unifiable (dot (indexTerm i) X) t) := by
  have h1 := h.2 _ (generators_mem _ (.inl rfl))
  have h2 := h.2 _ (generators_mem _ (.inr rfl))
  obtain ⟨t, r, hS⟩ := side_of_orth (c := false) h.1.2 h1.1.1.1.choose_spec h1.1.1.2.1 h1.2
  exact ⟨t, r, hS, fun hr => unifiable_of_orth (c := false) hS hr (plainTerm_indexX i)
    h2.1.1.1.choose_spec h2.2⟩

/-- **The members, from the tests of the generators.** A constellation of `𝒰ᵒ_ℓ` orthogonal to
every test of the generators is one star whose one positive ray `+ℓ(s)` unifies with every plain
`t` that unifies with `i·Y`, and no negative ray of it unifies with `s`. -/
theorem member_side_of {i : Nat} {ℓ : StableSite} {b : RawConstellation signature}
    (hb : Universe (· = ℓ) b)
    (htest : ∀ c, neg (· = ℓ) (generators i ℓ) c → Orthogonal (· = ℓ) c b) :
    ∃ s r, Side b ℓ true s r ∧ (b r.1).isSome ∧
      ∀ t, PlainTerm t → Unifiable t (dot (indexTerm i) X) → Unifiable t s := by
  have h1 := htest _ (oneRay_generatorsTest (i := i) (ℓ := ℓ) plainTerm_X (unifiable_X _))
  obtain ⟨s, r, hS⟩ := side_of_orth (c := true) hb.2 h1.1.1.1.choose_spec h1.1.1.2.1 h1.2
  have hne : (b r.1).isSome := by
    obtain ⟨⟨n, hn⟩⟩ := (htest _ (empty_generatorsTest (i := i) (ℓ := ℓ))).2.nonempty
    unfold RawConstellation.disjointUnion at hn
    by_cases hn2 : n % 2 = 0
    · simp [hn2, emptyConstellation] at hn
    · simp only [hn2, ↓reduceIte] at hn
      rw [← hS.occ _ hn]; exact hn
  exact ⟨s, r, hS, hne, fun t ht hu => unifiable_of_orth (c := true) hS hne ht
    (htest _ (oneRay_generatorsTest ht hu)).1.1.1.choose_spec
    (htest _ (oneRay_generatorsTest ht hu)).2⟩

/-- **The members of `¬¬Ωᵒ_i(ℓ)`.** -/
theorem member_side_neg_neg {i : Nat} {ℓ : StableSite} {b : RawConstellation signature}
    (h : neg (· = ℓ) (neg (· = ℓ) (basis i ℓ)) b) :
    ∃ s r, Side b ℓ true s r ∧ (b r.1).isSome ∧
      ∀ t, PlainTerm t → Unifiable t (dot (indexTerm i) X) → Unifiable t s :=
  member_side_of h.1 fun c hc => h.2 c (test_of_generatorsTest hc)

/-- **The members of the basis `Ωᵒ_i(ℓ)`.** -/
theorem member_side_basis {i : Nat} {ℓ : StableSite} {b : RawConstellation signature}
    (h : basis i ℓ b) :
    ∃ s r, Side b ℓ true s r ∧ (b r.1).isSome ∧
      ∀ t, PlainTerm t → Unifiable t (dot (indexTerm i) X) → Unifiable t s :=
  member_side_of h.1 fun c hc => h.2 c hc

end Shapes

/-! ## The connectives and the interpretation of formulas (item 8) -/

section Formulas

/-- **The tensor** `(A ⊙ B)^⊥⊥`, both negations in `𝒰ᵒ` at `L₁ ∪ L₂`. -/
def tensor (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) : PreBehaviour signature :=
  neg (sitesUnion L₁ L₂) (neg (sitesUnion L₁ L₂) (A.pretensor B))

/-- **The local par** `(¬_{L₁}A ⊗ ¬_{L₂}B)^⊥` at `L₁ ∪ L₂`: each operand negated at its own
location (H1). -/
def par (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) : PreBehaviour signature :=
  neg (sitesUnion L₁ L₂) (tensor L₁ L₂ (neg L₁ A) (neg L₂ B))

/-- **The interpretation `⟦C⟧ᵒ_w` of a formula at the address `w`.** -/
def interp : Formula → SequentVertex → PreBehaviour signature
  | .atom i, w => basis i (.address w)
  | .negAtom i, w => neg (addressSite w) (basis i (.address w))
  | .tensor a b, w => tensor (formulaSites a (child w .left)) (formulaSites b (child w .right))
      (interp a (child w .left)) (interp b (child w .right))
  | .par a b, w => par (formulaSites a (child w .left)) (formulaSites b (child w .right))
      (interp a (child w .left)) (interp b (child w .right))

/-- **The tests of `⟦C⟧ᵒ_w`**: its negation at the formula's sites. -/
def tests (C : Formula) (w : SequentVertex) : PreBehaviour signature :=
  neg (formulaSites C w) (interp C w)

theorem interp_par (a b : Formula) (w : SequentVertex) :
    interp (.par a b) w = par (formulaSites a (child w .left)) (formulaSites b (child w .right))
      (interp a (child w .left)) (interp b (child w .right)) := rfl

/-- **Every interpretation is a negation** in its own universe. -/
theorem interp_eq_neg : ∀ (C : Formula) (w : SequentVertex), ∃ Z : PreBehaviour signature,
    (∀ Φ, Z Φ → Universe (formulaSites C w) Φ) ∧ interp C w = neg (formulaSites C w) Z
  | .atom _, _ => ⟨_, fun _ h => h.1, rfl⟩
  | .negAtom _, _ => ⟨_, fun _ h => h.1, rfl⟩
  | .tensor _ _, _ => ⟨_, fun _ h => h.1, rfl⟩
  | .par _ _, _ => ⟨_, fun _ h => h.1, rfl⟩

/-- **The members of `⟦C⟧ᵒ_w` lie in `𝒰ᵒ` at the formula's sites.** -/
theorem interp_sub (C : Formula) (w : SequentVertex) :
    ∀ Φ, interp C w Φ → Universe (formulaSites C w) Φ := by
  obtain ⟨Z, -, e⟩ := interp_eq_neg C w
  rw [e]
  exact fun _ h => h.1

/-- **`⟦C⟧^⊥⊥ = ⟦C⟧`.** -/
theorem neg_neg_interp (C : Formula) (w : SequentVertex) :
    neg (formulaSites C w) (neg (formulaSites C w) (interp C w)) = interp C w := by
  obtain ⟨Z, hZ, e⟩ := interp_eq_neg C w
  rw [e]
  exact neg_neg_neg _ _ hZ

/-- **Membership of an interpretation does not see the presentation.** -/
theorem interp_of_equiv {C : Formula} {w : SequentVertex} {Φ Φ' : RawConstellation signature}
    (h : interp C w Φ) (e : Φ.PresentationEquiv Φ') : interp C w Φ' := by
  obtain ⟨Z, -, eZ⟩ := interp_eq_neg C w
  rw [eZ] at h ⊢
  exact neg_of_equiv h e

theorem tests_of_equiv {C : Formula} {w : SequentVertex} {Φ Φ' : RawConstellation signature}
    (h : tests C w Φ) (e : Φ.PresentationEquiv Φ') : tests C w Φ' :=
  neg_of_equiv h e

/-- **Duality at one address: `⟦C^⊥⟧_w = ¬⟦C⟧_w`**, an equality of pre-behaviours of `𝒰ᵒ`, by
induction on `C` with `A^⊥⊥⊥ = A^⊥`. -/
theorem interp_dual : ∀ (C : Formula) (w : SequentVertex), interp C.dual w = tests C w
  | .atom _, _ => rfl
  | .negAtom i, w => (neg_neg_interp (.atom i) w).symm
  | .tensor a b, w => by
      have ha := interp_dual a (child w .left)
      have hb := interp_dual b (child w .right)
      unfold tests at ha hb
      show neg (sitesUnion (formulaSites a.dual _) (formulaSites b.dual _))
          (tensor (formulaSites a.dual _) (formulaSites b.dual _)
            (neg (formulaSites a.dual _) (interp a.dual _))
            (neg (formulaSites b.dual _) (interp b.dual _))) =
        neg (sitesUnion _ _) (tensor _ _ (interp a _) (interp b _))
      rw [ha, hb, formulaSites_dual, formulaSites_dual, neg_neg_interp, neg_neg_interp]
  | .par a b, w => by
      have ha := interp_dual a (child w .left)
      have hb := interp_dual b (child w .right)
      unfold tests at ha hb
      show tensor (formulaSites a.dual _) (formulaSites b.dual _) (interp a.dual _)
          (interp b.dual _) =
        neg (sitesUnion _ _) (neg (sitesUnion _ _) (tensor _ _ _ _))
      rw [ha, hb, formulaSites_dual, formulaSites_dual]
      unfold tensor
      rw [neg_neg_neg _ _ fun _ h => h.1]

/-- **The tests of the dual are the members**: `tests C^⊥ w = ⟦C⟧_w`. -/
theorem tests_dual (C : Formula) (w : SequentVertex) : tests C.dual w = interp C w := by
  unfold tests
  rw [interp_dual, formulaSites_dual]
  unfold tests
  rw [neg_neg_interp]

/-- **The members of `C` are the tests of `C^⊥`.** -/
theorem interp_eq_tests_dual (C : Formula) (w : SequentVertex) :
    interp C w = tests C.dual w :=
  (tests_dual C w).symm

/-- **Def 5.14 at every tensor of the interpretation**: its operands are disjoint, in the
library's reading, for every selection. -/
theorem tensor_operands_disjoint (a b : Formula) (w : SequentVertex) (S : Bool → Nat → Prop) :
    PreBehaviour.Disjoint S (interp a (child w .left)) (interp b (child w .right)) :=
  disjoint_of_apart (formulaSites_apart a b w) (fun Φ h => (interp_sub a _ Φ h).2)
    (fun Φ h => (interp_sub b _ Φ h).2) S

/-- **Def 5.14 at every par**: the operands of the tensor it builds, the negations at the
premises' sites, are disjoint too. -/
theorem par_operands_disjoint (a b : Formula) (w : SequentVertex) (S : Bool → Nat → Prop) :
    PreBehaviour.Disjoint S (neg (formulaSites a (child w .left)) (interp a (child w .left)))
      (neg (formulaSites b (child w .right)) (interp b (child w .right))) :=
  disjoint_of_apart (formulaSites_apart a b w) (fun _ h => h.1.2) (fun _ h => h.1.2) S

/-- **Two conclusions of a sequent have apart sites.** -/
theorem roots_apart (C C' : Formula) {k k' : Nat} (hk : k ≠ k') :
    Apart (formulaSites C (k, [])) (formulaSites C' (k', [])) := fun _ h₁ h₂ =>
  hk ((index_of_below (formulaSites_below C _ h₁)).symm.trans
    (index_of_below (formulaSites_below C' _ h₂)))

/-- **Def 5.14 for the conclusions of a sequent**: the interpretations of two conclusions are
disjoint, and so are their tests. -/
theorem conclusions_disjoint (C C' : Formula) {k k' : Nat} (hk : k ≠ k')
    (S : Bool → Nat → Prop) :
    PreBehaviour.Disjoint S (interp C (k, [])) (interp C' (k', [])) ∧
      PreBehaviour.Disjoint S (tests C (k, [])) (tests C' (k', [])) :=
  ⟨disjoint_of_apart (roots_apart C C' hk) (fun Φ h => (interp_sub C _ Φ h).2)
      (fun Φ h => (interp_sub C' _ Φ h).2) S,
    disjoint_of_apart (roots_apart C C' hk) (fun _ h => h.1.2) (fun _ h => h.1.2) S⟩

end Formulas

/-! ## Placements and sequents (item 9) -/

section Sequents

/-- **The tests of a placement**: the pre-tensor of the tests of its formulas, ending with `∅`. -/
def placedTests : Placement → PreBehaviour signature
  | [] => fun Φ => Φ = emptyConstellation signature
  | (C, w) :: Θ => (tests C w).pretensor (placedTests Θ)

/-- **The interpretation of a placement**: the negation, at the placement's sites, of the
pre-tensor of the tests of its formulas, the n-ary par. -/
def placed (Θ : Placement) : PreBehaviour signature :=
  neg (placedSites Θ) (placedTests Θ)

/-- **The interpretation `⟦⊢ Γ⟧ᵒ` of a sequent**: its formulas at their root placement. -/
def sequent (Γ : List Formula) : PreBehaviour signature :=
  placed (rootPlacement Γ 0)

theorem sequent_eq (Γ : List Formula) :
    sequent Γ = neg (placedSites (rootPlacement Γ 0)) (placedTests (rootPlacement Γ 0)) := rfl

theorem placed_of_equiv {Θ : Placement} {Φ Φ' : RawConstellation signature} (h : placed Θ Φ)
    (e : Φ.PresentationEquiv Φ') : placed Θ Φ' :=
  neg_of_equiv h e

/-- **Membership of `⟦⊢ Γ⟧ᵒ` does not see the presentation.** -/
theorem sequent_of_equiv {Γ : List Formula} {Φ Φ' : RawConstellation signature} (h : sequent Γ Φ)
    (e : Φ.PresentationEquiv Φ') : sequent Γ Φ' :=
  neg_of_equiv h e

end Sequents

/-! ## The selection is immaterial: the interpretation level (item 3) -/

section Selection

variable {S : Bool → Nat → Prop}

/-- **The basis for the selection `S`.** -/
def basisFor (S : Bool → Nat → Prop) (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  negFor S (· = ℓ) (negFor S (· = ℓ) (generators i ℓ))

theorem basisFor_eq (hS : SelectsSites S) (i : Nat) (ℓ : StableSite) :
    basisFor S i ℓ = basis i ℓ := by
  unfold basisFor basis
  rw [negFor_eq hS]

/-- **The tensor for the selection `S`.** -/
def tensorFor (S : Bool → Nat → Prop) (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    PreBehaviour signature :=
  negFor S (sitesUnion L₁ L₂) (negFor S (sitesUnion L₁ L₂) (A.pretensor B))

theorem tensorFor_eq (hS : SelectsSites S) (L₁ L₂ : StableSite → Prop)
    (A B : PreBehaviour signature) : tensorFor S L₁ L₂ A B = tensor L₁ L₂ A B := by
  unfold tensorFor tensor
  rw [negFor_eq hS]

/-- **The local par for the selection `S`.** -/
def parFor (S : Bool → Nat → Prop) (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    PreBehaviour signature :=
  negFor S (sitesUnion L₁ L₂) (tensorFor S L₁ L₂ (negFor S L₁ A) (negFor S L₂ B))

theorem parFor_eq (hS : SelectsSites S) (L₁ L₂ : StableSite → Prop)
    (A B : PreBehaviour signature) : parFor S L₁ L₂ A B = par L₁ L₂ A B := by
  unfold parFor par
  simp only [tensorFor_eq hS, negFor_eq hS]

/-- **The interpretation for the selection `S`**, clause by clause `interp`. -/
def interpFor (S : Bool → Nat → Prop) : Formula → SequentVertex → PreBehaviour signature
  | .atom i, w => basisFor S i (.address w)
  | .negAtom i, w => negFor S (addressSite w) (basisFor S i (.address w))
  | .tensor a b, w => tensorFor S (formulaSites a (child w .left))
      (formulaSites b (child w .right)) (interpFor S a (child w .left))
      (interpFor S b (child w .right))
  | .par a b, w => parFor S (formulaSites a (child w .left)) (formulaSites b (child w .right))
      (interpFor S a (child w .left)) (interpFor S b (child w .right))

/-- **Item 3: the interpretation is the same**, for every formula at every address. -/
theorem interpFor_eq (hS : SelectsSites S) :
    ∀ (C : Formula) (w : SequentVertex), interpFor S C w = interp C w
  | .atom i, _ => basisFor_eq hS i _
  | .negAtom i, w => by
      show negFor S _ (basisFor S i _) = neg _ (basis i _)
      rw [negFor_eq hS, basisFor_eq hS]
  | .tensor a b, w => by
      show tensorFor S _ _ (interpFor S a _) (interpFor S b _) =
        tensor _ _ (interp a _) (interp b _)
      rw [tensorFor_eq hS, interpFor_eq hS a, interpFor_eq hS b]
  | .par a b, w => by
      show parFor S _ _ (interpFor S a _) (interpFor S b _) = par _ _ (interp a _) (interp b _)
      rw [parFor_eq hS, interpFor_eq hS a, interpFor_eq hS b]

/-- **The tests for the selection `S`.** -/
def testsFor (S : Bool → Nat → Prop) (C : Formula) (w : SequentVertex) : PreBehaviour signature :=
  negFor S (formulaSites C w) (interpFor S C w)

theorem testsFor_eq (hS : SelectsSites S) (C : Formula) (w : SequentVertex) :
    testsFor S C w = tests C w := by
  unfold testsFor tests
  rw [negFor_eq hS, interpFor_eq hS]

/-- **The tests of a placement for the selection `S`.** -/
def placedTestsFor (S : Bool → Nat → Prop) : Placement → PreBehaviour signature
  | [] => fun Φ => Φ = emptyConstellation signature
  | (C, w) :: Θ => (testsFor S C w).pretensor (placedTestsFor S Θ)

theorem placedTestsFor_eq (hS : SelectsSites S) :
    ∀ Θ : Placement, placedTestsFor S Θ = placedTests Θ
  | [] => rfl
  | (C, w) :: Θ => by
      show (testsFor S C w).pretensor (placedTestsFor S Θ) =
        (tests C w).pretensor (placedTests Θ)
      rw [testsFor_eq hS, placedTestsFor_eq hS Θ]

/-- **The interpretation of a placement for the selection `S`.** -/
def placedFor (S : Bool → Nat → Prop) (Θ : Placement) : PreBehaviour signature :=
  negFor S (placedSites Θ) (placedTestsFor S Θ)

theorem placedFor_eq (hS : SelectsSites S) (Θ : Placement) : placedFor S Θ = placed Θ := by
  unfold placedFor placed
  rw [negFor_eq hS, placedTestsFor_eq hS]

/-- **`⟦⊢ Γ⟧ᵒ` for the selection `S`.** -/
def sequentFor (S : Bool → Nat → Prop) (Γ : List Formula) : PreBehaviour signature :=
  placedFor S (rootPlacement Γ 0)

/-- **Item 3: the sequent behaviours are the same** for every selection of the site colours, all
colours among them (ES2022's default). -/
theorem sequentFor_eq (hS : SelectsSites S) (Γ : List Formula) : sequentFor S Γ = sequent Γ :=
  placedFor_eq hS _

end Selection

end TranscendentalSyntax.MLL.LocalisedStellar
