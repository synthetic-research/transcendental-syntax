import Experiments.CaseTyped.ContextualSharing
import Experiments.CaseTyped.ContextualCutsProofs
import Experiments.CaseTyped.ContextualSufficiencyFullTable

/-!
# R_c⁺: the sharing under actual cut, the proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense (role
X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the generated statements of
`CaseTyped.ContextualSharing`, after the review of #572 (6187045648), next research item 3, and the
review of #571 (7409005871). Every declaration is in the namespace `ContextualSharing`, and no
statement or definition of any module is changed here. **All six generated statements are proved
as stated, and none was found false: item 1, `distinctVariants`, `sharingBridge` and
`presentsSharing`; item 2, `sharingCongruence` and `compositesEquivalent`; item 3,
`compositeEntries`. The stronger congruence that the review asks to prove or refute holds.**

**What it proves.**
- *1. The sharing and presentation equivalence*:
  - *no duplicate variants* (`distinctVariants_holds`): every block is nonempty, a guard having a
    closed value of `A` as an instance (`exists_value_of_mem`); two blocks at distinct positions
    are disjoint, a common closed value unifying the two guards (`not_unifiable_of_ne`); and a
    variant of a star renames its guard, whose block is the same (`unifiable_rename_iff`), so
    shared;
  - *the bridge* (`sharingBridge_holds`): (⇒) is #571's `presentationEquivalent_of_sharing`. It
    builds the occurrence bijection from the two inclusions of the sets of star variants: each star
    of `l` is a variant of some star of `l'`, a choice, and conversely; the two maps are mutually
    inverse because no two stars of one arrow of the fragment are variants, which it proves by
    `unifiable_rename`, a guard unifying with its renaming, against the fragment's non-unifiable
    guards. That is `distinctVariants`' third part, read syntactically. (⇐) holds for every two
    lists (`sharing_eq_of_presentationEquivalent`): an equivalence of presentations sends each
    occurrence to one whose star is a variant of it;
  - *representative invariance* (`presentsSharing_holds`): two presentations of one constellation
    are equivalent presentations of each other, through it.
- *2. The congruence*:
  - *mutual instances are variants* (`exists_perm_of_undo`): if `ν₂` gives two terms back from
    their instances under `ν₁`, one permutation renames both to those instances, `ν₁` sending
    their variables to variables injectively;
  - *the principal case of a renamed pair* (`starEntry_principalCase`): renamings `ρ` of a star of
    the first factor and `μ` of one of the second carry a principal unifier `(σ, τ)` of the pair to
    a unifier `(σρ⁻¹, τμ⁻¹)` of the renamed pair, and back; principal unifiers factoring through
    each other (`principalUnifier_factor`), the two principal cases are instances of each other, so
    variants: one star up to renaming;
  - *the congruence* (`sharingCongruence_holds`): every presentation of every composite has the
    principal cases of the unifiable pairs, one per pair (#572's `presents_principalCases`), and
    one sharing on each side pairs the stars, keeping unifiability
    (`CaseTyped.unifiable_rename_iff`) and the principal cases up to renaming;
  - *the actual-cut transport* (`compositesEquivalent_holds`): two composites' presentations are in
    the fragment with one sharing, so equivalent (#571's `presentationEquivalent_of_sharing`), and
    so are the composites, through them.
- *3. The entries after one composition* (`compositeEntries_holds`): the presentations of the two
  composites are arrows of the fragment at `A → C` with one sharing, so #571's
  `splitOrVarPointEntries_holds` gives their agreement in entry support and in `⊥1` on sets of
  entries at every test of `SplitOrVarPointTestClass A C`; and a constellation has its
  presentation's entries against every test (`presents_entries`), so the composites agree too. One
  composition step only: a chained form follows the same way, each composite's presentations being
  again arrows of the fragment, and is not stated.

**Source contract.** The statements are `CaseTyped.ContextualSharing`'s; its source contract is
theirs. The facts used, none changed:
- #564 (`CaseTyped.ContextualSufficiencyProofs`): `occurs_caseStars` (l. 175); #566
  (`CaseTyped.ContextualSufficiencyKernels`): `unifiable_rename_iff`, `starEntry_eq_iff`,
  `not_unifiable_of_ne` and `exists_value_of_mem` (ll. 172, 197, 281 and 312); #571
  (`CaseTyped.ContextualSufficiencyFullTable`): `presentationEquivalent_of_sharing` and
  `splitOrVarPointEntries_holds` (ll. 746 and 891); #572
  (`CaseTyped.ContextualCutsProofs`): `eq_var_of_subst_eq_var`, `principalUnifier_factor`,
  `starAt_caseStars`, `positionsOccurrences`, `presents_principalCases`, `inFragment_of_presents`
  and `exists_presents` (ll. 169, 177, 578, 585, 624, 675 and 768).
- Terms: `CaseTyped.unifiable_rename_iff` (`CaseTyped.ErasureInvariance`, l. 260);
  `LocalisedStellar.unifiable_ground_iff` and `LocalisedStellar.Term.subst_var_of_subst_subst`
  (`LocalisedStellar.InstanceTerms`, ll. 131 and 141); `ground_of_isValue` (`CaseTyped.Grounding`,
  l. 561); `VariablePermutation.exists_extending` (`TranscendentalSyntax.Syntax`, l. 230);
  `Term.subst_rename` (`TranscendentalSyntax.RayDuality`, l. 93); `Term.subst_congr_hasVar`
  (`TranscendentalSyntax.TermVariables`, l. 93); `Term.rename_eq_subst`, `Term.varList`,
  `Term.mem_varList` and `Term.hasVar_of_mem_varList`
  (`TranscendentalSyntax.PartialExecutionFragment`, ll. 95, 225, 229 and 236).
- Presentations and entries: `RawConstellation.PresentationEquiv.refl`, `symm` and `trans`
  (`TranscendentalSyntax.ConstellationIdentity`, ll. 380, 383 and 388);
  `RawConstellation.PresentationEquiv.disjointUnion` (`TranscendentalSyntax.ConstellationUnion`,
  l. 149); `rayInjectiveExecutionEntries_presentationEquiv`
  (`TranscendentalSyntax.ExecutionEntries`, l. 256).

**What is not claimed.** Nothing beyond the statements: the sharing is no compression and no
solution to the interface problem, and its congruence is the library's identity of constellations
respected by the actual cut on the fragment; no category or quotient by it; no converse or full
abstraction. The raw observations stay apart from `P_sh`, and `≃_c` stays the equality for
functional substitution. One composition step only: a chained form follows the same way, and is not
stated. No closure of B1.5 or of C3; nothing at N; nothing about HoTT, dependent types or identity
types.

**Choices made here.**
- *Disjointness through the blocks*, as `distinctVariants` states it: the blocks' nonemptiness and
  disjointness give the absence of duplicates, the reading the review names; #571's proof of the
  bridge reads the same fact through the guards' non-unification.
- *(⇐) of the bridge for every two lists*, as a support lemma, so that representative invariance
  needs no fragment.
- *The congruence through the principal cases*, #572's reading of every presentation, and not
  through a transport of the cut along the factors' equivalences of presentations, which would read
  the execution again.
- *Mutual instances for a pair of terms* (`exists_perm_of_undo`): the argument of
  `LocalisedStellar.variantOn_of_instanceOn`, which reads tuples on sites, written for the guard and
  the output of one star.
- *The entries at the composites through their presentations* (`presents_entries`), the content
  of #572's calibration's private `entries_eq`, which no module can import.
- *A private helper*, `sharing_le_of_principalCases`, one inclusion of the congruence.

**Choice.** `Classical.choice` is in five of the ten public declarations: `distinctVariants_holds`
and `sharingBridge_holds`, through `caseConditions_of_inFragment` and #571's chosen bijection;
`sharingCongruence_holds`, `compositesEquivalent_holds` and `compositeEntries_holds`, through
`CompositeExecution`, the presentations' bijections and the entries; and `presents_entries`,
through the entries. Choice-free: `sharing_eq_of_presentationEquivalent`, `presentsSharing_holds`,
`exists_perm_of_undo` and `starEntry_principalCase`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated, proved:
`distinctVariants_holds` (G0.exhaustive, given S0.*); `sharingBridge_holds` (G1.eqc, given S0.*);
`presentsSharing_holds` (G1.comp, given S0.*); `sharingCongruence_holds` and
`compositesEquivalent_holds` (G1.comp, given S0.* and S1.wire); `compositeEntries_holds` (G1.comp,
given S0.*, S1.wire and L.hMGU). Support, proved: `sharing_eq_of_presentationEquivalent` and
`presents_entries` (S0.interface); `exists_perm_of_undo` (S0.pres); `starEntry_principalCase`
(S0.exec). The private helper has no row.

**Imports.** `CaseTyped.ContextualSharing`, the statements; `CaseTyped.ContextualCutsProofs`, for
#572's presentations of composites, and through it #564's and #566's lemmas, the regime's terms and
the library's presentations and entries; `CaseTyped.ContextualSufficiencyFullTable`, for #571's
`presentationEquivalent_of_sharing` and `splitOrVarPointEntries_holds`. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSharing

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyKernels
  ContextualSufficiencyFull ContextualSufficiencyFullTable ContextualCuts

/-! ## 1. The sharing and presentation equivalence -/

section Bridge

/-- **Equivalent presentations have one sharing** (support; ledger S0.interface): for every two
lists, an equivalence of presentations of their constellations sends the occurrence of each star to
one whose star is a variant of it (`starAt_caseStars`), so each star up to renaming of one list is
one of the other's. The direction (⇐) of the bridge; no fragment is needed. No choice. -/
theorem sharing_eq_of_presentationEquivalent {l l' : Cases}
    (h : (caseStars l).PresentationEquivalent (caseStars l')) : sharing l = sharing l' := by
  have key : ∀ {l l' : Cases}, (caseStars l).PresentationEquiv (caseStars l') →
      ∀ s, sharing l s → sharing l' s := by
    rintro l l' e s ⟨p, hp, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    let o := e.occurrence.forward ((positionsOccurrences l).forward ⟨k, hk⟩)
    have hv := (e.star ((positionsOccurrences l).forward ⟨k, hk⟩)).variant
    rw [starAt_caseStars, starAt_caseStars] at hv
    exact ⟨_, List.getElem_mem (occurs_caseStars.mp o.property), Quotient.sound hv⟩
  obtain ⟨e⟩ := h
  funext s
  exact propext ⟨key e s, key e.symm s⟩

/-- **No duplicate variants in the fragment, proved** (generated; ledger G0.exhaustive, given S0.*;
the statement `distinctVariants`): a guard's block holds a closed value of `A`, an instance of the
guard (`exists_value_of_mem`); a closed value in two blocks at distinct positions would unify the
two guards (`not_unifiable_of_ne`); and a variant of a star renames its guard by a permutation,
which keeps its closed instances (`unifiable_rename_iff`), so the two blocks share the nonempty one.
Choice: through `caseConditions_of_inFragment`. -/
theorem distinctVariants_holds : distinctVariants := by
  intro A B l hf
  have hne : ∀ p ∈ l, ∃ c, blockOf A p.1 c := fun p hp => by
    obtain ⟨c, hc, σ, hσ⟩ := exists_value_of_mem hf hp
    exact ⟨c, hc, (LocalisedStellar.unifiable_ground_iff (ground_of_isValue hc)).mpr ⟨σ, hσ⟩⟩
  have hdisj : ∀ (k k' : Nat) (p p' : Term signature × Term signature), l[k]? = some p →
      l[k']? = some p' → k ≠ k' → ∀ c, ¬ (blockOf A p.1 c ∧ blockOf A p'.1 c) := by
    rintro k k' p p' hk hk' hkk c ⟨⟨hc, hu⟩, -, hu'⟩
    obtain ⟨σ', hσ'⟩ := (LocalisedStellar.unifiable_ground_iff (ground_of_isValue hc)).mp hu'
    exact not_unifiable_of_ne hf hk hk' hkk hσ' (ground_of_isValue hc) hu
  refine ⟨hne, hdisj, fun k k' p p' hk hk' he => ?_⟩
  obtain ⟨ρ, h1, -⟩ := starEntry_eq_iff.mp he
  obtain ⟨c, hc, hu⟩ := hne p (List.mem_of_getElem? hk)
  have hu' : LocalisedStellar.Unifiable p'.1 c := by
    rw [← h1]
    exact (ContextualSufficiencyKernels.unifiable_rename_iff (ground_of_isValue hc) ρ).mpr hu
  by_cases hkk : k = k'
  · exact hkk
  · exact absurd ⟨⟨hc, hu⟩, hc, hu'⟩ (hdisj k k' p p' hk hk' hkk c)

/-- **The bridge, proved** (generated; ledger G1.eqc, given S0.*; the statement `sharingBridge`):
(⇒) is #571's `presentationEquivalent_of_sharing`, whose occurrence bijection inverts the two
inclusions of the sets of star variants, no two stars of one arrow being variants; (⇐) is
`sharing_eq_of_presentationEquivalent`. Choice: through #571's chosen bijection and variant maps. -/
theorem sharingBridge_holds : sharingBridge := fun _ _ _ _ hf hf' =>
  ⟨presentationEquivalent_of_sharing hf hf', sharing_eq_of_presentationEquivalent⟩

/-- **Representative invariance, proved** (generated; ledger G1.comp, given S0.*; the statement
`presentsSharing`): two presentations of one constellation are equivalent presentations of each
other through it (`PresentationEquiv.symm`, `PresentationEquiv.trans`), so they have one sharing
(`sharing_eq_of_presentationEquivalent`). No choice. -/
theorem presentsSharing_holds : presentsSharing := by
  rintro E n n' ⟨e⟩ ⟨e'⟩
  exact sharing_eq_of_presentationEquivalent ⟨e.symm.trans e'⟩

end Bridge

/-! ## 2. The congruence -/

section Congruence

/-- **Mutual instances of two terms are variants of them** (support; ledger S0.pres): if `ν₂` undoes
`ν₁` on `G` and on `T`, then `ν₁` sends each variable of `G` and `T` to a variable, injectively
(`LocalisedStellar.Term.subst_var_of_subst_subst`, `eq_var_of_subst_eq_var`), and that partial
bijection extends to a permutation (`VariablePermutation.exists_extending`), one for both terms.
The argument of `LocalisedStellar.variantOn_of_instanceOn`, for a pair of terms. No choice. -/
theorem exists_perm_of_undo {ν₁ ν₂ : Nat → Term signature} {G T : Term signature}
    (hG : Term.subst ν₂ (Term.subst ν₁ G) = G) (hT : Term.subst ν₂ (Term.subst ν₁ T) = T) :
    ∃ π : VariablePermutation, Term.rename π.forward G = Term.subst ν₁ G ∧
      Term.rename π.forward T = Term.subst ν₁ T := by
  -- `ν₂` undoes `ν₁` at every variable of `G` and `T`
  have undo : ∀ x, G.HasVar x ∨ T.HasVar x → Term.subst ν₂ (ν₁ x) = .var x := by
    rintro x (hx | hx)
    · exact LocalisedStellar.Term.subst_var_of_subst_subst hG x hx
    · exact LocalisedStellar.Term.subst_var_of_subst_subst hT x hx
  -- so `ν₁` sends each of them to a variable
  let r : Nat → Nat := fun x => match ν₁ x with
    | .var y => y
    | .app _ _ => x
  have hr : ∀ x, G.HasVar x ∨ T.HasVar x → ν₁ x = .var (r x) := by
    intro x hx
    obtain ⟨y, hy⟩ := eq_var_of_subst_eq_var (undo x hx)
    simp only [r, hy]
  let L : List (Nat × Nat) := (G.varList ++ T.varList).map fun x => (x, r x)
  have hmem : ∀ q ∈ L, ∃ x, (G.HasVar x ∨ T.HasVar x) ∧ q = (x, r x) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨x, .inl (Term.hasVar_of_mem_varList hx), rfl⟩
    · exact ⟨x, .inr (Term.hasVar_of_mem_varList hx), rfl⟩
  obtain ⟨π, hπ⟩ := VariablePermutation.exists_extending L (by
    intro p hp q hq
    obtain ⟨x, hx, rfl⟩ := hmem p hp
    obtain ⟨y, hy, rfl⟩ := hmem q hq
    constructor
    · rintro rfl
      rfl
    · intro e
      change r x = r y at e
      have ex := undo x hx
      have ey := undo y hy
      rw [hr x hx, e] at ex
      rw [hr y hy] at ey
      exact Term.var.inj (ex.symm.trans ey))
  have hπx : ∀ x, x ∈ G.varList ++ T.varList → G.HasVar x ∨ T.HasVar x →
      Term.var (π.forward x) = ν₁ x := fun x hx hv => by
    rw [hr x hv, hπ (x, r x) (List.mem_map.mpr ⟨x, hx, rfl⟩)]
  refine ⟨π, ?_, ?_⟩
  · rw [Term.rename_eq_subst]
    exact Term.subst_congr_hasVar _ _ fun x hx =>
      hπx x (List.mem_append_left _ (Term.mem_varList hx)) (.inl hx)
  · rw [Term.rename_eq_subst]
    exact Term.subst_congr_hasVar _ _ fun x hx =>
      hπx x (List.mem_append_right _ (Term.mem_varList hx)) (.inr hx)

/-- **The principal case of a renamed pair is a renaming of the principal case** (support; ledger
S0.exec): for cases `p, p₁` of one star up to renaming, `q, q₁` of one star up to renaming, a
principal unifier `(σ, τ)` of `p`'s output and `q`'s guard and one `(σ₁, τ₁)` of `p₁`'s and `q₁`'s,
the cases `(σgₚ, τt_q)` and `(σ₁gₚ₁, τ₁t_q₁)` are one star up to renaming. With `ρ` renaming `p` to
`p₁` and `μ` renaming `q` to `q₁`, `(σ₁ρ, τ₁μ)` unifies `p`'s output and `q`'s guard and factors
through `(σ, τ)` by some `ν₁`, and `(σρ⁻¹, τμ⁻¹)` unifies `p₁`'s and `q₁`'s and factors through
`(σ₁, τ₁)` by some `ν₂` (`principalUnifier_factor`); so the second case is `ν₁` of the first, which
`ν₂` gives back, and mutual instances are variants (`exists_perm_of_undo`). No choice. -/
theorem starEntry_principalCase {p p₁ q q₁ : Term signature × Term signature}
    (hp : starEntry p = starEntry p₁) (hq : starEntry q = starEntry q₁)
    {σ τ σ₁ τ₁ : Nat → Term signature} (h : PrincipalUnifier p.2 q.1 σ τ)
    (h₁ : PrincipalUnifier p₁.2 q₁.1 σ₁ τ₁) :
    starEntry (Term.subst σ p.1, Term.subst τ q.2) =
      starEntry (Term.subst σ₁ p₁.1, Term.subst τ₁ q₁.2) := by
  obtain ⟨ρ, hρ1, hρ2⟩ := starEntry_eq_iff.mp hp
  obtain ⟨μ, hμ1, hμ2⟩ := starEntry_eq_iff.mp hq
  -- `(σ₁ρ, τ₁μ)` unifies `p`'s output and `q`'s guard, so factors through `(σ, τ)`
  have e₁ : Term.subst (fun x => σ₁ (ρ.forward x)) p.2 =
      Term.subst (fun y => τ₁ (μ.forward y)) q.1 := by
    rw [← Term.subst_rename p.2 ρ.forward σ₁, ← Term.subst_rename q.1 μ.forward τ₁, hρ2, hμ1]
    exact h₁.1
  obtain ⟨ν₁, hν₁σ, hν₁τ⟩ := principalUnifier_factor h e₁
  -- `(σρ⁻¹, τμ⁻¹)` unifies `p₁`'s output and `q₁`'s guard, so factors through `(σ₁, τ₁)`
  have e₂ : Term.subst (fun x => σ (ρ.backward x)) p₁.2 =
      Term.subst (fun y => τ (μ.backward y)) q₁.1 := by
    rw [← hρ2, ← hμ1, Term.subst_rename, Term.subst_rename]
    simp only [ρ.leftInv, μ.leftInv]
    exact h.1
  obtain ⟨ν₂, hν₂σ, hν₂τ⟩ := principalUnifier_factor h₁ e₂
  -- the second case is `ν₁` of the first
  have hG₁ : Term.subst σ₁ p₁.1 = Term.subst ν₁ (Term.subst σ p.1) := by
    rw [← hρ1, Term.subst_rename]
    exact hν₁σ p.1
  have hT₁ : Term.subst τ₁ q₁.2 = Term.subst ν₁ (Term.subst τ q.2) := by
    rw [← hμ2, Term.subst_rename]
    exact hν₁τ q.2
  -- and `ν₂` gives the first back
  have hG : Term.subst ν₂ (Term.subst ν₁ (Term.subst σ p.1)) = Term.subst σ p.1 := by
    rw [← hG₁, ← hν₂σ, ← hρ1, Term.subst_rename]
    simp only [ρ.leftInv]
  have hT : Term.subst ν₂ (Term.subst ν₁ (Term.subst τ q.2)) = Term.subst τ q.2 := by
    rw [← hT₁, ← hν₂τ, ← hμ2, Term.subst_rename]
    simp only [μ.leftInv]
  obtain ⟨π, hπG, hπT⟩ := exists_perm_of_undo hG hT
  exact starEntry_eq_iff.mpr ⟨π, hπG.trans hG₁.symm, hπT.trans hT₁.symm⟩

/-- One sharing's inclusion between two presentations with principal cases (a private helper): a
case of `n` is the principal case of a unifiable pair `(k, j)` of `l` and `m`; the stars `k` of `l`
and `j` of `m` have partners in `l'` and `m'`, up to renaming, whose output and guard unify
(`CaseTyped.unifiable_rename_iff`); that pair's case in `n'` is a renaming of `n`'s
(`starEntry_principalCase`). -/
private theorem sharing_le_of_principalCases {l l' m m' n n' : Cases}
    (hsl : sharing l = sharing l') (hsm : sharing m = sharing m')
    (π : IndexBijection (Fin n.length) {kj : Nat × Nat // UnifiablePair l m kj})
    (hπ : ∀ i : Fin n.length, PrincipalCase l m (π.forward i).1 n[(i : Nat)])
    (π' : IndexBijection (Fin n'.length) {kj : Nat × Nat // UnifiablePair l' m' kj})
    (hπ' : ∀ i : Fin n'.length, PrincipalCase l' m' (π'.forward i).1 n'[(i : Nat)]) :
    ∀ s, sharing n s → sharing n' s := by
  rintro s ⟨r, hr, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨p, q, σ, τ, hp, hq, hpu, hrc⟩ := hπ ⟨i, hi⟩
  obtain ⟨p₁, hp₁, hpe⟩ := Eq.mp (congrFun hsl _) ⟨p, List.mem_of_getElem? hp, rfl⟩
  obtain ⟨q₁, hq₁, hqe⟩ := Eq.mp (congrFun hsm _) ⟨q, List.mem_of_getElem? hq, rfl⟩
  obtain ⟨k₁, hk₁⟩ := List.mem_iff_getElem?.mp hp₁
  obtain ⟨j₁, hj₁⟩ := List.mem_iff_getElem?.mp hq₁
  -- the partners' output and guard unify
  have hu₁ : UnifiablePair l' m' (k₁, j₁) := by
    obtain ⟨ρ, -, hρ2⟩ := starEntry_eq_iff.mp hpe
    obtain ⟨μ, hμ1, -⟩ := starEntry_eq_iff.mp hqe
    refine ⟨p₁, q₁, hk₁, hj₁, ?_⟩
    rw [← hρ2, ← hμ1]
    exact (CaseTyped.unifiable_rename_iff ρ μ p.2 q.1).mpr ⟨σ, τ, hpu.1⟩
  -- their case in `n'`
  let i₁ := π'.backward ⟨(k₁, j₁), hu₁⟩
  obtain ⟨p₂, q₂, σ₁, τ₁, hp₂, hq₂, hpu₁, hrc₁⟩ := hπ' i₁
  rw [π'.rightInv] at hp₂ hq₂
  rw [hk₁] at hp₂
  rw [hj₁] at hq₂
  obtain rfl := Option.some.inj hp₂
  obtain rfl := Option.some.inj hq₂
  refine ⟨n'[(i₁ : Nat)], List.getElem_mem i₁.isLt, ?_⟩
  rw [hrc, hrc₁]
  exact starEntry_principalCase hpe hqe hpu hpu₁

/-- **The sharing is a congruence for composition, proved** (generated; ledger G1.comp, given S0.*
and S1.wire; the statement `sharingCongruence`): every presentation of every composite has the
principal cases of the unifiable pairs, one per pair (`presents_principalCases`); with one sharing
on each side, each case of one is a renaming of a case of the other, and conversely
(`sharing_le_of_principalCases`, `starEntry_principalCase`). Choice: through `CompositeExecution`
and the presentations' bijections. -/
theorem sharingCongruence_holds : sharingCongruence := by
  intro A B C l l' m m' hl hl' hm hm' hsl hsm b b' E E' hE hE' n n' hn hn'
  obtain ⟨π, hπ⟩ := presents_principalCases hl hm hE hn
  obtain ⟨π', hπ'⟩ := presents_principalCases hl' hm' hE' hn'
  funext s
  exact propext ⟨sharing_le_of_principalCases hsl hsm π hπ π' hπ' s,
    sharing_le_of_principalCases hsl.symm hsm.symm π' hπ' π hπ s⟩

/-- **The actual-cut transport, proved** (generated; ledger G1.comp, given S0.* and S1.wire; the
statement `compositesEquivalent`): each composite has a presentation (`exists_presents`), in the
fragment at `A → C` (`inFragment_of_presents`); the two presentations have one sharing
(`sharingCongruence_holds`), so equivalent constellations (#571's
`presentationEquivalent_of_sharing`); and the composites are equivalent presentations through them
(`PresentationEquiv.trans`, `PresentationEquiv.symm`). Choice: through `CompositeExecution` and
#571's chosen bijection. -/
theorem compositesEquivalent_holds : compositesEquivalent := by
  intro A B C l l' m m' hl hl' hm hm' hsl hsm b b' E E' hE hE'
  obtain ⟨n, hn⟩ := exists_presents hl hm hE
  obtain ⟨n', hn'⟩ := exists_presents hl' hm' hE'
  obtain ⟨f⟩ := presentationEquivalent_of_sharing (inFragment_of_presents hl hm hE hn)
    (inFragment_of_presents hl' hm' hE' hn')
    (sharingCongruence_holds A B C l l' m m' hl hl' hm hm' hsl hsm b b' E E' hE hE' n n' hn hn')
  obtain ⟨e⟩ := hn
  obtain ⟨e'⟩ := hn'
  exact ⟨(e.trans f).trans e'.symm⟩

end Congruence

/-! ## 3. The entries after one composition -/

section Entries

/-- **A constellation has its presentation's entries against every test** (support; ledger
S0.interface): an equivalence of presentations extends to the unions with any test
(`PresentationEquiv.disjointUnion`), and equivalent presentations have the same entries
(`rayInjectiveExecutionEntries_presentationEquiv`). The content of a private helper of #572's
calibration, `entries_eq`, which no module can import. Choice: through the entries. -/
theorem presents_entries {E : RawConstellation signature} {n : Cases} (hn : Presents E n)
    (hMGU : HMGU) (Asel : Bool → Nat → Prop) (X : RawConstellation signature) :
    rayInjectiveExecutionEntries hMGU (E.disjointUnion X) Asel =
      rayInjectiveExecutionEntries hMGU ((caseStars n).disjointUnion X) Asel := by
  obtain ⟨e⟩ := hn
  exact rayInjectiveExecutionEntries_presentationEquiv hMGU
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl X))

/-- **After one composition, the entries agree over `SplitOrVarPointTestClass`, proved**
(generated; ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement `compositeEntries`): every
presentation of either composite is an arrow of the fragment at `A → C`
(`inFragment_of_presents`), the two have one sharing (`sharingCongruence_holds`), so #571's
`splitOrVarPointEntries_holds` gives their agreement in entry support and in `⊥1` on sets of
entries at every test of the class; and the composites have their presentations' entries
(`presents_entries`), each having a presentation (`exists_presents`). Choice: through
`CompositeExecution` and the entries. -/
theorem compositeEntries_holds : compositeEntries := by
  intro A B C l l' m m' hl hl' hm hm' hsl hsm Asel hA hMGU b b' E E' hE hE' X hX
  have hpres : ∀ n n', Presents E n → Presents E' n' →
      AgreeEntries hMGU Asel (caseStars n) (caseStars n') X ∧
        AgreeOne hMGU Asel (caseStars n) (caseStars n') X := by
    intro n n' hn hn'
    have hs := sharingCongruence_holds A B C l l' m m' hl hl' hm hm' hsl hsm b b' E E' hE hE' n n'
      hn hn'
    have hf := inFragment_of_presents hl hm hE hn
    have hf' := inFragment_of_presents hl' hm' hE' hn'
    obtain ⟨hent, hone⟩ := splitOrVarPointEntries_holds A C Asel hA hMGU
    exact ⟨hent n n' hf hf' hs X hX, hone n n' hf hf' hs X hX⟩
  refine ⟨?_, hpres⟩
  obtain ⟨n, hn⟩ := exists_presents hl hm hE
  obtain ⟨n', hn'⟩ := exists_presents hl' hm' hE'
  obtain ⟨hent, hone⟩ := hpres n n' hn hn'
  refine ⟨fun s => ?_, ?_⟩
  · rw [presents_entries hn hMGU Asel X, presents_entries hn' hMGU Asel X]
    exact hent s
  · unfold AgreeOne OrthogonalOne
    rw [presents_entries hn hMGU Asel X, presents_entries hn' hMGU Asel X]
    exact hone

end Entries

end ContextualSharing

end TranscendentalSyntax.MLL.CaseTyped
