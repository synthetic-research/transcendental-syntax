import Experiments.CaseTyped.ContextualSufficiencyProofs

/-!
# R_c⁺: positive B1.5, the census of the observations and the kernels, proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves statements of
`CaseTyped.ContextualSufficiency` that #564 stated and left targets, after the review of #557
(review 6177802951), item 5: positive B1.5 for the case-defined arrows presented by lists of
two-ray stars, over B18's sequent tests with a closed input point and the co-point `∅` or `ε`. Each
proof has the name that the statement's docstring gives, in the namespace `ContextualSufficiency`;
every other declaration is in the namespace `ContextualSufficiencyKernels`. No statement or
definition of any module is changed. **Status: `observationCensus`, `orthogonalOneKernel`,
`rootsKernel` and `finConstant` are proved, as stated, and none was found false.**

**What it proves.**
- *Closed matching and renamings* (`unifiable_rename_iff`, `unifiable_rename`): a guard and its
  variant under a permutation of the variables match the same closed terms, and unify.
- *The census's entries up to renaming* (`starEntry_eq_iff`, `guardEntry_eq_iff`,
  `eq_of_outputEntry_eq`): a variant of `[+i(g), −o(t)]` keeps each ray's sign and site, so it is a
  renaming of the guard and the output at once; a variant of `[+i(g)]` is a renaming of `g`; and a
  closed output is its own only variant.
- *The census, read at a test* (`exists_matched`, `exists_unmatched`, `matched_of_length_one`,
  `exists_value_of_mem`, `not_unifiable_of_ne`, `exists_unmatchedValue`, `subst_output_eq`): one
  star matches each closed value, and with two stars or more another is unmatched; every block is
  nonempty, so each star is unmatched at a value of another's block; and the matched output does not
  depend on the matcher, the case being determinate.
- *The observations* (`observationCensus_holds`): from the census of the classes (#564's
  `classCensus_holds`) and of the entries (`entryCensus_holds`). The classes are in bijection with
  the stars, so `⊥1` counting classes holds exactly at one star and `⊥fin` always. The matched entry
  and an unmatched one differ in size (`1` against `2` at `∅`, `0` against `1` at `ε`), so `⊥1` on
  sets of entries holds exactly at one star. Every ray is coloured, so `Roots` is the empty star
  (#561's `roots_eq_empty`): `⊥R` in both readings holds exactly at one star against `ε`, where the
  one entry is `[]`, and never against `∅`, where an entry is the output `[−o(f c)]`.
- *The kernels of `⊥1`, `⊥R` and `⊥fin`* (`orthogonalOneKernel_holds`, `rootsKernel_holds`,
  `finConstant_holds`): read off the census of the observations at one test. Two arrows agree in
  `⊥1`, in both readings, exactly when both or neither have one star; in `⊥R`, in both readings,
  always against `∅`, and against `ε` exactly when both or neither have one star; and every arrow
  is `⊥fin`-orthogonal to every test.

**Where `HMGU` enters.** Only where an entry is read, through #564's `entryCensus_holds`.

**Source contract.** The statements are `CaseTyped.ContextualSufficiency`'s (#564), from the review
of #557 (review 6177802951), item 5; their source contract is theirs. The facts used: from #564
(`CaseTyped.ContextualSufficiencyProofs`): `classCensus_holds`, `entryCensus_holds`,
`caseConditions_of_inFragment`, `hasColour_union` and `supportBelow_union` (ll. 1714, 1727, 432, 318
and 325); from #561 (`CaseTyped.BoundaryTestCensusProofs`): `roots_eq_empty` (l. 1260); from #557
(`CaseTyped.ConstantSplitCensusProofs`): `not_singleEntry_of_two` (l. 1125). From the main library:
`OrthogonalOneClasses.orthogonalOne`, `OrthogonalRoots.orthogonalOne` and
`OrthogonalRootsClasses.orthogonalRoots` (`TranscendentalSyntax.Orthogonality`, ll. 280, 295 and
285); `RawStar.Variant` and `UnorderedAlphaStar` (`TranscendentalSyntax.ConstellationIdentity`,
ll. 233 and 266); `UnorderedAlphaStar.size` (`TranscendentalSyntax.CyclicCovers`, l. 85);
`Term.subst_rename` (`TranscendentalSyntax.RayDuality`, l. 93); `Term.rename_eq_subst`
(`TranscendentalSyntax.PartialExecutionFragment`, l. 95); `Term.rename_eq_self`
(`TranscendentalSyntax.ExecutionOneVariable`, l. 89); `Term.subst_congr_hasVar` and
`Term.ground_iff_forall_not_hasVar` (`TranscendentalSyntax.TermVariables`, ll. 93 and 110);
`FreeTermLifts.subst_eq_subst_iff` (`TranscendentalSyntax.FreeTermLifts`, l. 320). From R00:
`siteRay_inj` and `subst_eq_self_of_ground` (`LocalisedStellar.Core`, l. 491;
`LocalisedStellar.TestFrames`, l. 112). From R_c⁺: `exists_closedSorted_gen`
(`CaseTyped.NegativeGuardProofs`, l. 254), `isValue_subst_of_closedSorted` and `ground_of_isValue`
(`CaseTyped.Grounding`, ll. 1284 and 561).

**What is not claimed.** Anything beyond the statements proved: the fragment of list presentations,
the test class with `∅` and `ε`, and selections of both boundary sites' colours. No universal
property at the finer observation; no closure of B1.5 or of C3; nothing about HoTT, dependent or
identity types; nothing at N.

**Choices made here.**
- *The entries are told apart by their sizes*, the number of rays, which variants share.
- *A star unmatched at a value is found in another star's block*, a closed instance of its guard
  under a closed sorted substitution, the generated types being inhabited.

**Choice.** The class carrier depends on `Classical.choice`, through the library's correctness
(`SourceDiagram.correct2022`), and so do the entries. As the axiom probe reports, it is in
`observationCensus_holds`, through the carrier, and so in `orthogonalOneKernel_holds`,
`rootsKernel_holds` and `finConstant_holds`; and in `exists_matched`, `exists_unmatched`,
`matched_of_length_one`, `exists_value_of_mem`, `not_unifiable_of_ne`, `exists_unmatchedValue` and
`subst_output_eq`, through #564's `caseConditions_of_inFragment`. The terms and the entries up to
renaming rest on `propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`observationCensus_holds`, `orthogonalOneKernel_holds` and `rootsKernel_holds` (G1.eqc, given S0.*
and L.hMGU), and `finConstant_holds` (G1.eqc, given S0.*). Support, proved: the terms and the
entries up to renaming, and the census read at a test (S0.exec). The private helpers have no rows.

**Imports.** `CaseTyped.ContextualSufficiencyProofs`, for #564's census and the statements; through
it #561's and #557's lemmas, the main library's execution and orthogonality, and the regime's
definitions.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualSufficiencyKernels

open ContextualSufficiency ConstantSplitCensus BoundaryTestCensus

/-! ## Closed matching and renamings -/

section Terms

/-- A closed term is unified with a pattern by matching it (a private helper; #564's
`unifiable_iff_subst` is private). -/
private theorem unifiable_iff_subst {g c : Term signature} (hc : Term.Ground c) :
    LocalisedStellar.Unifiable g c ↔ ∃ σ, Term.subst σ g = c := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [LocalisedStellar.subst_eq_self_of_ground hc] at e
    exact ⟨α, e⟩
  · rintro ⟨σ, e⟩
    exact ⟨σ, Term.var, by rw [Term.subst_var]; exact e⟩

/-- A substitution after a renaming, undone (a private helper). -/
private theorem subst_rename_backward (σ : Nat → Term signature) (ρ : VariablePermutation)
    (t : Term signature) :
    Term.subst (fun x => σ (ρ.backward x)) (Term.rename ρ.forward t) = Term.subst σ t := by
  rw [Term.subst_rename]
  exact congrArg (Term.subst · t) (funext fun x => congrArg σ (ρ.leftInv x))

/-- **Matching a closed term does not see a renaming of the pattern** (support; ledger S0.exec): a
guard and its variant under a permutation of the variables unify with the same closed terms. No
choice. -/
theorem unifiable_rename_iff {g c : Term signature} (hc : Term.Ground c)
    (ρ : VariablePermutation) :
    LocalisedStellar.Unifiable (Term.rename ρ.forward g) c ↔ LocalisedStellar.Unifiable g c := by
  rw [unifiable_iff_subst hc, unifiable_iff_subst hc]
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨fun x => σ (ρ.forward x), by rw [← Term.subst_rename]; exact h⟩
  · rintro ⟨σ, h⟩
    exact ⟨fun x => σ (ρ.backward x), by rw [subst_rename_backward]; exact h⟩

/-- **A pattern unifies with its renamings** (support; ledger S0.exec): `g` and `gρ`, by sending the
variables of `g` to their names under `ρ`. No choice. -/
theorem unifiable_rename (ρ : Nat → Nat) (g : Term signature) :
    LocalisedStellar.Unifiable g (Term.rename ρ g) :=
  ⟨fun x => .var (ρ x), Term.var, by rw [Term.subst_var, Term.rename_eq_subst]⟩

end Terms

/-! ## The census's entries up to renaming -/

section Entries

/-- **Two of DT's stars are one entry exactly when one renaming sends the guard and the output to
the other's** (support; ledger S0.exec): a variant of `[+i(g), −o(t)]` keeps each ray's sign and
site, so it sends the guard ray to the guard ray and the output ray to the output ray. No choice. -/
theorem starEntry_eq_iff {p p' : Term signature × Term signature} :
    starEntry p = starEntry p' ↔ ∃ ρ : VariablePermutation,
      Term.rename ρ.forward p.1 = p'.1 ∧ Term.rename ρ.forward p.2 = p'.2 := by
  constructor
  · intro h
    obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
    refine ⟨ρ, ?_, ?_⟩
    · have h0 := hρ ⟨0, Nat.zero_lt_two⟩
      change LocalisedStellar.siteRay true (rootSite 0) (Term.rename ρ.forward p.1) =
        (if (π.forward ⟨0, Nat.zero_lt_two⟩).val = 0 then
          LocalisedStellar.siteRay true (rootSite 0) p'.1
        else LocalisedStellar.siteRay false (rootSite 1) p'.2) at h0
      split at h0
      · exact (LocalisedStellar.siteRay_inj h0).2.2
      · exact absurd (LocalisedStellar.siteRay_inj h0).1 (by decide)
    · have h1 := hρ ⟨1, Nat.one_lt_two⟩
      change LocalisedStellar.siteRay false (rootSite 1) (Term.rename ρ.forward p.2) =
        (if (π.forward ⟨1, Nat.one_lt_two⟩).val = 0 then
          LocalisedStellar.siteRay true (rootSite 0) p'.1
        else LocalisedStellar.siteRay false (rootSite 1) p'.2) at h1
      split at h1
      · exact absurd (LocalisedStellar.siteRay_inj h1).1 (by decide)
      · exact (LocalisedStellar.siteRay_inj h1).2.2
  · rintro ⟨ρ, h1, h2⟩
    refine Quotient.sound ⟨IndexBijection.identity _, ρ, fun i => ?_⟩
    show Term.rename ρ.forward (if i.val = 0 then LocalisedStellar.siteRay true (rootSite 0) p.1
        else LocalisedStellar.siteRay false (rootSite 1) p.2) =
      if i.val = 0 then LocalisedStellar.siteRay true (rootSite 0) p'.1
        else LocalisedStellar.siteRay false (rootSite 1) p'.2
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi, ite_eq_left hi]
      show LocalisedStellar.siteRay true (rootSite 0) (Term.rename ρ.forward p.1) = _
      rw [h1]
    · rw [ite_eq_right hi, ite_eq_right hi]
      show LocalisedStellar.siteRay false (rootSite 1) (Term.rename ρ.forward p.2) = _
      rw [h2]

/-- **Two guard entries are one exactly when a renaming sends one guard to the other** (support;
ledger S0.exec). No choice. -/
theorem guardEntry_eq_iff {g g' : Term signature} :
    guardEntry g = guardEntry g' ↔ ∃ ρ : VariablePermutation, Term.rename ρ.forward g = g' := by
  constructor
  · intro h
    obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
    have h0 := hρ ⟨0, Nat.one_pos⟩
    change LocalisedStellar.siteRay true (rootSite 0) (Term.rename ρ.forward g) =
      LocalisedStellar.siteRay true (rootSite 0) g' at h0
    exact ⟨ρ, (LocalisedStellar.siteRay_inj h0).2.2⟩
  · rintro ⟨ρ, h⟩
    refine Quotient.sound ⟨IndexBijection.identity _, ρ, fun _ => ?_⟩
    show LocalisedStellar.siteRay true (rootSite 0) (Term.rename ρ.forward g) = _
    rw [h]
    rfl

/-- **A closed output is its own only variant** (support; ledger S0.exec): `[−o(v)]` and `[−o(v')]`
are one entry only for `v = v'`, a renaming fixing the closed `v`. No choice. -/
theorem eq_of_outputEntry_eq {v v' : Term signature} (hv : Term.Ground v)
    (h : outputEntry v = outputEntry v') : v = v' := by
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 := hρ ⟨0, Nat.one_pos⟩
  change LocalisedStellar.siteRay false (rootSite 1) (Term.rename ρ.forward v) =
    LocalisedStellar.siteRay false (rootSite 1) v' at h0
  rw [Term.rename_eq_self fun x hx => absurd hx (Term.ground_iff_forall_not_hasVar.mp hv x)] at h0
  exact (LocalisedStellar.siteRay_inj h0).2.2

end Entries

/-! ## The census, read at a test -/

section Census

variable {A B : CaseSort genSignature.Base} {l : Cases} {c : Term signature}

/-- **A star matches each closed value** (support; ledger S0.exec): the guards are exhaustive, and a
closed value is unified with a guard by matching it. Choice: through
`caseConditions_of_inFragment`. -/
theorem exists_matched (hf : InFragment A B l) (hc : IsValue genSignature A c) :
    ∃ p ∈ l, ∃ σ : Nat → Term signature, Term.subst σ p.1 = c := by
  obtain ⟨p, hp, hu⟩ := (caseConditions_of_inFragment hf).exhaustive c hc
  exact ⟨p, hp, (unifiable_iff_subst (ground_of_isValue hc)).mp hu⟩

/-- **A star is unmatched at every closed instance of another star's guard** (support; ledger
S0.exec): two stars at distinct positions have non-unifiable guards, and a common closed instance
would unify them. Choice: through `caseConditions_of_inFragment`. -/
theorem not_unifiable_of_ne (hf : InFragment A B l) {k k' : Nat}
    {p p' : Term signature × Term signature} (hk : l[k]? = some p) (hk' : l[k']? = some p')
    (hne : k ≠ k') {σ : Nat → Term signature} (hσ : Term.subst σ p'.1 = c) (hc : Term.Ground c) :
    ¬ LocalisedStellar.Unifiable p.1 c := fun hu => by
  obtain ⟨σ', hσ'⟩ := (unifiable_iff_subst hc).mp hu
  exact (caseConditions_of_inFragment hf).disjoint k k' p p' hk hk' hne ⟨σ', σ, hσ'.trans hσ.symm⟩

/-- **With two stars or more, a star is unmatched at each closed value** (support; ledger S0.exec):
any star at another position than a matched one. Choice: through `caseConditions_of_inFragment`. -/
theorem exists_unmatched (hf : InFragment A B l) (hc : IsValue genSignature A c)
    (h2 : 2 ≤ l.length) : ∃ p ∈ l, ¬ LocalisedStellar.Unifiable p.1 c := by
  obtain ⟨p₀, hp₀, σ, hσ⟩ := exists_matched hf hc
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp₀
  obtain ⟨k', hk'n, hne⟩ : ∃ k', k' < l.length ∧ k' ≠ k :=
    ⟨if k = 0 then 1 else 0, by split <;> omega, by split <;> omega⟩
  exact ⟨l[k'], List.getElem_mem hk'n,
    not_unifiable_of_ne hf (List.getElem?_eq_getElem hk'n) hk hne hσ (ground_of_isValue hc)⟩

/-- **With one star, it matches every closed value** (support; ledger S0.exec). Choice: through
`caseConditions_of_inFragment`. -/
theorem matched_of_length_one (hf : InFragment A B l) (hc : IsValue genSignature A c)
    (h1 : l.length = 1) {p : Term signature × Term signature} (hp : p ∈ l) :
    LocalisedStellar.Unifiable p.1 c := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
  obtain ⟨p₀, hp₀, σ, hσ⟩ := exists_matched hf hc
  rw [List.mem_singleton.mp hp, ← List.mem_singleton.mp hp₀]
  exact (unifiable_iff_subst (ground_of_isValue hc)).mpr ⟨σ, hσ⟩

/-- **Every block is nonempty** (support; ledger S0.exec): a guard, typed at `A` under a context
of inhabited sorts, has a closed sorted instance, a closed value of `A` (`exists_closedSorted_gen`,
`isValue_subst_of_closedSorted`). Choice: through `caseConditions_of_inFragment`. -/
theorem exists_value_of_mem (hf : InFragment A B l) {p : Term signature × Term signature}
    (hp : p ∈ l) : ∃ c, IsValue genSignature A c ∧ ∃ σ : Nat → Term signature,
      Term.subst σ p.1 = c := by
  obtain ⟨Γ, hg, -⟩ := (caseConditions_of_inFragment hf).typed p hp
  obtain ⟨θ, hθ⟩ := exists_closedSorted_gen Γ
  exact ⟨_, isValue_subst_of_closedSorted hθ hg, θ, rfl⟩

/-- **With two stars or more, each star is unmatched at some closed value** (support; ledger
S0.exec): at a value of another star's block (`exists_value_of_mem`, `not_unifiable_of_ne`).
Choice: through `caseConditions_of_inFragment`. -/
theorem exists_unmatchedValue (hf : InFragment A B l) (h2 : 2 ≤ l.length)
    {p : Term signature × Term signature} (hp : p ∈ l) :
    ∃ c, IsValue genSignature A c ∧ ¬ LocalisedStellar.Unifiable p.1 c := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  have hkn : k < l.length := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨k', hk'n, hne⟩ : ∃ k', k' < l.length ∧ k ≠ k' :=
    ⟨if k = 0 then 1 else 0, by split <;> omega, by split <;> omega⟩
  obtain ⟨c, hc, σ, hσ⟩ := exists_value_of_mem hf (List.getElem_mem hk'n)
  exact ⟨c, hc,
    not_unifiable_of_ne hf hk (List.getElem?_eq_getElem hk'n) hne hσ (ground_of_isValue hc)⟩

/-- **The matched output does not depend on the matcher** (support; ledger S0.exec): two
substitutions that send a star's guard to one term agree on its variables
(`FreeTermLifts.subst_eq_subst_iff`), so on the output's, the case being determinate. Choice:
through `caseConditions_of_inFragment`. -/
theorem subst_output_eq (hf : InFragment A B l) {p : Term signature × Term signature} (hp : p ∈ l)
    {σ σ' : Nat → Term signature} (h : Term.subst σ p.1 = Term.subst σ' p.1) :
    Term.subst σ p.2 = Term.subst σ' p.2 :=
  Term.subst_congr_hasVar σ σ' fun x hx => FreeTermLifts.subst_eq_subst_iff.mp h x
    ((caseConditions_of_inFragment hf).determinate p hp x hx)

end Census

end ContextualSufficiencyKernels

/-! ## The census of the observations -/

namespace ContextualSufficiency

open ContextualSufficiencyKernels ConstantSplitCensus BoundaryTestCensus

/-- **The census of the observations, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the
statement `observationCensus`): from the census of the classes (`classCensus_holds`), in bijection
with the stars, `⊥1` counting classes holds exactly at one star, and `⊥fin` always, the classes
being listed. From the census of the entries (`entryCensus_holds`): with two stars or more, the
matched entry and an unmatched one (`exists_matched`, `exists_unmatched`) differ in size, so `⊥1`
on sets of entries fails (`not_singleEntry_of_two`), and it holds at one star, by one class. Every
ray is coloured (`hasColour_union`), so `Roots` is `[]` (`roots_eq_empty`): against `∅` the matched
entry `[−o(f c)]` is not `[]`, so `⊥R` fails in both readings; against `ε` with one star the one
entry is `[]`, the star being matched (`matched_of_length_one`), so `⊥R` holds in both readings, and
with two stars or more `⊥1` fails, which `⊥R` implies. Choice: through the class carrier. -/
theorem observationCensus_holds : observationCensus := by
  intro A B l hf c hc e Asel hA
  have hne : l ≠ [] := (caseConditions_of_inFragment hf).nonempty
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  obtain ⟨-, hcl⟩ := classCensus_holds A B l hf c hc e
  obtain ⟨-, cls, hsurj, hinj, -⟩ := hcl Asel hA
  have hE := entryCensus_holds A B l hf c hc e Asel hA
  -- `⊥1`, counting classes: one class exactly at one star
  have hone : OrthogonalOneClasses Asel (caseStars l) (inputTest c e) ↔ l.length = 1 := by
    constructor
    · rintro ⟨d, hd⟩
      rcases Nat.lt_or_ge 1 l.length with h2 | h2
      · exact absurd (congrArg Fin.val (hinj ⟨0, hpos⟩ ⟨1, h2⟩ ((hd _).trans (hd _).symm)))
          Nat.zero_ne_one
      · omega
    · intro h1
      refine ⟨cls ⟨0, hpos⟩, fun d => ?_⟩
      obtain ⟨k, rfl⟩ := hsurj d
      exact congrArg cls (Fin.ext (by have := k.isLt; omega))
  -- `⊥fin`, counting classes: the classes are listed
  have hfin : OrthogonalFinClasses Asel (caseStars l) (inputTest c e) :=
    ⟨List.ofFn cls, fun d => let ⟨k, hk⟩ := hsurj d; List.mem_ofFn.mpr ⟨k, hk.symm⟩⟩
  -- the matched entry
  obtain ⟨p₀, hp₀, σ, hσ⟩ := exists_matched hf hc
  have hm : ∀ hMGU : HMGU, rayInjectiveExecutionEntries hMGU
      ((caseStars l).disjointUnion (inputTest c e)) Asel
      (cond e UnorderedAlphaStar.empty (outputEntry (Term.subst σ p₀.2))) :=
    fun hMGU => (hE hMGU _).mpr ⟨p₀, hp₀, .inl ⟨σ, hσ, rfl⟩⟩
  -- `⊥1`, on sets of entries: two entries of different sizes with two stars or more
  have hOne : ∀ hMGU : HMGU,
      OrthogonalOne hMGU Asel (caseStars l) (inputTest c e) ↔ l.length = 1 := by
    intro hMGU
    refine ⟨fun h => ?_, fun h1 => OrthogonalOneClasses.orthogonalOne hMGU Asel (hone.mpr h1)⟩
    rcases Nat.lt_or_ge 1 l.length with h2 | h2
    · obtain ⟨p₁, hp₁, hn⟩ := exists_unmatched hf hc h2
      have hu : rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c e))
          Asel (cond e (guardEntry p₁.1) (starEntry p₁)) :=
        (hE hMGU _).mpr ⟨p₁, hp₁, .inr ⟨hn, rfl⟩⟩
      refine absurd h (not_singleEntry_of_two (hm hMGU) hu fun h' => ?_)
      have hs := congrArg UnorderedAlphaStar.size h'
      cases e
      · change 1 = 2 at hs
        omega
      · change 0 = 1 at hs
        omega
    · omega
  -- with `ε` and one star, the one entry is `[]`
  have hεone : e = true → l.length = 1 → ∀ (hMGU : HMGU) s,
      rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c e)) Asel s ↔
        s = UnorderedAlphaStar.empty := by
    rintro rfl h1 hMGU s
    rw [hE hMGU s]
    constructor
    · rintro ⟨p, hp, ⟨-, -, rfl⟩ | ⟨hn, -⟩⟩
      · rfl
      · exact absurd (matched_of_length_one hf hc h1 hp) hn
    · rintro rfl
      exact ⟨p₀, hp₀, .inl ⟨σ, hσ, rfl⟩⟩
  have hroots : ∀ N, ((caseStars l).disjointUnion (inputTest c e)).roots N =
      UnorderedAlphaStar.empty :=
    roots_eq_empty fun _ _ _ h => hasColour_union h
  -- `⊥R`, on sets of entries
  have hRoots : ∀ hMGU : HMGU,
      OrthogonalRoots hMGU Asel (caseStars l) (inputTest c e) ↔ e = true ∧ l.length = 1 := by
    intro hMGU
    constructor
    · intro hR
      refine ⟨?_, (hOne hMGU).mp (OrthogonalRoots.orthogonalOne hMGU Asel hR)⟩
      obtain ⟨N, -, hN⟩ := hR
      have h0 := (hN _).mp (hm hMGU)
      rw [hroots N] at h0
      cases e
      · have hs := congrArg UnorderedAlphaStar.size h0
        change 1 = 0 at hs
        omega
      · rfl
    · rintro ⟨he, h1⟩
      exact ⟨_, supportBelow_union, fun s => by rw [hroots]; exact hεone he h1 hMGU s⟩
  -- `⊥R`, counting classes
  have hRootsC : ∀ hMGU : HMGU,
      OrthogonalRootsClasses hMGU Asel (caseStars l) (inputTest c e) ↔ e = true ∧ l.length = 1 := by
    intro hMGU
    refine ⟨fun h => (hRoots hMGU).mp (OrthogonalRootsClasses.orthogonalRoots hMGU Asel h), ?_⟩
    rintro ⟨he, h1⟩
    obtain ⟨d, hd⟩ := hone.mpr h1
    exact ⟨_, supportBelow_union, d, hd, by rw [hroots]; exact (hεone he h1 hMGU _).mp ⟨d, rfl⟩⟩
  exact ⟨hone, hfin, fun hMGU => ⟨hOne hMGU, hRoots hMGU, hRootsC hMGU⟩⟩

/-! ## The kernels of `⊥1`, `⊥R` and `⊥fin` -/

/-- **`⊥1`, in both readings: one test decides, by `oneStar`, proved** (generated; ledger G1.eqc,
given S0.* and L.hMGU; the statement `orthogonalOneKernel`): at the test, each arrow is
`⊥1`-orthogonal, counting classes and on sets of entries, exactly when it has one star
(`observationCensus_holds`), so two agree exactly when both or neither have one star. Choice:
through `observationCensus_holds`. -/
theorem orthogonalOneKernel_holds : orthogonalOneKernel := by
  rintro A B Asel hA l l' hf hf' X ⟨c, e, hc, rfl⟩
  have hO := observationCensus_holds A B l hf c hc e Asel hA
  have hO' := observationCensus_holds A B l' hf' c hc e Asel hA
  refine ⟨?_, fun hMGU => ?_⟩
  · unfold AgreeOneClasses oneStar
    rw [hO.1, hO'.1, decide_eq_decide]
  · unfold AgreeOne oneStar
    rw [(hO.2.2 hMGU).1, (hO'.2.2 hMGU).1, decide_eq_decide]

/-- **`⊥R`, in both readings: always at `∅`, by `oneStar` at `ε`, proved** (generated; ledger
G1.eqc, given S0.* and L.hMGU; the statement `rootsKernel`): at the test, each arrow is
`⊥R`-orthogonal, on sets of entries and counting classes, exactly when the co-point is `ε` and the
arrow has one star (`observationCensus_holds`); so against `∅` no arrow is, and all agree, and
against `ε` two agree exactly when both or neither have one star. Choice: through
`observationCensus_holds`. -/
theorem rootsKernel_holds : rootsKernel := by
  intro A B Asel hA l l' hf hf' c hc e hMGU
  have hO := (observationCensus_holds A B l hf c hc e Asel hA).2.2 hMGU
  have hO' := (observationCensus_holds A B l' hf' c hc e Asel hA).2.2 hMGU
  have key : ∀ a b : Prop, ((e = true ∧ a ↔ e = true ∧ b) ↔ (e = true → (a ↔ b))) := by
    intro a b
    cases e
    · exact ⟨fun _ h => absurd h Bool.false_ne_true,
        fun _ => ⟨fun h => absurd h.1 Bool.false_ne_true, fun h => absurd h.1 Bool.false_ne_true⟩⟩
    · exact ⟨fun h _ => ⟨fun ha => (h.mp ⟨rfl, ha⟩).2, fun hb => (h.mpr ⟨rfl, hb⟩).2⟩,
        fun h => ⟨fun ha => ⟨rfl, (h rfl).mp ha.2⟩, fun hb => ⟨rfl, (h rfl).mpr hb.2⟩⟩⟩
  unfold AgreeRoots AgreeRootsClasses oneStar
  rw [hO.2.1, hO'.2.1, hO.2.2, hO'.2.2, decide_eq_decide]
  exact ⟨key _ _, key _ _⟩

/-- **`⊥fin` holds at every test, proved** (generated; ledger G1.eqc, given S0.*; the statement
`finConstant`): the classes are listed by the stars (`observationCensus_holds`). Choice: through
`observationCensus_holds`. -/
theorem finConstant_holds : finConstant := by
  rintro A B Asel hA l hf X ⟨c, e, hc, rfl⟩
  exact (observationCensus_holds A B l hf c hc e Asel hA).2.1

end ContextualSufficiency

end TranscendentalSyntax.MLL.CaseTyped
