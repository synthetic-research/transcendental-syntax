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
definition of any module is changed. **Status: the seven statements of #564's that this module
covers are proved, as stated, and none was found false: `observationCensus`, `orthogonalOneKernel`,
`rootsKernel`, `finConstant`, `epsilonEntriesKernel`, `entriesKernel` and `statedRefinements`.** The
three separators are proved in `CaseTyped.ContextualSufficiencyKernelsCalibration`.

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
- *The function and the entries* (`functionOf_of_matched`, `matched_of_functionOf`,
  `expectedEntry_of_starEntry_eq`, `emptyEntries_iff`, `epsilonEntries_iff`,
  `emptyEntries_of_length_one`, `epsilonEntries_of_length_one`): `R_f`'s pairs are the matched
  outputs; at input evaluation the entries are the function's value `[−o(f c)]` and the unmatched
  stars whole, at `ε` the empty star and the unmatched guard rays; and a variant of a star has the
  same expected entries.
- *What the entries determine* (`length_one_of_emptyEntries`, `length_one_of_epsilonEntries`,
  `functionOf_of_emptyEntries`, `sharing_of_emptyEntries`, `guardSet_of_epsilonEntries`,
  `unmatchedGuard_of_guardSet`): by the sizes, one star against two or more; at input evaluation
  the function, and with two stars or more the stars up to renaming, each star being an entry whole
  at a value of another's block; at `ε`, with two stars or more, the guards up to renaming.
- *The kernels of entry support* (`epsilonEntriesKernel_holds`, `entriesKernel_holds`): at the `ε`
  tests, two arrows agree exactly when both have one star, or both have two or more and one guard
  set; over the class, exactly when both have one star and one function, or both have two or more
  and the same stars up to renaming. `entriesKernel` is read as #564 states it: what entry support
  at input evaluation forces, the stars up to renaming, not a solution; the review of #557, item 5:
  "do not use the whole original constellation or the entire observation profile as a vacuous
  solution".
- *The stated refinements* (`length_one_iff_single`, `length_one_iff_of_sharing`,
  `length_one_iff_of_guardSet`, `functionOf_eq_of_sharing`, `guardSet_eq_of_sharing`,
  `statedRefinements_holds`): distinct stars of an arrow have non-unifiable guards, so distinct
  classes up to renaming, and one value of the stars or of the guards up to renaming keeps one star
  apart from two or more; the stars up to renaming give the function and the guards up to renaming.
  So the sharing refines both kernels of entry support, and the guard set and the guarded incidence
  refine the kernel at `ε`. With the kernels, these maps meet the contracts for entry support; that
  step from a refinement to the contract is #564's hand argument (`RefinesOn`), not stated here.

**Where `HMGU` enters.** Only where an entry is read, through #564's `entryCensus_holds`.

**Source contract.** The statements are `CaseTyped.ContextualSufficiency`'s (#564), from the review
of #557 (review 6177802951), item 5; their source contract is theirs. The facts used: from #564
(`CaseTyped.ContextualSufficiencyProofs`): `classCensus_holds`, `entryCensus_holds`,
`caseConditions_of_inFragment`, `hasColour_union`, `supportBelow_union` and `caseStars_eq_some`
(ll. 1714, 1727, 432, 318, 325 and 168); from #561 (`CaseTyped.BoundaryTestCensusProofs`):
`roots_eq_empty` (l. 1260); from #557 (`CaseTyped.ConstantSplitCensusProofs`):
`not_singleEntry_of_two` (l. 1125). From the main library:
`OrthogonalOneClasses.orthogonalOne`, `OrthogonalRoots.orthogonalOne` and
`OrthogonalRootsClasses.orthogonalRoots` (`TranscendentalSyntax.Orthogonality`, ll. 280, 295 and
285); `RawStar.Variant` and `UnorderedAlphaStar` (`TranscendentalSyntax.ConstellationIdentity`,
ll. 233 and 266); `UnorderedAlphaStar.size` (`TranscendentalSyntax.CyclicCovers`, l. 85);
`Term.subst_rename` (`TranscendentalSyntax.RayDuality`, l. 93); `Term.rename_eq_subst`
(`TranscendentalSyntax.PartialExecutionFragment`, l. 95); `Term.rename_eq_self`
(`TranscendentalSyntax.ExecutionOneVariable`, l. 89); `Term.subst_congr_hasVar` and
`Term.ground_iff_forall_not_hasVar` (`TranscendentalSyntax.TermVariables`, ll. 93 and 110);
`FreeTermLifts.subst_eq_subst_iff` (`TranscendentalSyntax.FreeTermLifts`, l. 320). From R00:
`siteRay_inj`, `Unifiable.symm` and `subst_eq_self_of_ground` (`LocalisedStellar.Core`, ll. 491 and
510; `LocalisedStellar.TestFrames`, l. 112). From R_c⁺: `exists_closedSorted_gen`
(`CaseTyped.NegativeGuardProofs`, l. 254), `isValue_subst_of_closedSorted` and `ground_of_isValue`
(`CaseTyped.Grounding`, ll. 1284 and 561), `valueFunction_arrowRel` (`CaseTyped.ArrowCategory`,
l. 546), `instanceSet_of_unifiable` and `isValue_genValue` (`CaseTyped.CoPoints`, ll. 134 and 186),
`inT_of_rayTyped` (`CaseTyped.Constellations`, l. 222) and `arrowLocation_sortAt_input`
(`CaseTyped.ArrowPlacement`, l. 209).

**What is not claimed.** Anything beyond the statements proved: the fragment of list presentations,
the test class with `∅` and `ε`, and selections of both boundary sites' colours. No universal
property at the finer observation; no closure of B1.5 or of C3; nothing about HoTT, dependent or
identity types; nothing at N.

**Choices made here.**
- *The entries are told apart by their sizes*, the number of rays, which variants share.
- *A star unmatched at a value is found in another star's block*, a closed instance of its guard
  under a closed sorted substitution, the generated types being inhabited.
- *The converses of the entry kernels use only the tests that decide*: input evaluation for
  `entriesKernel`, its `ε` tests agreeing once the stars do up to renaming; one value, `genValue A`,
  for one star against two or more.
- *The function at one star is read off the matched outputs*, `R_f` being total and functional on
  the fragment (`valueFunction_arrowRel`).
- *One star is told apart from two or more by the number of values* of the stated map, a set of
  classes up to renaming: one value exactly at one star (`length_one_iff_single`).

**Choice.** The class carrier depends on `Classical.choice`, through the library's correctness
(`SourceDiagram.correct2022`), and so do the entries. As the axiom probe reports, it is in
`observationCensus_holds`, through the carrier, and so in `orthogonalOneKernel_holds`,
`rootsKernel_holds` and `finConstant_holds`; in `epsilonEntriesKernel_holds`, `entriesKernel_holds`
and the lemmas on the entries of a test, through the entries; and in `exists_matched`,
`exists_unmatched`, `matched_of_length_one`, `exists_value_of_mem`, `not_unifiable_of_ne`,
`exists_unmatchedValue`, `subst_output_eq`, `functionOf_of_matched`, `length_one_iff_single`,
`length_one_iff_of_sharing`, `length_one_iff_of_guardSet`, `functionOf_eq_of_sharing` and
`statedRefinements_holds`, through #564's `caseConditions_of_inFragment`, which reaches it through
`exists_occurs_of_rcShaped` and `memberIffExhaustive_holds`. The terms, the entries up to renaming,
`matched_of_functionOf`, `expectedEntry_of_starEntry_eq`, `unmatchedGuard_of_guardSet` and
`guardSet_eq_of_sharing` rest on `propext` and `Quot.sound` at most, as the axiom probe reports.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here, proved:
`observationCensus_holds`, `orthogonalOneKernel_holds`, `rootsKernel_holds`,
`epsilonEntriesKernel_holds` and `entriesKernel_holds` (G1.eqc, given S0.* and L.hMGU), and
`finConstant_holds` and `statedRefinements_holds` (G1.eqc, given S0.*). Support, proved: the terms
and the entries up to renaming, the census read at a test, the function and the entries of a test,
and what the entries determine (S0.exec); what the stated maps determine (S0.interface). The
private helpers have no rows.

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

/-! ## The function and the entries of a test -/

namespace ContextualSufficiencyKernels

open ContextualSufficiency ConstantSplitCensus BoundaryTestCensus

section Function

variable {A B : CaseSort genSignature.Base} {l : Cases} {c : Term signature}

/-- **The matched output is the function's value** (support; ledger S0.exec): a closed value `c`
that `σ` matches with a star's guard has the image `tσ` under `R_f`, through the closed sorted
matcher of the typed guard (`instanceSet_of_unifiable`), which agrees with `σ` on the output, the
case being determinate (`subst_output_eq`). Choice: through `caseConditions_of_inFragment`. -/
theorem functionOf_of_matched (hf : InFragment A B l) (hc : IsValue genSignature A c)
    {p : Term signature × Term signature} (hp : p ∈ l) {σ : Nat → Term signature}
    (hσ : Term.subst σ p.1 = c) : functionOf A B l c (Term.subst σ p.2) := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hp
  have hs : caseStars l k = some (groundStar p.1 p.2) := caseStars_eq_some.mpr ⟨p, hk, rfl⟩
  obtain ⟨Γ, hΓ⟩ := hf.1.typed k _ hs
  have hg : InT genSignature Γ A p.1 :=
    inT_of_rayTyped (arrowLocation_sortAt_input.trans rfl) (hΓ ⟨0, Nat.zero_lt_two⟩)
  obtain ⟨θ, hθ, hθg⟩ := instanceSet_of_unifiable isValue_genValue hg hc
    ((unifiable_iff_subst (ground_of_isValue hc)).mpr ⟨σ, hσ⟩).symm
  exact ⟨k, _, Γ, hs, hΓ, ⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, p.1, p.2, rfl, rfl, θ, hθ,
    hθg, subst_output_eq hf hp (hθg.trans hσ.symm)⟩

/-- **The function's pairs are matched outputs** (support; ledger S0.exec): `R_f` relates `a` to
`b` through a star `[+i(g), −o(t)]` and a substitution sending `g` to `a` and `t` to `b`. No choice
beyond the lemmas'. -/
theorem matched_of_functionOf {a b : Term signature} (h : functionOf A B l a b) :
    ∃ p ∈ l, ∃ σ : Nat → Term signature, Term.subst σ p.1 = a ∧ Term.subst σ p.2 = b := by
  obtain ⟨k, s, Γ, hs, -, q₁, q₂, π, t, hq₁, hq₂, σ, -, hσπ, hσt⟩ := h
  obtain ⟨p, hk, rfl⟩ := caseStars_eq_some.mp hs
  change (if q₁.val = 0 then LocalisedStellar.siteRay true (rootSite 0) p.1
    else LocalisedStellar.siteRay false (rootSite 1) p.2) =
      LocalisedStellar.siteRay true (rootSite 0) π at hq₁
  change (if q₂.val = 0 then LocalisedStellar.siteRay true (rootSite 0) p.1
    else LocalisedStellar.siteRay false (rootSite 1) p.2) =
      LocalisedStellar.siteRay false (rootSite 1) t at hq₂
  split at hq₁
  · split at hq₂
    · exact absurd (LocalisedStellar.siteRay_inj hq₂).1 (by decide)
    · rw [← (LocalisedStellar.siteRay_inj hq₁).2.2] at hσπ
      rw [← (LocalisedStellar.siteRay_inj hq₂).2.2] at hσt
      exact ⟨p, List.mem_of_getElem? hk, σ, hσπ, hσt⟩
  · exact absurd (LocalisedStellar.siteRay_inj hq₁).1 (by decide)

end Function

section Entries

variable {A B : CaseSort genSignature.Base} {l l' : Cases} {c : Term signature}
  {Asel : Bool → Nat → Prop}

/-- **An entry that the census expects of a star, it expects of each of its variants** (support;
ledger S0.exec): a renaming of a star is one of its guard and its output (`starEntry_eq_iff`), so
the matching of the closed `c` (`unifiable_rename_iff`), the matched output and the unmatched guard
ray are invariant. No choice. -/
theorem expectedEntry_of_starEntry_eq (hc : Term.Ground c)
    {p p' : Term signature × Term signature} (h : starEntry p = starEntry p') {e : Bool}
    {s : UnorderedAlphaStar signature} (hE : ExpectedEntry p c e s) : ExpectedEntry p' c e s := by
  obtain ⟨ρ, h1, h2⟩ := starEntry_eq_iff.mp h
  rcases hE with ⟨σ, hσ, rfl⟩ | ⟨hn, rfl⟩
  · refine .inl ⟨fun x => σ (ρ.backward x), ?_, ?_⟩
    · rw [← h1, subst_rename_backward]
      exact hσ
    · rw [← h2, subst_rename_backward]
  · refine .inr ⟨fun hu => hn ((unifiable_rename_iff hc ρ).mp (by rw [h1]; exact hu)), ?_⟩
    rw [guardEntry_eq_iff.mpr ⟨ρ, h1⟩, h]

/-- **The entries at input evaluation, by the function** (support; ledger S0.exec): against
`[−i(c)] ⊎ (∅ ⊎ ∅)`, the matched output `[−o(f c)]` and each unmatched star whole
(`entryCensus_holds`, `functionOf_of_matched`, `matched_of_functionOf`). Choice: through the
entries. -/
theorem emptyEntries_iff (hf : InFragment A B l) (hc : IsValue genSignature A c)
    (hA : MatchesBoth Asel) (hMGU : HMGU) (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c false)) Asel s ↔
      (∃ y, functionOf A B l c y ∧ s = outputEntry y) ∨
        ∃ p ∈ l, ¬ LocalisedStellar.Unifiable p.1 c ∧ s = starEntry p := by
  rw [entryCensus_holds A B l hf c hc false Asel hA hMGU s]
  constructor
  · rintro ⟨p, hp, ⟨σ, hσ, rfl⟩ | ⟨hn, rfl⟩⟩
    · exact .inl ⟨_, functionOf_of_matched hf hc hp hσ, rfl⟩
    · exact .inr ⟨p, hp, hn, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨p, hp, hn, rfl⟩)
    · obtain ⟨p, hp, σ, hσ, rfl⟩ := matched_of_functionOf hy
      exact ⟨p, hp, .inl ⟨σ, hσ, rfl⟩⟩
    · exact ⟨p, hp, .inr ⟨hn, rfl⟩⟩

/-- **The entries at `ε`** (support; ledger S0.exec): against `[−i(c)] ⊎ (ε ⊎ ∅)`, the empty star,
the matched star's, and each unmatched star's guard ray (`entryCensus_holds`, `exists_matched`).
Choice: through the entries. -/
theorem epsilonEntries_iff (hf : InFragment A B l) (hc : IsValue genSignature A c)
    (hA : MatchesBoth Asel) (hMGU : HMGU) (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c true)) Asel s ↔
      s = UnorderedAlphaStar.empty ∨
        ∃ p ∈ l, ¬ LocalisedStellar.Unifiable p.1 c ∧ s = guardEntry p.1 := by
  rw [entryCensus_holds A B l hf c hc true Asel hA hMGU s]
  constructor
  · rintro ⟨p, hp, ⟨-, -, rfl⟩ | ⟨hn, rfl⟩⟩
    · exact .inl rfl
    · exact .inr ⟨p, hp, hn, rfl⟩
  · rintro (rfl | ⟨p, hp, hn, rfl⟩)
    · obtain ⟨p, hp, σ, hσ⟩ := exists_matched hf hc
      exact ⟨p, hp, .inl ⟨σ, hσ, rfl⟩⟩
    · exact ⟨p, hp, .inr ⟨hn, rfl⟩⟩

/-- **With one star, the entry at input evaluation is the function's value** (support; ledger
S0.exec): the star matches every closed value (`matched_of_length_one`). Choice: through the
entries. -/
theorem emptyEntries_of_length_one (hf : InFragment A B l) (hc : IsValue genSignature A c)
    (hA : MatchesBoth Asel) (hMGU : HMGU) (h1 : l.length = 1) (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c false)) Asel s ↔
      ∃ y, functionOf A B l c y ∧ s = outputEntry y := by
  rw [emptyEntries_iff hf hc hA hMGU s]
  exact ⟨fun h => h.elim id fun ⟨p, hp, hn, _⟩ => absurd (matched_of_length_one hf hc h1 hp) hn,
    .inl⟩

/-- **With one star, the one entry at `ε` is `[]`** (support; ledger S0.exec). Choice: through the
entries. -/
theorem epsilonEntries_of_length_one (hf : InFragment A B l) (hc : IsValue genSignature A c)
    (hA : MatchesBoth Asel) (hMGU : HMGU) (h1 : l.length = 1) (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c true)) Asel s ↔
      s = UnorderedAlphaStar.empty := by
  rw [epsilonEntries_iff hf hc hA hMGU s]
  exact ⟨fun h => h.elim id fun ⟨p, hp, hn, _⟩ => absurd (matched_of_length_one hf hc h1 hp) hn,
    .inl⟩

/-- **At input evaluation, one star's entries hold no other's unmatched star** (support; ledger
S0.exec): if the entries of `l'` at a closed value are among those of `l`, and `l` has one star,
so does `l'`; with two stars or more `l'` would have an unmatched star, of size `2`, as an entry,
where `l`'s one entry has size `1`. Choice: through the entries. -/
theorem length_one_of_emptyEntries (hf : InFragment A B l) (hf' : InFragment A B l')
    (hA : MatchesBoth Asel) (hMGU : HMGU) (hc : IsValue genSignature A c) (h1 : l.length = 1)
    (h : ∀ s, rayInjectiveExecutionEntries hMGU ((caseStars l').disjointUnion (inputTest c false))
        Asel s →
      rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c false)) Asel s) :
    l'.length = 1 := by
  rcases Nat.lt_or_ge 1 l'.length with h2 | h2
  · obtain ⟨p, hp, hn⟩ := exists_unmatched hf' hc h2
    obtain ⟨y, -, he⟩ := (emptyEntries_of_length_one hf hc hA hMGU h1 _).mp
      (h _ ((emptyEntries_iff hf' hc hA hMGU _).mpr (.inr ⟨p, hp, hn, rfl⟩)))
    have hs := congrArg UnorderedAlphaStar.size he
    change 2 = 1 at hs
    omega
  · have := List.length_pos_iff.mpr (caseConditions_of_inFragment hf').nonempty
    omega

/-- **At `ε`, the same for the guards** (support; ledger S0.exec): `l'`'s unmatched guard ray, of
size `1`, is not `l`'s one entry `[]`. Choice: through the entries. -/
theorem length_one_of_epsilonEntries (hf : InFragment A B l) (hf' : InFragment A B l')
    (hA : MatchesBoth Asel) (hMGU : HMGU) (hc : IsValue genSignature A c) (h1 : l.length = 1)
    (h : ∀ s, rayInjectiveExecutionEntries hMGU ((caseStars l').disjointUnion (inputTest c true))
        Asel s →
      rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c true)) Asel s) :
    l'.length = 1 := by
  rcases Nat.lt_or_ge 1 l'.length with h2 | h2
  · obtain ⟨p, hp, hn⟩ := exists_unmatched hf' hc h2
    have he := (epsilonEntries_of_length_one hf hc hA hMGU h1 _).mp
      (h _ ((epsilonEntries_iff hf' hc hA hMGU _).mpr (.inr ⟨p, hp, hn, rfl⟩)))
    have hs := congrArg UnorderedAlphaStar.size he
    change 1 = 0 at hs
    omega
  · have := List.length_pos_iff.mpr (caseConditions_of_inFragment hf').nonempty
    omega

/-- **The entries at input evaluation give the function** (support; ledger S0.exec): `l`'s matched
output `[−o(f c)]`, of size `1`, is among `l'`'s entries only as `l'`'s matched output, the
unmatched stars having size `2`, and a closed output is its own only variant
(`eq_of_outputEntry_eq`). Choice: through the entries. -/
theorem functionOf_of_emptyEntries (hf : InFragment A B l) (hf' : InFragment A B l')
    (hA : MatchesBoth Asel) (hMGU : HMGU)
    (h : ∀ c, IsValue genSignature A c → ∀ s,
      rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c false)) Asel s →
        rayInjectiveExecutionEntries hMGU ((caseStars l').disjointUnion (inputTest c false)) Asel
          s)
    {y : Term signature} (hy : functionOf A B l c y) : functionOf A B l' c y := by
  obtain ⟨hc, hyv⟩ := (valueFunction_arrowRel hf).1 c y hy
  rcases (emptyEntries_iff hf' hc hA hMGU _).mp
      (h c hc _ ((emptyEntries_iff hf hc hA hMGU _).mpr (.inl ⟨y, hy, rfl⟩))) with
    ⟨y', hy', he⟩ | ⟨p, -, -, he⟩
  · rw [eq_of_outputEntry_eq (ground_of_isValue hyv) he]
    exact hy'
  · have hs := congrArg UnorderedAlphaStar.size he
    change 1 = 2 at hs
    omega

/-- **The entries at input evaluation give the stars up to renaming, with two stars or more**
(support; ledger S0.exec): each star of `l` is unmatched at a value of another star's block
(`exists_unmatchedValue`), where it is an entry whole, of size `2`, so it is one of `l'`'s unmatched
stars, `l'`'s matched output having size `1`. Choice: through the entries. -/
theorem sharing_of_emptyEntries (hf : InFragment A B l) (hf' : InFragment A B l')
    (hA : MatchesBoth Asel) (hMGU : HMGU) (h2 : 2 ≤ l.length)
    (h : ∀ c, IsValue genSignature A c → ∀ s,
      rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c false)) Asel s →
        rayInjectiveExecutionEntries hMGU ((caseStars l').disjointUnion (inputTest c false)) Asel
          s)
    {s : UnorderedAlphaStar signature} (hs : sharing l s) : sharing l' s := by
  obtain ⟨p, hp, rfl⟩ := hs
  obtain ⟨c, hc, hn⟩ := exists_unmatchedValue hf h2 hp
  rcases (emptyEntries_iff hf' hc hA hMGU _).mp
      (h c hc _ ((emptyEntries_iff hf hc hA hMGU _).mpr (.inr ⟨p, hp, hn, rfl⟩))) with
    ⟨y, -, he⟩ | ⟨p', hp', -, he⟩
  · have hs := congrArg UnorderedAlphaStar.size he
    change 2 = 1 at hs
    omega
  · exact ⟨p', hp', he⟩

/-- **The entries at `ε` give the guards up to renaming, with two stars or more** (support; ledger
S0.exec): each star's guard ray is an entry at a value where it is unmatched
(`exists_unmatchedValue`), of size `1`, so one of `l'`'s unmatched guard rays, `[]` having size
`0`. Choice: through the entries. -/
theorem guardSet_of_epsilonEntries (hf : InFragment A B l) (hf' : InFragment A B l')
    (hA : MatchesBoth Asel) (hMGU : HMGU) (h2 : 2 ≤ l.length)
    (h : ∀ c, IsValue genSignature A c → ∀ s,
      rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c true)) Asel s →
        rayInjectiveExecutionEntries hMGU ((caseStars l').disjointUnion (inputTest c true)) Asel s)
    {s : UnorderedAlphaStar signature} (hs : guardSet l s) : guardSet l' s := by
  obtain ⟨p, hp, rfl⟩ := hs
  obtain ⟨c, hc, hn⟩ := exists_unmatchedValue hf h2 hp
  rcases (epsilonEntries_iff hf' hc hA hMGU _).mp
      (h c hc _ ((epsilonEntries_iff hf hc hA hMGU _).mpr (.inr ⟨p, hp, hn, rfl⟩))) with
    he | ⟨p', hp', -, he⟩
  · have hs := congrArg UnorderedAlphaStar.size he
    change 1 = 0 at hs
    omega
  · exact ⟨p', hp', he⟩

/-- **The guards up to renaming move the unmatched guard rays** (support; ledger S0.exec): an
unmatched guard of `l` at the closed `c` whose class is one of `l'`'s guards' is the class of an
unmatched guard of `l'`, a renaming keeping the matching (`guardEntry_eq_iff`,
`unifiable_rename_iff`). No choice. -/
theorem unmatchedGuard_of_guardSet (hc : Term.Ground c)
    (h : ∀ s, guardSet l s → guardSet l' s) {p : Term signature × Term signature} (hp : p ∈ l)
    (hn : ¬ LocalisedStellar.Unifiable p.1 c) :
    ∃ p' ∈ l', ¬ LocalisedStellar.Unifiable p'.1 c ∧ guardEntry p.1 = guardEntry p'.1 := by
  obtain ⟨p', hp', he⟩ := h _ ⟨p, hp, rfl⟩
  obtain ⟨ρ, hρ⟩ := guardEntry_eq_iff.mp he
  exact ⟨p', hp', fun hu => hn ((unifiable_rename_iff hc ρ).mp (by rw [hρ]; exact hu)), he⟩

end Entries

end ContextualSufficiencyKernels

/-! ## The kernels of entry support -/

namespace ContextualSufficiency

open ContextualSufficiencyKernels ConstantSplitCensus BoundaryTestCensus

/-- **Entry support at the `ε` tests: the guards up to renaming, proved** (generated; ledger G1.eqc,
given S0.* and L.hMGU; the statement `epsilonEntriesKernel`): the entries at `[−i(c)] ⊎ (ε ⊎ ∅)`
are `[]` and the unmatched guard rays (`epsilonEntries_iff`). With one star they are `{[]}`
(`epsilonEntries_of_length_one`), and an arrow with two stars or more has an unmatched guard ray at
every value, so one star and two or more never agree (`length_one_of_epsilonEntries`). With two
stars or more on both sides, agreement at every value gives each guard ray of one among the other's
(`guardSet_of_epsilonEntries`), each star being unmatched at a value of another's block; and one
guard set gives one set of unmatched guard rays at every value (`unmatchedGuard_of_guardSet`).
Choice: through the entries. -/
theorem epsilonEntriesKernel_holds : epsilonEntriesKernel := by
  intro A B Asel hA hMGU l l' hf hf'
  have hpos := List.length_pos_iff.mpr (caseConditions_of_inFragment hf).nonempty
  have hpos' := List.length_pos_iff.mpr (caseConditions_of_inFragment hf').nonempty
  constructor
  · intro hagree
    have hag : ∀ c, IsValue genSignature A c → ∀ s,
        rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c true)) Asel s ↔
          rayInjectiveExecutionEntries hMGU ((caseStars l').disjointUnion (inputTest c true)) Asel
            s :=
      fun c hc => hagree _ ⟨c, hc, rfl⟩
    have hv := isValue_genValue A
    by_cases h1 : l.length = 1
    · exact .inl ⟨h1, length_one_of_epsilonEntries hf hf' hA hMGU hv h1 fun s => (hag _ hv s).mpr⟩
    · have h1' : l'.length ≠ 1 := fun h1' =>
        h1 (length_one_of_epsilonEntries hf' hf hA hMGU hv h1' fun s => (hag _ hv s).mp)
      exact .inr ⟨by omega, by omega, funext fun s => propext
        ⟨guardSet_of_epsilonEntries hf hf' hA hMGU (by omega) (fun c hc s => (hag c hc s).mp),
          guardSet_of_epsilonEntries hf' hf hA hMGU (by omega) (fun c hc s => (hag c hc s).mpr)⟩⟩
  · rintro hS X ⟨c, hc, rfl⟩ s
    rcases hS with ⟨h1, h1'⟩ | ⟨-, -, hg⟩
    · rw [epsilonEntries_of_length_one hf hc hA hMGU h1,
        epsilonEntries_of_length_one hf' hc hA hMGU h1']
    · have gc := ground_of_isValue hc
      rw [epsilonEntries_iff hf hc hA hMGU, epsilonEntries_iff hf' hc hA hMGU]
      refine or_congr Iff.rfl ⟨fun ⟨p, hp, hn, hs⟩ => ?_, fun ⟨p, hp, hn, hs⟩ => ?_⟩
      · obtain ⟨p', hp', hn', he⟩ :=
          unmatchedGuard_of_guardSet gc (fun s h => Eq.mp (congrFun hg s) h) hp hn
        exact ⟨p', hp', hn', hs.trans he⟩
      · obtain ⟨p', hp', hn', he⟩ :=
          unmatchedGuard_of_guardSet gc (fun s h => Eq.mpr (congrFun hg s) h) hp hn
        exact ⟨p', hp', hn', hs.trans he⟩

/-- **Entry support over the class: the function at one star, the stars up to renaming at two or
more, proved** (generated; ledger G1.eqc, given S0.* and L.hMGU; the statement `entriesKernel`):
this is what entry support at input evaluation forces, not a solution. At `[−i(c)] ⊎ (∅ ⊎ ∅)` the
entries are the matched output `[−o(f c)]`, of size `1`, and the unmatched stars whole, of size `2`
(`emptyEntries_iff`). One star and two or more never agree (`length_one_of_emptyEntries`); the
matched outputs give the function (`functionOf_of_emptyEntries`), and, with two stars or more, each
star is an entry at a value of another's block, so the stars up to renaming agree
(`sharing_of_emptyEntries`). Conversely, at one star the entries are the function's value and `[]`
(`emptyEntries_of_length_one`, `epsilonEntries_of_length_one`), and a variant of a star has its
expected entries at every test (`expectedEntry_of_starEntry_eq`). Choice: through the entries. -/
theorem entriesKernel_holds : entriesKernel := by
  intro A B Asel hA hMGU l l' hf hf'
  have hpos := List.length_pos_iff.mpr (caseConditions_of_inFragment hf).nonempty
  have hpos' := List.length_pos_iff.mpr (caseConditions_of_inFragment hf').nonempty
  constructor
  · intro hagree
    have hag : ∀ c, IsValue genSignature A c → ∀ s,
        rayInjectiveExecutionEntries hMGU ((caseStars l).disjointUnion (inputTest c false)) Asel s ↔
          rayInjectiveExecutionEntries hMGU ((caseStars l').disjointUnion (inputTest c false)) Asel
            s :=
      fun c hc => hagree _ ⟨c, false, hc, rfl⟩
    have hv := isValue_genValue A
    by_cases h1 : l.length = 1
    · refine .inl ⟨h1, length_one_of_emptyEntries hf hf' hA hMGU hv h1 fun s => (hag _ hv s).mpr,
        funext fun c => funext fun y => propext ⟨fun hy => ?_, fun hy => ?_⟩⟩
      · exact functionOf_of_emptyEntries hf hf' hA hMGU (fun c hc s => (hag c hc s).mp) hy
      · exact functionOf_of_emptyEntries hf' hf hA hMGU (fun c hc s => (hag c hc s).mpr) hy
    · have h1' : l'.length ≠ 1 := fun h1' =>
        h1 (length_one_of_emptyEntries hf' hf hA hMGU hv h1' fun s => (hag _ hv s).mp)
      exact .inr ⟨by omega, by omega, funext fun s => propext
        ⟨sharing_of_emptyEntries hf hf' hA hMGU (by omega) (fun c hc s => (hag c hc s).mp),
          sharing_of_emptyEntries hf' hf hA hMGU (by omega) (fun c hc s => (hag c hc s).mpr)⟩⟩
  · rintro hS X ⟨c, e, hc, rfl⟩ s
    rcases hS with ⟨h1, h1', hfn⟩ | ⟨-, -, hsh⟩
    · cases e
      · rw [emptyEntries_of_length_one hf hc hA hMGU h1,
          emptyEntries_of_length_one hf' hc hA hMGU h1', hfn]
      · rw [epsilonEntries_of_length_one hf hc hA hMGU h1,
          epsilonEntries_of_length_one hf' hc hA hMGU h1']
    · have gc := ground_of_isValue hc
      rw [entryCensus_holds A B l hf c hc e Asel hA hMGU s,
        entryCensus_holds A B l' hf' c hc e Asel hA hMGU s]
      constructor
      · rintro ⟨p, hp, hE⟩
        obtain ⟨p', hp', he⟩ := Eq.mp (congrFun hsh _) ⟨p, hp, rfl⟩
        exact ⟨p', hp', expectedEntry_of_starEntry_eq gc he hE⟩
      · rintro ⟨p, hp, hE⟩
        obtain ⟨p', hp', he⟩ := Eq.mpr (congrFun hsh _) ⟨p, hp, rfl⟩
        exact ⟨p', hp', expectedEntry_of_starEntry_eq gc he hE⟩

end ContextualSufficiency

/-! ## What the stated maps determine -/

namespace ContextualSufficiencyKernels

open ContextualSufficiency ConstantSplitCensus BoundaryTestCensus

section Refinements

variable {A B : CaseSort genSignature.Base} {l l' : Cases}

/-- **A map of the stars that keeps their guards up to renaming has one value exactly at one star**
(support; ledger S0.interface): for a map `F` of the cases whose equal values have guards that a
renaming identifies, the values of `F` at an arrow's stars are one exactly when the arrow has one
star; two stars at distinct positions with one value would have unifiable guards
(`unifiable_rename`), which the fragment excludes. Choice: through
`caseConditions_of_inFragment`. -/
theorem length_one_iff_single {F : Term signature × Term signature → UnorderedAlphaStar signature}
    (hF : ∀ p p', F p = F p' → ∃ ρ : VariablePermutation, Term.rename ρ.forward p.1 = p'.1)
    (hf : InFragment A B l) :
    l.length = 1 ↔ ∃ s, ∀ s', (∃ p ∈ l, s' = F p) ↔ s' = s := by
  constructor
  · intro h1
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    exact ⟨F a, fun s' => by simp⟩
  · rintro ⟨s, hs⟩
    have hpos := List.length_pos_iff.mpr (caseConditions_of_inFragment hf).nonempty
    rcases Nat.lt_or_ge 1 l.length with h2 | h2
    · have e0 := (hs _).mp ⟨l[0]'(by omega), List.getElem_mem (by omega), rfl⟩
      have e1 := (hs _).mp ⟨l[1]'h2, List.getElem_mem h2, rfl⟩
      obtain ⟨ρ, hρ⟩ := hF _ _ (e0.trans e1.symm)
      exact absurd (hρ ▸ unifiable_rename ρ.forward _)
        ((caseConditions_of_inFragment hf).disjoint 0 1 _ _ (List.getElem?_eq_getElem (by omega))
          (List.getElem?_eq_getElem h2) (by decide))
    · omega

/-- **The stars up to renaming tell one star from two or more** (support; ledger S0.interface):
`length_one_iff_single` at the stars' classes (`starEntry_eq_iff`). Choice: through
`caseConditions_of_inFragment`. -/
theorem length_one_iff_of_sharing (hf : InFragment A B l) (hf' : InFragment A B l')
    (h : sharing l = sharing l') : l.length = 1 ↔ l'.length = 1 := by
  have hF : ∀ p p' : Term signature × Term signature, starEntry p = starEntry p' →
      ∃ ρ : VariablePermutation, Term.rename ρ.forward p.1 = p'.1 :=
    fun _ _ he => let ⟨ρ, h1, _⟩ := starEntry_eq_iff.mp he; ⟨ρ, h1⟩
  have e := length_one_iff_single hF hf
  have e' := length_one_iff_single hF hf'
  change l.length = 1 ↔ ∃ s, ∀ s', sharing l s' ↔ s' = s at e
  change l'.length = 1 ↔ ∃ s, ∀ s', sharing l' s' ↔ s' = s at e'
  rw [e, e', h]

/-- **The guards up to renaming tell one star from two or more** (support; ledger S0.interface):
`length_one_iff_single` at the guards' classes (`guardEntry_eq_iff`). Choice: through
`caseConditions_of_inFragment`. -/
theorem length_one_iff_of_guardSet (hf : InFragment A B l) (hf' : InFragment A B l')
    (h : guardSet l = guardSet l') : l.length = 1 ↔ l'.length = 1 := by
  have hF : ∀ p p' : Term signature × Term signature, guardEntry p.1 = guardEntry p'.1 →
      ∃ ρ : VariablePermutation, Term.rename ρ.forward p.1 = p'.1 :=
    fun _ _ he => guardEntry_eq_iff.mp he
  have e := length_one_iff_single (F := fun p => guardEntry p.1) hF hf
  have e' := length_one_iff_single (F := fun p => guardEntry p.1) hF hf'
  change l.length = 1 ↔ ∃ s, ∀ s', guardSet l s' ↔ s' = s at e
  change l'.length = 1 ↔ ∃ s, ∀ s', guardSet l' s' ↔ s' = s at e'
  rw [e, e', h]

/-- **The stars up to renaming give the function** (support; ledger S0.interface): a pair of `R_f`
is a matched output of a star (`matched_of_functionOf`), and the other arrow's variant of that star
matches the value with the same output (`starEntry_eq_iff`, `functionOf_of_matched`). Choice:
through `functionOf_of_matched`. -/
theorem functionOf_eq_of_sharing (hf : InFragment A B l) (hf' : InFragment A B l')
    (h : sharing l = sharing l') : functionOf A B l = functionOf A B l' := by
  have key : ∀ {l l' : Cases}, InFragment A B l → InFragment A B l' → sharing l = sharing l' →
      ∀ c y, functionOf A B l c y → functionOf A B l' c y := by
    intro l l' hf hf' h c y hy
    obtain ⟨hc, -⟩ := (valueFunction_arrowRel hf).1 c y hy
    obtain ⟨p, hp, σ, hσ, rfl⟩ := matched_of_functionOf hy
    obtain ⟨p', hp', he⟩ := Eq.mp (congrFun h _) ⟨p, hp, rfl⟩
    obtain ⟨ρ, h1, h2⟩ := starEntry_eq_iff.mp he
    have hy' := functionOf_of_matched hf' hc hp' (σ := fun x => σ (ρ.backward x))
      (by rw [← h1, subst_rename_backward]; exact hσ)
    rwa [← h2, subst_rename_backward] at hy'
  funext c y
  exact propext ⟨key hf hf' h c y, key hf' hf h.symm c y⟩

/-- **The stars up to renaming give the guards up to renaming** (support; ledger S0.interface): a
renaming of a star is one of its guard (`starEntry_eq_iff`, `guardEntry_eq_iff`). No choice. -/
theorem guardSet_eq_of_sharing (h : sharing l = sharing l') : guardSet l = guardSet l' := by
  have key : ∀ {l l' : Cases}, sharing l = sharing l' → ∀ s, guardSet l s → guardSet l' s := by
    rintro l l' h s ⟨p, hp, rfl⟩
    obtain ⟨p', hp', he⟩ := Eq.mp (congrFun h _) ⟨p, hp, rfl⟩
    obtain ⟨ρ, h1, -⟩ := starEntry_eq_iff.mp he
    exact ⟨p', hp', guardEntry_eq_iff.mpr ⟨ρ, h1⟩⟩
  funext s
  exact propext ⟨key h s, key h.symm s⟩

end Refinements

end ContextualSufficiencyKernels

/-! ## The stated maps that refine the kernels of entry support -/

namespace ContextualSufficiency

open ContextualSufficiencyKernels

/-- **The stated maps that refine the entries' kernels, proved** (generated; ledger G1.eqc, given
S0.*; the statement `statedRefinements`): one value of the stars up to renaming, or of the guards up
to renaming, keeps one star apart from two or more (`length_one_iff_of_sharing`,
`length_one_iff_of_guardSet`), distinct stars of an arrow having non-unifiable guards; at one star
the stars up to renaming give the function (`functionOf_eq_of_sharing`), and at two or more they
are the kernel's relation, and give the guards up to renaming (`guardSet_eq_of_sharing`); the
guarded incidence holds the guard set. Choice: through `caseConditions_of_inFragment`. -/
theorem statedRefinements_holds : statedRefinements := by
  intro A B
  have hpos : ∀ {l : Cases}, InFragment A B l → 0 < l.length := fun hf =>
    List.length_pos_iff.mpr (caseConditions_of_inFragment hf).nonempty
  have hg : RefinesOn A B guardSet SameEpsilonEntries := by
    intro l l' hf hf' h
    have hl := length_one_iff_of_guardSet hf hf' h
    by_cases h1 : l.length = 1
    · exact .inl ⟨h1, hl.mp h1⟩
    · have h1' : l'.length ≠ 1 := fun h1' => h1 (hl.mpr h1')
      have := hpos hf
      have := hpos hf'
      exact .inr ⟨by omega, by omega, h⟩
  refine ⟨fun l l' hf hf' h => ?_, fun l l' hf hf' h => hg l l' hf hf' (guardSet_eq_of_sharing h),
    hg, fun l l' hf hf' h => hg l l' hf hf' (congrArg Prod.snd h)⟩
  have hl := length_one_iff_of_sharing hf hf' h
  by_cases h1 : l.length = 1
  · exact .inl ⟨h1, hl.mp h1, functionOf_eq_of_sharing hf hf' h⟩
  · have h1' : l'.length ≠ 1 := fun h1' => h1 (hl.mpr h1')
    have := hpos hf
    have := hpos hf'
    exact .inr ⟨by omega, by omega, h⟩

end ContextualSufficiency

end TranscendentalSyntax.MLL.CaseTyped
