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
statement or definition of any module is changed here. **Proved so far, as stated, and none found
false: item 1, `distinctVariants`, `sharingBridge` and `presentsSharing`.**

**What it proves.**
- *1. The sharing and presentation equivalence*:
  - *no duplicate variants* (`distinctVariants_holds`): every block is nonempty, a guard having a
    closed value of `A` as an instance (`exists_value_of_mem`); two blocks at distinct positions are
    disjoint, a common closed value unifying the two guards (`not_unifiable_of_ne`); and a variant of
    a star renames its guard, whose block is the same (`unifiable_rename_iff`), so shared;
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

**Source contract.** The statements are `CaseTyped.ContextualSharing`'s; its source contract is
theirs. The facts used, none changed:
- #564 (`CaseTyped.ContextualSufficiencyProofs`): `occurs_caseStars` (l. 175); #566
  (`CaseTyped.ContextualSufficiencyKernels`): `unifiable_rename_iff`, `starEntry_eq_iff`,
  `not_unifiable_of_ne` and `exists_value_of_mem` (ll. 172, 197, 281 and 312); #571
  (`CaseTyped.ContextualSufficiencyFullTable`): `presentationEquivalent_of_sharing` (l. 746); #572
  (`CaseTyped.ContextualCutsProofs`): `starAt_caseStars` and `positionsOccurrences` (ll. 578 and
  585).
- Terms: `LocalisedStellar.unifiable_ground_iff` (`LocalisedStellar.InstanceTerms`, l. 131),
  `ground_of_isValue` (`CaseTyped.Grounding`, l. 561).
- Presentations: `RawConstellation.PresentationEquiv.symm` and `trans`
  (`TranscendentalSyntax.ConstellationIdentity`, ll. 383 and 388).

**What is not claimed.** Nothing beyond the statements: the sharing is no compression and no
solution to the interface problem; no category or quotient by it; no converse or full abstraction.
The raw observations stay apart from `P_sh`, and `≃_c` stays the equality for functional
substitution. No closure of B1.5 or of C3; nothing at N; nothing about HoTT, dependent types or
identity types.

**Choices made here.**
- *Disjointness through the blocks*, as `distinctVariants` states it: the blocks' nonemptiness and
  disjointness give the absence of duplicates, the reading the review names; #571's proof of the
  bridge reads the same fact through the guards' non-unification.
- *(⇐) of the bridge for every two lists*, as a support lemma, so that representative invariance
  needs no fragment.

**Choice.** `Classical.choice` is in `distinctVariants_holds` and `sharingBridge_holds`, through
`caseConditions_of_inFragment` and #571's chosen bijection; `sharing_eq_of_presentationEquivalent`
and `presentsSharing_holds` rest on `propext` and `Quot.sound`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated, proved: `distinctVariants_holds`
(G0.exhaustive, given S0.*); `sharingBridge_holds` (G1.eqc, given S0.*); `presentsSharing_holds`
(G1.comp, given S0.*). Support, proved: `sharing_eq_of_presentationEquivalent` (S0.interface).

**Imports.** `CaseTyped.ContextualSharing`, the statements; `CaseTyped.ContextualCutsProofs`, for
#572's presentations of composites, and through it #564's and #566's lemmas and the library's
presentations; `CaseTyped.ContextualSufficiencyFullTable`, for #571's
`presentationEquivalent_of_sharing`. No calibration module.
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

/-- **The bridge, proved** (generated; ledger G1.eqc, given S0.*; the statement `sharingBridge`): (⇒)
is #571's `presentationEquivalent_of_sharing`, whose occurrence bijection inverts the two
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

end ContextualSharing

end TranscendentalSyntax.MLL.CaseTyped
