import Experiments.CaseTyped.ContextualCutContexts
import Experiments.CaseTyped.ContextualCutsProofs
import Experiments.CaseTyped.ContextualSufficiencyFullTable

/-!
# R_c⁺: B1.5's observations under cut contexts, the proofs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the generated statements of
`CaseTyped.ContextualCutContexts`, after the review of #572 (6187045648, next item 1). Every
declaration is in the namespace `ContextualCutContexts`, and no statement or definition of any
module is changed here. **Status: the two statements of item 1 are proved as stated, and neither
was found false: `fillingExists` and `fillingClosure`.**

**What it proves.**
- *The empty context and one pre-factor* (`filling_nil_iff`, `filling_single_pre_iff`): the empty
  context's one filling of an arrow is the arrow itself; a context of one pre-factor alone has for
  fillings exactly the presentations of the composites of that factor before the arrow, at every
  cut atom, execution and relocation.
- *1. Closure* (`inFragment_of_filling`, `fillingClosure_holds`): by induction on the filling, each
  step's presentation is an arrow of the fragment (#572's `inFragment_of_presents`), between the
  far type of the factor just cut and the other end.
- *1. Existence* (`exists_filling`, `fillingExists_holds`): with principal unifiers, the
  pre-factors, then the post-factors, are cut each by a composite at the atom `1`
  (`exists_composite_arrowTyping`), continuing from a presentation of it (#572's `exists_presents`),
  itself in the fragment.

**Source contract.** The statements are `CaseTyped.ContextualCutContexts`'; its source contract is
theirs. The facts used, none changed: #572 (`CaseTyped.ContextualCutsProofs`):
`inFragment_of_presents` and `exists_presents` (ll. 675 and 768); `exists_composite_arrowTyping`
(`CaseTyped.ArrowCategory`, l. 453).

**What is not claimed.** Nothing beyond the statements: no test beyond `SplitOrVarPointTestClass`,
no context beyond finite sequences of actual cuts with arrows of the fragment, no category or
quotient, no converse or full abstraction. The raw observations stay apart from `P_sh`, and `≃_c`
stays the equality for functional substitution. No closure of B1.5 or of C3; nothing at N; nothing
about HoTT, dependent types or identity types.

**Choices made here.**
- *The fillings are proved by induction on the relation*, every step's execution and presentation
  being a hypothesis, never chosen.
- *Existence cuts the pre-factors first*, at the atom `1`, the fixed typing's; any order would do.

**Choice.** `Classical.choice` is used by every theorem that mentions a filling, through
`CompositeExecution` (`SiteRelocation.relocate`); `exists_filling` and `fillingExists_holds` also
through `exists_presents`, which chooses the cases of a presentation.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated, proved: `fillingExists_holds`
(G1.comp, given S0.*, S1.wire and L.hMGU) and `fillingClosure_holds` (G1.comp, given S0.* and
S1.wire). Support, proved: `filling_nil_iff`, `filling_single_pre_iff`, `inFragment_of_filling` and
`exists_filling` (S0.exec). Private helpers have no rows.

**Imports.** `CaseTyped.ContextualCutContexts`, the statements; `CaseTyped.ContextualCutsProofs`,
for #572's lemmas on presentations of composites; `CaseTyped.ContextualSufficiencyFullTable`, for
#571's contracts. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace ContextualCutContexts

open ConstantSplitCensus BoundaryTestCensus ContextualSufficiency ContextualSufficiencyFull
  ContextualCuts

/-! ## 1. Cut contexts and their fillings -/

section Fillings

/-- **The empty context's one filling of an arrow is the arrow itself** (support; ledger S0.exec):
neither a pre-factor nor a post-factor is left to cut. Choice: through `Filling`'s
`CompositeExecution`. -/
theorem filling_nil_iff {l r : Cases} : Filling ⟨[], []⟩ l r ↔ r = l := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .hole _

/-- **The fillings of one pre-factor alone** (support; ledger S0.exec): the presentations of the
composites of `u` before `l`, `l ∘ u`, at every cut atom, execution and relocation. Choice: through
`CompositeExecution`. -/
theorem filling_single_pre_iff {D : CaseSort genSignature.Base} {u l r : Cases} :
    Filling ⟨[(D, u)], []⟩ l r ↔ ∃ (b : Nat) (E : RawConstellation signature),
      CompositeExecution b (caseStars u) (caseStars l) E ∧ Presents E r := by
  constructor
  · intro h
    cases h with
    | pre hE hn h' =>
      obtain rfl := filling_nil_iff.mp h'
      exact ⟨_, _, hE, hn⟩
  · rintro ⟨b, E, hE, hr⟩
    exact .pre hE hr (.hole r)

/-- **Every filling is an arrow of the fragment, by induction on the filling** (support; ledger
S0.exec): each step's presentation is an arrow of the fragment (#572's `inFragment_of_presents`),
from the far type of a pre-factor just cut, or to the far type of a post-factor. Choice: through
`inFragment_of_presents`. -/
theorem inFragment_of_filling {K : CutContext} {l r : Cases} (hr : Filling K l r) :
    ∀ {A B A' B' : CaseSort genSignature.Base}, CutContextAt A B A' B' K → InFragment A B l →
      InFragment A' B' r := by
  induction hr with
  | hole l =>
    intro A B A' B' hK hl
    have hA : A' = A := hK.1
    have hB : B' = B := hK.2
    subst hA hB
    exact hl
  | pre hE hn _ ih =>
    intro A B A' B' hK hl
    obtain ⟨⟨hu, hus⟩, hvs⟩ := hK
    exact ih ⟨hus, hvs⟩ (inFragment_of_presents hu hl hE hn)
  | post hE hn _ ih =>
    intro A B A' B' hK hl
    obtain ⟨hus, hv, hvs⟩ := hK
    exact ih ⟨hus, hvs⟩ (inFragment_of_presents hl hv hE hn)

/-- **Every filling is an arrow of the fragment, proved** (generated; ledger G1.comp, given S0.* and
S1.wire; the statement `fillingClosure`): `inFragment_of_filling`. Choice: through
`CompositeExecution`. -/
theorem fillingClosure_holds : fillingClosure :=
  fun _ _ _ _ _ hK _ hl _ hr => inFragment_of_filling hr hK hl

/-- **With principal unifiers, a context of given lists has a filling** (support; ledger S0.exec):
the pre-factors are cut first, then the post-factors, each by a composite at the atom `1`
(`exists_composite_arrowTyping`) and a presentation of it (#572's `exists_presents`), an arrow of
the fragment (`inFragment_of_presents`). Choice: through `exists_presents`. -/
theorem exists_filling (hMGU : HMGU) {us : List (CaseSort genSignature.Base × Cases)}
    {vs : List (Cases × CaseSort genSignature.Base)} :
    ∀ {A B A' B' : CaseSort genSignature.Base} {l : Cases}, CutContextAt A B A' B' ⟨us, vs⟩ →
      InFragment A B l → ∃ r, Filling ⟨us, vs⟩ l r := by
  induction us with
  | nil =>
    induction vs with
    | nil =>
      intro A B A' B' l _ _
      exact ⟨l, .hole l⟩
    | cons q vs ih =>
      intro A B A' B' l hK hl
      obtain ⟨hus, hv, hvs⟩ := hK
      obtain ⟨E, hE⟩ := exists_composite_arrowTyping hMGU hl hv
      obtain ⟨n, hn⟩ := exists_presents hl hv hE
      obtain ⟨r, hr⟩ := ih ⟨hus, hvs⟩ (inFragment_of_presents hl hv hE hn)
      exact ⟨r, .post hE hn hr⟩
  | cons p us ih =>
    intro A B A' B' l hK hl
    obtain ⟨⟨hu, hus⟩, hvs⟩ := hK
    obtain ⟨E, hE⟩ := exists_composite_arrowTyping hMGU hu hl
    obtain ⟨n, hn⟩ := exists_presents hu hl hE
    obtain ⟨r, hr⟩ := ih ⟨hus, hvs⟩ (inFragment_of_presents hu hl hE hn)
    exact ⟨r, .pre hE hn hr⟩

/-- **With principal unifiers, every context has a filling by every arrow, proved** (generated;
ledger G1.comp, given S0.*, S1.wire and L.hMGU; the statement `fillingExists`): `exists_filling`.
Choice: through `exists_presents`. -/
theorem fillingExists_holds : fillingExists := by
  intro hMGU A B A' B' K hK l hl
  cases K
  exact exists_filling hMGU hK hl

end Fillings

end ContextualCutContexts

end TranscendentalSyntax.MLL.CaseTyped
