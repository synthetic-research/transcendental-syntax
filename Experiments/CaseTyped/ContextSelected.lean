import Experiments.CaseTyped.CutDischarge

/-!
# R_c⁺: the selected composites of a context with a candidate that may have no star

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module joins four results that are on main, as the reviews
of #512, #514, #516 and #517 ask: #510's count and `ContextOK` theorem for the composites of a
context with a candidate (`CaseTyped.ContextComposition`), H3c's selected execution with its
nonempty conservativity and empty-factor absorption (#512, `CaseTyped.CutDischarge`), HD4c's flat
probe (#514, `CaseTyped.ContextProbe`) and the exact separation of `ContextOK` from reachable
functionality (#516, `CaseTyped.ContextDeterminacy`). #517's bridge
(`PlainArrowShape.of_perStarArrow`) makes a per-star arrow a factor of H3c's fragment, so that the
candidate `M` may have no star: its composite with the context is then taken by the selected
execution, a supplied rule, not by ordinary execution. The statements are joined one at a time;
"What it proves" lists those that are here so far.

**What it proves.** For a case-defined `p : Γ → A` and a per-star arrow `M` at `A → B`
(`PerStarArrow`: finite, typed, of the arrow shape star by star, no split condition), with or
without a star, between generated types, each of which has a closed value, and every selected
composite `E` of `p` then `M` (`SelectedCompositeExecution`: a selected execution of the cut at
`A`, at some relocations of a composite), for every representative and principal solution that
`IsSelectedExecution` admits:
- *The two cases* (`selectedComposite_iff_composite`, `selectedComposite_iff_eq_empty`,
  `selectedComposite_iff_cases`). With a star in `M`, the selected composites are exactly the
  composites (`CompositeExecution`), by #512's nonempty conservativity. With no star in `M`, the
  one selected composite is the empty constellation, by #512's empty-factor absorption, with no
  `HMGU`. Both through `PlainArrowShape.of_perStarArrow`. Which case holds is decided by a search
  below `M`'s support (`exists_occurs_or_forall_not_occurs`).

**Source contract.**
- The review of #517 (review 6154361203), item 8: "Integrate #512/#514/#516 with the new per-star
  bridge: selected composite exact input-admission counts, membership iff ContextOK and CaseArrow
  equivalence iff ContextOK ∧ ReachablyFunctional for possibly empty M on inhabited generated
  sorts. Empty M gives E empty, zero counts, vacuously functional but ContextOK/membership false.
  Keep existence separate; empty M needs no HMGU"; and item 4: "Use nonempty conservativity and
  empty absorption, not reinterpretation of ordinary execution".
- The review of #514 (review 6154126624), item 7: "integrate #512 via
  PlainArrowShape.of_perStarArrow and extend flat count and ContextOK iff shaped/exhaustive to
  selected composites including empty M at inhabited sorts".
- The review of #516 (review 6154289915), item 7: "Integrate #512's selected execution and #514's
  flat probe for empty M on inhabited generated sorts: absorption implies empty relation (hence
  reachable functionality vacuously), ContextOK false, no membership/CaseArrow equivalence; keep
  empty mathematical source types separate".
- The review of #512 (review 6149883564), item 7: "For nonempty M use #512's conservativity; for
  empty M use absorption, zero admission counts and #510's not_contextOK_of_forall_not_occurs …
  Retain a separate existence theorem and the appropriate PerStarArrow bridge"; and the review of
  #510 (review 6149573767), P2: "An empty constellation at an inhabited sort is not an empty
  mathematical type".
- The H3c record, #58 comment 7327471280 (its body, line by line): H3c.2, l. 19 ("on any cut with
  both nonempty per-star shaped factors every saturated diagram discharges, so selected execution
  and IsExecution have the same admissible outputs"); H3c.1, l. 13 ("Thus the selected classes
  satisfying CutDischarged are Q in all four cases"); H3c.3, l. 25 (the blank bystander: "Need a
  typed boundary obligation/context") and l. 27 ("An operational selection rule does not repair
  arrow formation by itself").
- The HD4 record, issuecomment-7327782545: its setting, l. 3 ("Empty mathematical contexts remain
  an extension of H3c, not existing CaseArrow objects"); HD4c, l. 21 ("for empty M anchoring
  rejects incomplete paths"); HD4e, l. 33 ("H3c empty factors require the separate cut-discharge
  extension").

**What is not claimed.**
- Anything at a sort with no closed value: no empty type, no arrow from or to one, and no extension
  of D1-b, IC6 or any other result to empty sorts. An `M` with no star is the empty constellation
  at inhabited sorts. No initial object, and no category with empty carriers: the finite
  total-function table category is a later step.
- That the selection is derived: `IsSelectedExecution` is #512's supplied rule, read here in its
  composite form, and cut discharge is not derived from the pole. The typed boundary obligations
  stay open (`CaseTyped.CutDischargeCalibration`'s blank bystander).
- Anything about the ordinary composites of an empty factor, which are H3b's and #512's
  (`CaseTyped.EmptyTypeCalibration`, `tableExecutionExists_holds`): conservativity is stated with a
  star in `M` only, and nothing here reinterprets ordinary execution.
- That a selected composite is a case-defined arrow itself; an empty `p` (a case-defined arrow has
  a star); dependent formation, comprehension or an internal contextual judgement; a closure of C3
  or of B1.5.
- No definition of Gate 0, no target, no `ContextOK`, no `ReachablyFunctional`, no
  `IsSelectedExecution` and no existing statement is changed: every declaration here is new.

**Choices made here.**
- *A selected composite* is #512's `SelectedCompositeExecution a p M E`, at some relocations of a
  composite, as `CompositeExecution` is. Each statement is about one selected composite, with every
  representative behind it; existence is stated apart.
- *A star in `M`* is `∃ j, (M j).isSome = true`, as #510, #514 and #516 ask it; *no star* is
  `∀ j, ¬ Occurs M j`, as #512's absorption and #510's `not_contextOK_of_forall_not_occurs` ask it.
  The case split is decided below the support's bound, with no excluded middle.
- *The domain* is the generated types, each inhabited (`sortInhabited_gen`), also where a proof
  uses no typing (the two cases), so that nothing is stated at a sort with no closed value.
- *The ledger* writes the selection as #512 does: `IsSelectedExecution` is a supplied row (S0.exec),
  so each row that rests on it gives S0.* with S1.wire, and each docstring names it.

**Choice.** `Classical.choice` is used by every declaration whose statement mentions a selected
composite or the flat probe, through `SelectedCompositeExecution` and the probe's cut union (the
relocations and `freezeRay`, as in `CaseTyped.CutDischarge`), and by the support lemmas that rest on
IC6 or D1-a. The support lemmas that read only a constellation's stars, its relation or a count use
none.

**Ledger** (plan §4). Scope: base. Supplied here: nothing; the selection is #512's
`IsSelectedExecution` (supplied, S0.exec). Generated here, each given S0.* and S1.wire, with the
H3c and HD4 records: the theorems about selected composites and the flat probe (G1.comp; G1.D4 for
the equivalence to a case-defined arrow; G1.rel for the probe's zero count). Support: the lemmas on
stars, admission, relations and membership (S0.sequent) and on counts (S0.psh).

**Imports.** `CaseTyped.CutDischarge`, for #512 and #517 (`SelectedCompositeExecution`,
`selectedConservativeNonempty_holds`, `selectedEmptyAbsorbs_holds`,
`PlainArrowShape.of_perStarArrow`); and, as their statements are joined, the context track's
modules, each for the theorems it holds. Through them `CaseTyped.Members` (`exists_lt_or_not`),
`CaseTyped.ArrowPlacement` (`PerStarArrow`, `perStarArrow_of_rcShaped`) and
`CaseTyped.InternalCompleteness` (`exists_occurs_of_rcShaped`). It imports no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## A star or none

A per-star arrow has finite support, so whether it has a star is decided by a search below the
bound: the two cases of this module are a case split with no excluded middle. -/

section Stars

/-- **A constellation with finite support has a star or none** (support; ledger S0.sequent), decided
by a search below its bound (`exists_lt_or_not`), with no choice. For a per-star arrow `M`
(`PerStarArrow.support`) these are the two cases of its selected composites. -/
theorem exists_occurs_or_forall_not_occurs {f : RawConstellation signature}
    (h : ∃ N, f.SupportBelow N) : (∃ k, Occurs f k) ∨ ∀ k, ¬ Occurs f k := by
  obtain ⟨N, hN⟩ := h
  rcases exists_lt_or_not (P := fun k => Occurs f k)
      (fun k => Decidable.em ((f k).isSome = true)) N with ⟨k, -, hk⟩ | hno
  · exact .inl ⟨k, hk⟩
  · exact .inr fun k hk => hno ⟨k, hN k hk, hk⟩

end Stars

/-! ## The two cases of a selected composite

The review of #517, item 4: "Use nonempty conservativity and empty absorption, not reinterpretation
of ordinary execution". A case-defined `p` and a per-star arrow `M` are factors of H3c's fragment
(`PlainArrowShape.of_perStarArrow`, #517's bridge), and `p` has a star. So with a star in `M`,
#512's nonempty conservativity applies, and with none, its empty-factor absorption. Neither uses
`HMGU`, and neither reads the sorts: the statements are at the generated types because this
module's domain is. -/

section Cases

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **With a star in `M`, the selected composites of `p` then `M` are its composites** (generated;
ledger G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec);
the review of #512, item 7: "For nonempty M use #512's conservativity"; H3c.2, #58 record
7327471280, l. 19: "on any cut with both nonempty per-star shaped factors every saturated diagram
discharges, so selected execution and IsExecution have the same admissible outputs"): for a
case-defined `p : Γ → A` and a per-star arrow `M` at `A → B` with a star, at the generated types,
`E` is a selected composite of `p` then `M` (`SelectedCompositeExecution`) iff it is a composite
(`CompositeExecution`). This is #512's nonempty conservativity
(`selectedConservativeNonempty_holds`), whose factors are of H3c's fragment by #517's bridge
(`PlainArrowShape.of_perStarArrow`): `M` as it is, and `p` as an R_c-shaped arrow, which is a
per-star arrow (`perStarArrow_of_rcShaped`) with a star (`exists_occurs_of_rcShaped`). No `HMGU`. -/
theorem selectedComposite_iff_composite (hg : κ g = some G) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true)
    (E : RawConstellation signature) :
    SelectedCompositeExecution a p M E ↔ CompositeExecution a p M E :=
  (selectedConservativeNonempty_holds a p M
    (PlainArrowShape.of_perStarArrow (perStarArrow_of_rcShaped hg hp.1.toRcShaped))
    (PlainArrowShape.of_perStarArrow hM) (exists_occurs_of_rcShaped hp.1.toRcShaped) hMne).2 E

/-- **With no star in `M`, the one selected composite of `p` then `M` is the empty constellation**
(generated; ledger G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution`
(S0.exec); the review of #512, item 7: "for empty M use absorption"; the review of #517, item 8:
"Empty M gives E empty"): for a case-defined `p : Γ → A` and a per-star arrow `M` at `A → B` with
no star, at the generated types, `E` is a selected composite of `p` then `M` iff `E` is the empty
constellation. This is #512's empty-factor absorption (`selectedEmptyAbsorbs_holds`), the second
factor being the one with no star, through #517's bridge. No `HMGU`: the iff includes that the
empty constellation is a selected composite. `M` is the empty constellation at inhabited sorts, not
an empty type (the review of #510, P2). -/
theorem selectedComposite_iff_eq_empty (hg : κ g = some G) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) (hM₀ : ∀ j, ¬ Occurs M j) (E : RawConstellation signature) :
    SelectedCompositeExecution a p M E ↔ E = emptyConstellation signature :=
  (selectedEmptyAbsorbs_holds a p M
    (PlainArrowShape.of_perStarArrow (perStarArrow_of_rcShaped hg hp.1.toRcShaped))
    (PlainArrowShape.of_perStarArrow hM) (.inr hM₀)).2 E

/-- **The selected composites of `p` then `M`, in the two cases** (generated; ledger G1.comp, given
S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec); the review of #517,
item 4: "Use nonempty conservativity and empty absorption, not reinterpretation of ordinary
execution"): for a case-defined `p : Γ → A` and a per-star arrow `M` at `A → B`, at the generated
types, `E` is a selected composite of `p` then `M` iff either `M` has a star and `E` is a
composite (`selectedComposite_iff_composite`), or `M` has none and `E` is the empty constellation
(`selectedComposite_iff_eq_empty`). Which holds is decided by a search below `M`'s support
(`exists_occurs_or_forall_not_occurs`), so the statements below, which are for every per-star `M`,
split on it with no excluded middle. -/
theorem selectedComposite_iff_cases (hg : κ g = some G) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) (E : RawConstellation signature) :
    SelectedCompositeExecution a p M E ↔
      ((∃ j, (M j).isSome = true) ∧ CompositeExecution a p M E) ∨
        ((∀ j, ¬ Occurs M j) ∧ E = emptyConstellation signature) := by
  constructor
  · intro hE
    rcases exists_occurs_or_forall_not_occurs hM.support with hMne | hM₀
    · exact .inl ⟨hMne, (selectedComposite_iff_composite hg hp hM hMne E).mp hE⟩
    · exact .inr ⟨hM₀, (selectedComposite_iff_eq_empty hg hp hM hM₀ E).mp hE⟩
  · rintro (⟨hMne, hE⟩ | ⟨hM₀, hE⟩)
    · exact (selectedComposite_iff_composite hg hp hM hMne E).mpr hE
    · exact (selectedComposite_iff_eq_empty hg hp hM hM₀ E).mpr hE

end Cases

end TranscendentalSyntax.MLL.CaseTyped
