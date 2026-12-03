import Experiments.CaseTyped.ContextComposition
import Experiments.CaseTyped.ContextDeterminacy
import Experiments.CaseTyped.ContextProbe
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
execution, a supplied rule, not by ordinary execution. Its fixtures are in
`CaseTyped.ContextSelectedCalibration`.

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
- *The exact input-admission count* (`selectedComposite_admitsInput_count`): at each pair `(γ, y)`
  of `R_p`, so at each closed input `γ` with `y = p(γ)`, for every `n`, exactly `n` occurrences of
  `E` admit `γ` iff exactly `n` stars of `M` admit `y`, iff `M ⊎ [−i(y)]` has `n` anchored diagram
  classes: #510's count, for selected composites, with its correspondence between the two
  (`selectedComposite_admitsInput_correspondence`). With no star in `M` both counts are zero, at
  every input (`selectedComposite_admitsInput_count_empty`).
- *Membership* (`selectedComposite_arrowSequent_iff_contextOK`): `E` is a member of `⊢ Γ^⊥, B` iff
  `ContextOK p M`; and `E` is R_c-shaped and exhaustive iff `ContextOK p M`
  (`selectedComposite_rcShaped_exhaustive_iff_contextOK`). With no star in `M` both sides are false
  (`selectedComposite_not_arrowSequent_empty`), each because `Γ` has a closed value: `p` relates it
  to something that no star admits, and a member would admit it (`not_arrowSequent_empty`).
- *Equivalence to a case-defined arrow* (`selectedComposite_equivC_caseArrow_iff`): `E` is `≃_c`
  to a case-defined arrow iff `ContextOK p M` and `ReachablyFunctional p M`. The relation of `E`
  is `R_M ∘ R_p` (`selectedComposite_arrowRel_iff`), functional iff `M` is reachably functional
  (`selectedComposite_functional_iff_reachablyFunctional`). With no star in `M`
  (`selectedComposite_equivC_caseArrow_empty`): the relation of `E` is empty, `M` is reachably
  functional, vacuously, `ContextOK` fails, and no case-defined arrow is `≃_c` to `E`. Under
  `ContextOK` the candidate has a star (`exists_occurs_of_contextOK`), so the selected composites
  are the composites (`selectedComposite_iff_composite_of_contextOK`), and the theorems of #510
  and #516 that assume `ContextOK` hold of them as they stand.
- *The flat probe* (`flatAnchoredClassCount_iff_selectedComposite`): at each pair `(γ, y)` of
  `R_p` and any relocations of a composite, the complete paths of HD4c's flat probe at `γ` form
  `n` classes iff exactly `n` occurrences of `E` admit `γ`; #514's comparison, which asks `M` a
  star, for selected composites, which do not. With no star in `M` the flat count is zero at every
  closed input (`flatAnchoredClassCount_iff_eq_zero`).
- *Existence, kept apart.* With a star in `M`, a selected composite exists under `HMGU`
  (`exists_selectedComposite`). With none, one exists with no hypothesis on unifiers
  (`exists_selectedComposite_empty`); and the empty constellation is a per-star arrow between any
  generated types (`perStarArrow_empty`), so that case is not void.
- *The statements, joined* (`contextSelected`): existence in each case; and for every selected
  composite, the count, the flat count, membership iff `ContextOK`, and `≃_c` to a case-defined
  arrow iff `ContextOK` and reachable functionality.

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
  star in `M` only, and nothing here reinterprets ordinary execution. The calibration has one case
  with no star in `M` where every ordinary composite has a star, so that none is the selected
  composite.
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
  uses no typing (the two cases), so that no statement about a selected composite, a membership or
  a candidate is made at a sort with no closed value. Two support lemmas read only whether a
  constellation has a star, and are stated over any sort signature, as `CaseTyped.AnchoredProbes`
  states its lemmas on admission: `occurs_of_admitsInput` and `not_arrowRel_of_forall_not_occurs`.
- *Counts* are `ClassCount` with equality on indices, at the pairs of `R_p`, as #510 states them;
  "zero" is: the count is `n` iff `n = 0`. With no star in `M` the occurrences' count is zero at
  every term `γ`, closed or not.
- *The flat count's zero* is stated at closed `γ`, where #514's count theorem is; the probe's
  relocations are any that `CompositeRelocations` admits, not the selected composite's.
- *Existence per case*: two statements, the second with no hypothesis on unifiers.
- *The ledger* writes the selection as #512 does: `IsSelectedExecution` is a supplied row (S0.exec),
  so each row that rests on it gives S0.* with S1.wire, and each docstring names it.

**Choice.** `Classical.choice` is used by every declaration whose statement mentions a selected
composite, through `SelectedCompositeExecution` (the cut union's relocations and `freezeRay`, as in
`CaseTyped.CutDischarge`): the fourteen `selectedComposite_…` theorems, `exists_selectedComposite`,
`exists_selectedComposite_empty` and `contextSelected`; by `flatAnchoredClassCount_iff_eq_zero`, as
by `flatAnchoredClassCount_iff_selectedComposite`, through the flat probe's relocations; by
`not_arrowSequent_empty`, through D1-a with IC6 (`arrowSequent_iff_rcShaped_exhaustiveAt`); and by
`exists_occurs_of_contextOK`, through IC6. Choice-free: `exists_occurs_or_forall_not_occurs`,
`ClassCount.iff_eq_zero`, `occurs_of_admitsInput`, `not_arrowRel_of_forall_not_occurs`,
`reachablyFunctional_of_forall_not_occurs` and `perStarArrow_empty`.

**Ledger** (plan §4). Scope: base. Supplied here: nothing; the selection is #512's
`IsSelectedExecution` (supplied, S0.exec), and each row that rests on it gives S0.* and S1.wire.
Generated here, with the H3c and HD4 records: the two cases (`selectedComposite_iff_composite`,
`selectedComposite_iff_eq_empty`, `selectedComposite_iff_cases`), the counts and their
correspondence (`selectedComposite_admitsInput_correspondence`,
`selectedComposite_admitsInput_count`, `selectedComposite_admitsInput_count_empty`), membership and
shape (`selectedComposite_arrowSequent_iff_contextOK`,
`selectedComposite_rcShaped_exhaustive_iff_contextOK`, `selectedComposite_not_arrowSequent_empty`),
the relation (`selectedComposite_arrowRel_iff`,
`selectedComposite_functional_iff_reachablyFunctional`), the case under `ContextOK`
(`selectedComposite_iff_composite_of_contextOK`), the flat count against the selected composites
(`flatAnchoredClassCount_iff_selectedComposite`) and existence with no star
(`exists_selectedComposite_empty`), all G1.comp, given S0.*, S1.wire; existence with a star
(`exists_selectedComposite`; G1.comp, given S0.*, S1.wire, L.hMGU); the equivalence to a
case-defined arrow (`selectedComposite_equivC_caseArrow_iff`,
`selectedComposite_equivC_caseArrow_empty`; G1.D4, given S0.*, S1.wire); the joined statement
(`contextSelected`; G1.D4, given S0.*, S1.wire, L.hMGU); and the flat probe's zero count
(`flatAnchoredClassCount_iff_eq_zero`; G1.rel, given S0.*, S1.wire). Support:
`exists_occurs_or_forall_not_occurs`, `occurs_of_admitsInput`, `not_arrowSequent_empty`,
`not_arrowRel_of_forall_not_occurs`, `reachablyFunctional_of_forall_not_occurs`,
`exists_occurs_of_contextOK` and `perStarArrow_empty` (S0.sequent), and `ClassCount.iff_eq_zero`
(S0.psh).

**Imports.** `CaseTyped.CutDischarge`, for #512 and #517 (`SelectedCompositeExecution`,
`selectedConservativeNonempty_holds`, `selectedEmptyAbsorbs_holds`,
`PlainArrowShape.of_perStarArrow`, `plainArrowShape_empty`); `CaseTyped.ContextComposition`, for
#510 (`composite_admitsInput_count`, `composite_admitsInput_correspondence`,
`composite_rcShaped_exhaustive_iff_contextOK`, `not_contextOK_of_forall_not_occurs`,
`contextComposition`); `CaseTyped.ContextDeterminacy`, for #516 (`ReachablyFunctional`,
`composite_arrowSequent_iff_contextOK`, `composite_functional_iff_reachablyFunctional`,
`composite_equivC_caseArrow_iff`); and `CaseTyped.ContextProbe`, for #514
(`FlatAnchoredClassCount`, `flatAnchoredClassCount_iff_classCount`). Through them
`CaseTyped.Composition`
(`composite_perStarArrows`), `CaseTyped.Members` (`exists_lt_or_not`,
`arrowSequent_iff_rcShaped_exhaustiveAt`, `equivC_caseArrow_iff_arrowSequent_functional`),
`CaseTyped.ArrowPlacement` (`PerStarArrow`, `perStarArrow_of_rcShaped`, `arrowShape_of_rcShaped`),
`CaseTyped.InternalCompleteness` (`exists_occurs_of_rcShaped`), `CaseTyped.ContextSpecialization`
(`ContextOK`), `CaseTyped.AnchoredProbes` (`AdmitsInput`, `AnchoredClassCount`,
`anchoredClassCount_iff_classCount`, `exists_admitsInput_of_arrowRel`), `CaseTyped.ArrowRelations`
(`isValue_of_arrowRel`, `exhaustiveAt_iff_arrowRel`), `CaseTyped.DeterminacyCriterion`
(`arrowSequent_iff_exhaustiveAt`), `CaseTyped.CoPoints` (`typed_empty`), `CaseTyped.Shadows`
(`ClassCount`), `CaseTyped.Sorts` (`sortInhabited_gen`) and the library's `not_occurs_empty`.
It imports no calibration module; `CaseTyped.ContextSelectedCalibration` imports it, and no other
module does.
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

/-! ## The exact input-admission count

#510's count (`composite_admitsInput_count`), for every selected composite. With no star in `M`
both counts are zero: the selected composite is the empty constellation, and no star of `M` admits
anything. -/

section Count

/-- **No instance, no class** (support; ledger S0.psh): when nothing satisfies `P`, the classes
among the `P`s number `n` iff `n = 0`. The empty family of representatives covers, and a
representative would be an instance. No choice. -/
theorem ClassCount.iff_eq_zero {α : Type} {P : α → Prop} {r : α → α → Prop}
    (h : ∀ a, ¬ P a) (n : Nat) : ClassCount P r n ↔ n = 0 := by
  constructor
  · rintro ⟨rep, hP, -, -⟩
    cases n with
    | zero => rfl
    | succ n => exact absurd (hP ⟨0, Nat.succ_pos n⟩) (h _)
  · rintro rfl
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun a ha => absurd ha (h a)⟩

/-- **A star that admits an input occurs** (support; ledger S0.sequent): `AdmitsInput` names the
star. So a constellation with no star admits no input. No choice. -/
theorem occurs_of_admitsInput {S : SortSignature} {L : Location S} {i : StableSite}
    {M : RawConstellation signature} {x : Term signature} {k : Nat}
    (h : AdmitsInput S L i M x k) : Occurs M k := by
  obtain ⟨s, -, -, -, hs, -⟩ := h
  unfold Occurs
  rw [hs]
  rfl

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **#510's correspondence, for a selected composite: at `(γ, y)` in `R_p`, the occurrences that
admit `γ` are the stars of `M` that admit `y`** (generated; ledger G1.comp, given S0.*, S1.wire,
with the supplied selection `IsSelectedExecution` (S0.exec); the review of #510, item 1: "a
bijection between residual occurrences admitting γ and stars of M admitting the unique y related to
γ by p … preserve it as a primary mathematical result"): for a case-defined `p : Γ → A`, a per-star
arrow `M : A → B`, with or without a star, and every selected composite `E`, a map `jOf` from the
occurrences of `E` to star indices carries, at each pair `(γ, y)` of `R_p`, the occurrences of `E`
that admit `γ` one to one onto the stars of `M` that admit `y`. With a star in `M`, `E` is a
composite and this is #510's correspondence (`composite_admitsInput_correspondence`), `jOf` an
occurrence's star of `M`. With none, `E` has no occurrence and no star of `M` admits anything: both
sides are empty. -/
theorem selectedComposite_admitsInput_correspondence (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    {E : RawConstellation signature} (hE : SelectedCompositeExecution a p M E) :
    ∃ jOf : E.Occurrence → Nat, ∀ γ y,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
      (∀ o, AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ o.val →
        AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y (jOf o)) ∧
      (∀ o o', AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ o.val →
        AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ o'.val → jOf o = jOf o' →
          o = o') ∧
      ∀ j, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y j →
        ∃ o, AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ o.val ∧ jOf o = j := by
  rcases (selectedComposite_iff_cases hg hp hM E).mp hE with ⟨hMne, hE'⟩ | ⟨hM₀, rfl⟩
  · exact composite_admitsInput_correspondence hg ha hb hp hM hMne hE'
  · exact ⟨fun _ => 0, fun _ _ _ =>
      ⟨fun o => absurd o.property (not_occurs_empty signature o.val),
        fun o => absurd o.property (not_occurs_empty signature o.val),
        fun j hj => absurd (occurs_of_admitsInput hj) (hM₀ j)⟩⟩

/-- **The exact input-admission count of a selected composite** (generated; ledger G1.comp, given
S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec); the review of #517,
item 8: "selected composite exact input-admission counts … for possibly empty M on inhabited
generated sorts"; HD4e, issuecomment-7327782545, l. 33: "the number of residual occurrences whose
input admits γ equals |K_M(p(γ))|"): for a case-defined `p : Γ → A`, a per-star arrow
`M : A → B`, with or without a star, every selected composite `E`, and `(γ, y)` in `R_p` (so `γ`
is a closed value of `Γ` and `y = p(γ)`), for every `n`, exactly `n` occurrences of `E` admit `γ`
iff exactly `n` stars of `M` admit `y`, iff `M ⊎ [−i(y)]` has exactly `n` anchored diagram
classes, HD4b's `A_M(y)`. With a star in `M`, `E` is a composite and this is #510's count
(`composite_admitsInput_count`). With none, `E` is the empty constellation and both counts are
zero (`ClassCount.iff_eq_zero`), the anchored count being the count of admitting stars for every
per-star arrow (`anchoredClassCount_iff_classCount`). Counts are `ClassCount` with equality on
indices: actual occurrences, not shadows or distinct residual terms. -/
theorem selectedComposite_admitsInput_count (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    {E : RawConstellation signature} (hE : SelectedCompositeExecution a p M E)
    {γ y : Term signature}
    (hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y)
    (n : Nat) :
    (ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n ↔
        ClassCount (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y) Eq n) ∧
      (ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n ↔
        AnchoredClassCount (arrowLocation κ a b) (rootSite 0) M y n) := by
  rcases (selectedComposite_iff_cases hg hp hM E).mp hE with ⟨hMne, hE'⟩ | ⟨hM₀, rfl⟩
  · exact composite_admitsInput_count hg ha hb hp hM hMne hE' hpy n
  · have hcount : ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0)
          (emptyConstellation signature) γ) Eq n ↔
        ClassCount (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y) Eq n :=
      (ClassCount.iff_eq_zero
        (fun k h => not_occurs_empty signature k (occurs_of_admitsInput h)) n).trans
        (ClassCount.iff_eq_zero (fun k h => hM₀ k (occurs_of_admitsInput h)) n).symm
    have hy : IsValue genSignature A y := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans hg)
      (arrowLocation_sortAt_output.trans ha) hpy).2
    exact ⟨hcount, hcount.trans (anchoredClassCount_iff_classCount SortOracle.gen
      rootSite_zero_ne_one ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
      hM.shape hM.typed hy n).symm⟩

/-- **With no star in `M`, the counts are zero** (generated; ledger G1.comp, given S0.*, S1.wire,
with the supplied selection `IsSelectedExecution` (S0.exec); the review of #517, item 8: "Empty M
gives E empty, zero counts"): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B` with no
star, and every selected composite `E`,
- at every input `γ`, closed or not, the occurrences of `E` that admit `γ` number `n` iff `n = 0`;
- at every `y`, the stars of `M` that admit `y` number `n` iff `n = 0`.

`E` is the empty constellation (`selectedComposite_iff_eq_empty`), and a star that admits an input
occurs (`occurs_of_admitsInput`). -/
theorem selectedComposite_admitsInput_count_empty (hg : κ g = some G) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) (hM₀ : ∀ j, ¬ Occurs M j) {E : RawConstellation signature}
    (hE : SelectedCompositeExecution a p M E) :
    (∀ γ n, ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n ↔
        n = 0) ∧
      ∀ y n, ClassCount (AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) M y) Eq n ↔
        n = 0 := by
  obtain rfl := (selectedComposite_iff_eq_empty hg hp hM hM₀ E).mp hE
  exact ⟨fun γ n => ClassCount.iff_eq_zero
      (fun k h => not_occurs_empty signature k (occurs_of_admitsInput h)) n,
    fun y n => ClassCount.iff_eq_zero (fun k h => hM₀ k (occurs_of_admitsInput h)) n⟩

end Count

/-! ## Membership, and R_c-shape with exhaustiveness: `ContextOK`

#510's characterisation and #516's membership, for every selected composite. With no star in `M`
both sides fail, and each fails because the source `Γ` has a closed value `γ`
(`sortInhabited_gen`): the case-defined `p` relates `γ` to some `y` (IC6), which no star of `M`
admits, so `ContextOK` fails; and a member is exhaustive at its source (D1-a with IC6), so it would
have a star that admits `γ`, which the empty constellation has not. Over a source with no closed
value neither argument starts, and H3b's calibration has the empty constellation as a member of
the vacuous sequent (`Fixtures.emptyBlankArrowMembersDistinct_holds`, in
`CaseTyped.EmptyTypeCalibration`); nothing is claimed there. -/

section Membership

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **At the generated types, the empty constellation is no member of `⊢ Γ^⊥, B`** (support; ledger
S0.sequent; the review of #510, P2: "An empty constellation at an inhabited sort is not an empty
mathematical type"): a member is exhaustive at its source (D1-a with IC6,
`arrowSequent_iff_rcShaped_exhaustiveAt`), so some star of it admits each closed value of `Γ`; `Γ`
has one (`sortInhabited_gen`), and the empty constellation has no star. The inhabitation of `Γ` is
used here, for that value. -/
theorem not_arrowSequent_empty (hg : κ g = some G) (hb : κ b = some B) :
    ¬ arrowSequent κ g b (emptyConstellation signature) := fun h => by
  obtain ⟨γ, hγ⟩ := sortInhabited_gen G
  obtain ⟨k, s, -, -, -, hs, -⟩ := ((arrowSequent_iff_rcShaped_exhaustiveAt hg hb).mp h).2 γ hγ
  cases hs

/-- **Every selected composite of `p` then `M` is R_c-shaped and exhaustive iff `ContextOK p M`**
(generated; ledger G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution`
(S0.exec); the review of #514, item 7: "extend flat count and ContextOK iff shaped/exhaustive to
selected composites including empty M at inhabited sorts"; the review of #512, item 7): for a
case-defined `p : Γ → A`, a per-star arrow `M : A → B`, with or without a star, and every selected
composite `E`, at the generated types. With a star in `M`, `E` is a composite and this is #510's
characterisation (`composite_rcShaped_exhaustive_iff_contextOK`). With none, both sides fail: the
empty constellation is not R_c-shaped, an R_c-shaped arrow having a star
(`exists_occurs_of_rcShaped`), and `ContextOK` fails (#510's
`not_contextOK_of_forall_not_occurs`, which takes a closed value of the inhabited `Γ`). Nothing
about determinacy: `E` need not be a case-defined arrow. -/
theorem selectedComposite_rcShaped_exhaustive_iff_contextOK (hg : κ g = some G)
    (ha : κ a = some A) (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    {E : RawConstellation signature} (hE : SelectedCompositeExecution a p M E) :
    RcShaped κ (arrowPlacement g b) E ∧
        ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) G E ↔
      ContextOK κ g a b p M := by
  rcases (selectedComposite_iff_cases hg hp hM E).mp hE with ⟨hMne, hE'⟩ | ⟨hM₀, rfl⟩
  · exact composite_rcShaped_exhaustive_iff_contextOK hg ha hb hp hM hMne hE'
  · exact iff_of_false
      (fun h => let ⟨k, hk⟩ := exists_occurs_of_rcShaped h.1; not_occurs_empty signature k hk)
      (not_contextOK_of_forall_not_occurs hg ha hp hM₀)

/-- **A selected composite is a member of `⊢ Γ^⊥, B` iff `ContextOK p M`** (generated; ledger
G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec); the
review of #517, item 8: "membership iff ContextOK … for possibly empty M on inhabited generated
sorts. Empty M gives E empty, zero counts, vacuously functional but ContextOK/membership false"):
for a case-defined `p : Γ → A`, a per-star arrow `M : A → B`, with or without a star, and every
selected composite `E`, at the generated types. With a star in `M`, `E` is a composite and this is
#516's membership (`composite_arrowSequent_iff_contextOK`). With none, both sides are false
(`not_arrowSequent_empty`, `not_contextOK_of_forall_not_occurs`), each by a closed value of the
inhabited `Γ`. -/
theorem selectedComposite_arrowSequent_iff_contextOK (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    {E : RawConstellation signature} (hE : SelectedCompositeExecution a p M E) :
    arrowSequent κ g b E ↔ ContextOK κ g a b p M := by
  rcases (selectedComposite_iff_cases hg hp hM E).mp hE with ⟨hMne, hE'⟩ | ⟨hM₀, rfl⟩
  · exact composite_arrowSequent_iff_contextOK hg ha hb hp hM hMne hE'
  · exact iff_of_false (not_arrowSequent_empty hg hb)
      (not_contextOK_of_forall_not_occurs hg ha hp hM₀)

/-- **With no star in `M`, a selected composite is no member, and `ContextOK` fails** (generated;
ledger G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec);
the review of #516, item 7: "ContextOK false, no membership"): for a case-defined `p : Γ → A`, a
per-star arrow `M : A → B` with no star, and every selected composite `E`, both sides of
`selectedComposite_arrowSequent_iff_contextOK` are false. Each failure takes one closed value `γ`
of the source `Γ` (`sortInhabited_gen`), and that is where the proofs here use inhabitation:
- `ContextOK p M` fails because `p`, a member, relates `γ` to some `y` (IC6), and no star of `M`
  admits `y` (#510's `not_contextOK_of_forall_not_occurs`);
- `E`, the empty constellation (`selectedComposite_iff_eq_empty`), is no member because a member
  has a star that admits `γ` (`not_arrowSequent_empty`, by D1-a with IC6).

The two results cited, IC6 and D1-a, are themselves proved over a signature with a value of each
sort (`isValue_genValue`); they are used as they stand, at the generated types. -/
theorem selectedComposite_not_arrowSequent_empty (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hM₀ : ∀ j, ¬ Occurs M j) {E : RawConstellation signature}
    (hE : SelectedCompositeExecution a p M E) :
    ¬ arrowSequent κ g b E ∧ ¬ ContextOK κ g a b p M := by
  obtain rfl := (selectedComposite_iff_eq_empty hg hp hM hM₀ E).mp hE
  exact ⟨not_arrowSequent_empty hg hb, not_contextOK_of_forall_not_occurs hg ha hp hM₀⟩

end Membership

/-! ## Equivalence to a case-defined arrow

#516's exact separation, for every selected composite: `E` is `≃_c` to a case-defined arrow iff
`ContextOK p M` and `ReachablyFunctional p M`. With no star in `M`, the relation of `M` is empty,
so `M` is reachably functional, vacuously; `ContextOK` fails; and `E` is the empty constellation,
with the empty relation, no member, so no case-defined arrow is `≃_c` to it. Under `ContextOK` the
candidate has a star, and nothing changes. -/

section Determinacy

/-- **A constellation with no star relates nothing** (support; ledger S0.sequent): a pair of the
relation names a star that admits its input (`exists_admitsInput_of_arrowRel`). No choice. -/
theorem not_arrowRel_of_forall_not_occurs {S : SortSignature} {L : Location S} {i o : StableSite}
    {M : RawConstellation signature} (h : ∀ k, ¬ Occurs M k) {x y : Term signature} :
    ¬ ArrowRel S L i o M x y := fun hxy =>
  let ⟨k, hk⟩ := exists_admitsInput_of_arrowRel hxy
  h k (occurs_of_admitsInput hk)

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **A candidate with no star is reachably functional, vacuously** (support; ledger S0.sequent;
the review of #516, item 7: "absorption implies empty relation (hence reachable functionality
vacuously)"): `R_M` is empty (`not_arrowRel_of_forall_not_occurs`), so it relates each input that
`p` reaches to at most one output. Stated at the generated types, as this module's statements are;
the proof reads the relation only. No choice. -/
theorem reachablyFunctional_of_forall_not_occurs (hM₀ : ∀ j, ¬ Occurs M j) :
    ReachablyFunctional κ g a b p M :=
  fun _ _ _ _ _ hz _ => absurd hz (not_arrowRel_of_forall_not_occurs hM₀)

/-- **The relation of a selected composite is `R_M ∘ R_p`** (generated; ledger G1.comp, given S0.*,
S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec); the review of #516, item 7:
"absorption implies empty relation"): for a case-defined `p : Γ → A`, a per-star arrow
`M : A → B`, with or without a star, and every selected composite `E`, `E` relates `γ` to `z` iff
`p` relates `γ` to some `y` that `M` relates to `z`. With a star in `M`, `E` is a composite and
this is #503's relation (`composite_perStarArrows`). With none, `E` is the empty constellation and
both relations are empty (`not_arrowRel_of_forall_not_occurs`). -/
theorem selectedComposite_arrowRel_iff (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    {E : RawConstellation signature} (hE : SelectedCompositeExecution a p M E)
    (γ z : Term signature) :
    ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
      ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z := by
  rcases (selectedComposite_iff_cases hg hp hM E).mp hE with ⟨hMne, hE'⟩ | ⟨hM₀, rfl⟩
  · have hrc := hp.1.toRcShaped
    exact ((composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
      (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE').2.1 γ z
  · exact iff_of_false (not_arrowRel_of_forall_not_occurs (not_occurs_empty signature))
      fun ⟨_, _, h⟩ => not_arrowRel_of_forall_not_occurs hM₀ h

/-- **A selected composite's relation is functional iff `M` is functional on the inputs that `p`
reaches** (generated; ledger G1.comp, given S0.*, S1.wire, with the supplied selection
`IsSelectedExecution` (S0.exec); the review of #517, item 8: "Empty M gives E empty, zero counts,
vacuously functional"): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B`, with or
without a star, and every selected composite `E`, every fibre of `R_E` has at most one element iff
`ReachablyFunctional p M`. With a star in `M`, #516's
`composite_functional_iff_reachablyFunctional`. With none, both hold, vacuously: `R_E` and `R_M`
are empty. No `ContextOK`. -/
theorem selectedComposite_functional_iff_reachablyFunctional (hg : κ g = some G)
    (ha : κ a = some A) (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    {E : RawConstellation signature} (hE : SelectedCompositeExecution a p M E) :
    (∀ γ z z', ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z →
        ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z' → z = z') ↔
      ReachablyFunctional κ g a b p M := by
  rcases (selectedComposite_iff_cases hg hp hM E).mp hE with ⟨hMne, hE'⟩ | ⟨hM₀, rfl⟩
  · exact composite_functional_iff_reachablyFunctional hg ha hb hp hM hMne hE'
  · exact iff_of_true
      (fun _ _ _ h => absurd h (not_arrowRel_of_forall_not_occurs (not_occurs_empty signature)))
      (reachablyFunctional_of_forall_not_occurs hM₀)

/-- **A selected composite is `≃_c` to a case-defined arrow iff `ContextOK p M` and `M` is
functional on the inputs that `p` reaches** (generated; ledger G1.D4, given S0.*, S1.wire, with the
supplied selection `IsSelectedExecution` (S0.exec); the review of #517, item 8: "CaseArrow
equivalence iff ContextOK ∧ ReachablyFunctional for possibly empty M on inhabited generated
sorts"): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B`, with or without a star, and
every selected composite `E`, at the generated types. With a star in `M`, `E` is a composite and
this is #516's exact separation (`composite_equivC_caseArrow_iff`). With none, both sides fail: a
constellation `≃_c` to a case-defined arrow is a member (the K3 analogue for every constellation,
`equivC_caseArrow_iff_arrowSequent_functional`), which the empty constellation is not
(`not_arrowSequent_empty`); and `ContextOK` fails. `E` is not claimed to be a case-defined arrow,
and D1-b is not extended: the empty case uses that `≃_c` to a member is a member. -/
theorem selectedComposite_equivC_caseArrow_iff (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    {E : RawConstellation signature} (hE : SelectedCompositeExecution a p M E) :
    (∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f) ↔
      ContextOK κ g a b p M ∧ ReachablyFunctional κ g a b p M := by
  rcases (selectedComposite_iff_cases hg hp hM E).mp hE with ⟨hMne, hE'⟩ | ⟨hM₀, rfl⟩
  · exact composite_equivC_caseArrow_iff hg ha hb hp hM hMne hE'
  · exact iff_of_false
      (fun h => not_arrowSequent_empty hg hb
        ((equivC_caseArrow_iff_arrowSequent_functional hg hb).mp h).1)
      (fun h => not_contextOK_of_forall_not_occurs hg ha hp hM₀ h.1)

/-- **With no star in `M`: the empty relation, reachable functionality, no `ContextOK`, and no
case-defined arrow** (generated; ledger G1.D4, given S0.*, S1.wire, with the supplied selection
`IsSelectedExecution` (S0.exec); the review of #516, item 7: "absorption implies empty relation
(hence reachable functionality vacuously), ContextOK false, no membership/CaseArrow equivalence"):
for a case-defined `p : Γ → A`, a per-star arrow `M : A → B` with no star, and every selected
composite `E`,
- `E` relates nothing (`selectedComposite_arrowRel_iff`);
- `M` is reachably functional (`reachablyFunctional_of_forall_not_occurs`);
- `ContextOK p M` fails (#510's `not_contextOK_of_forall_not_occurs`);
- no case-defined arrow is `≃_c` to `E` (`selectedComposite_equivC_caseArrow_iff`).

So with no star in `M` the conjunction fails by `ContextOK` alone. -/
theorem selectedComposite_equivC_caseArrow_empty (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M)
    (hM₀ : ∀ j, ¬ Occurs M j) {E : RawConstellation signature}
    (hE : SelectedCompositeExecution a p M E) :
    (∀ γ z, ¬ ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z) ∧
      ReachablyFunctional κ g a b p M ∧ ¬ ContextOK κ g a b p M ∧
      ¬ ∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f := by
  have hno := not_contextOK_of_forall_not_occurs (b := b) hg ha hp hM₀
  refine ⟨fun γ z h => ?_, reachablyFunctional_of_forall_not_occurs hM₀, hno,
    fun h => hno ((selectedComposite_equivC_caseArrow_iff hg ha hb hp hM hE).mp h).1⟩
  obtain ⟨_, _, hyz⟩ := (selectedComposite_arrowRel_iff hg ha hb hp hM hE γ z).mp h
  exact not_arrowRel_of_forall_not_occurs hM₀ hyz

/-- **Under `ContextOK`, the candidate has a star** (support; ledger S0.sequent): the positive form
of #510's `not_contextOK_of_forall_not_occurs`, with no finite support and no excluded middle. `Γ`
has a closed value (`sortInhabited_gen`), which the case-defined `p` relates to some `y` (IC6: a
member is exhaustive), and `ContextOK` gives a star of `M` that admits `y`. -/
theorem exists_occurs_of_contextOK (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) (hok : ContextOK κ g a b p M) : ∃ j, (M j).isSome = true := by
  have hrc := hp.1.toRcShaped
  obtain ⟨γ, hγ⟩ := sortInhabited_gen G
  obtain ⟨y, hpy⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg ha hrc)).mp
    ((arrowSequent_iff_exhaustiveAt hg ha hrc).mp hp.2) γ hγ
  obtain ⟨j, hj, -⟩ := hok γ y hpy
  exact ⟨j, occurs_of_admitsInput hj⟩

/-- **Under `ContextOK`, the selected composites are the composites** (generated; ledger G1.comp,
given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec)): for a
case-defined `p : Γ → A` and a per-star arrow `M : A → B` with `ContextOK p M`, `M` has a star
(`exists_occurs_of_contextOK`), so `selectedComposite_iff_composite` applies. So each theorem of
#510 and #516 about the composites of `p` then `M` under `ContextOK` holds of the selected
composites as it stands: the comparison with #505's ground split
(`composite_contextSpecialization_equivC`), relative determinacy
(`composite_equivC_caseArrow_iff_reachablyFunctional`) and the normal form `E°`
(`composite_caseArrow_freshNormal`), the case-defined arrow of
`selectedComposite_equivC_caseArrow_iff`. None is restated here. -/
theorem selectedComposite_iff_composite_of_contextOK (hg : κ g = some G) (ha : κ a = some A)
    (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) (hok : ContextOK κ g a b p M)
    (E : RawConstellation signature) :
    SelectedCompositeExecution a p M E ↔ CompositeExecution a p M E :=
  selectedComposite_iff_composite hg hp hM (exists_occurs_of_contextOK hg ha hp hok) E

end Determinacy

/-! ## The flat probe

#514's comparison of the flat count with the composites (`flatAnchoredClassCount_iff_composite`)
asks `M` a star, as the composites do. The count itself does not
(`flatAnchoredClassCount_iff_classCount`): for every per-star `M`, the complete paths of the flat
probe at `γ` number the stars of `M` that admit `p(γ)`. So it agrees with the count of every
selected composite, with or without a star in `M`; and with none it is zero at every closed input,
a complete path asking a vertex at a star of `M` (HD4c, l. 21: "for empty M anchoring rejects
incomplete paths"). -/

section Probe

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}
  {ρ₀ ρ₁ : SiteRelocation}

/-- **The flat probe counts what every selected composite's admitting occurrences count**
(generated; ledger G1.comp, given S0.*, S1.wire, with the supplied selection `IsSelectedExecution`
(S0.exec); the review of #514, item 7: "extend flat count … to selected composites including empty
M at inhabited sorts"; the review of #516, item 7): for a case-defined `p : Γ → A`, a per-star
arrow `M : A → B`, with or without a star, any relocations of a composite, every selected composite
`E`, and `(γ, y)` in `R_p`, the classes of complete paths of the flat probe at `γ` number `n` iff
exactly `n` occurrences of `E` admit `γ`. Both number the stars of `M` that admit `y`: #514's
count, which asks `M` no star (`flatAnchoredClassCount_iff_classCount`), and this module's
(`selectedComposite_admitsInput_count`). The probe's relocations are any, not those of `E`. The
probe is an interaction of `γ`, `p`, the wire and `M` in one diagram under `D_c`; the selected
composite is a selected execution of the cut, its occurrences read afterwards. -/
theorem flatAnchoredClassCount_iff_selectedComposite (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) {E : RawConstellation signature}
    (hE : SelectedCompositeExecution a p M E) {γ y : Term signature}
    (hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y) (n : Nat) :
    FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ n ↔
      ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n :=
  (flatAnchoredClassCount_iff_classCount hg ha hb hρ hp hM hpy n).trans
    (selectedComposite_admitsInput_count hg ha hb hp hM hE hpy n).1.symm

/-- **With no star in `M`, the flat probe has no complete path at any closed input** (generated;
ledger G1.rel, given S0.*, S1.wire; the review of #514, item 5: "Add explicit empty … zero-count
fixtures"; HD4c, issuecomment-7327782545, l. 21: "for empty M anchoring rejects incomplete
paths"): for a case-defined `p : Γ → A`, a per-star arrow `M : A → B` with no star, any relocations
of a composite, and every closed value `γ` of `Γ`, the classes of complete paths of the flat probe
at `γ` number `n` iff `n = 0`. `p` is total (IC6), so `γ` has its `y = p(γ)`; #514's count is the
count of the stars of `M` that admit `y` (`flatAnchoredClassCount_iff_classCount`), and there is
none. No selected composite enters: the statement is about the probe, and by
`flatAnchoredClassCount_iff_selectedComposite` it is also the count of every selected composite. -/
theorem flatAnchoredClassCount_iff_eq_zero (hg : κ g = some G) (ha : κ a = some A)
    (hb : κ b = some B) (hρ : CompositeRelocations ρ₀ ρ₁) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) (hM₀ : ∀ j, ¬ Occurs M j) {γ : Term signature}
    (hγ : IsValue genSignature G γ) (n : Nat) :
    FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ n ↔ n = 0 := by
  have hrc := hp.1.toRcShaped
  obtain ⟨y, hpy⟩ := (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped hg ha hrc)).mp
    ((arrowSequent_iff_exhaustiveAt hg ha hrc).mp hp.2) γ hγ
  exact (flatAnchoredClassCount_iff_classCount hg ha hb hρ hp hM hpy n).trans
    (ClassCount.iff_eq_zero (fun k h => hM₀ k (occurs_of_admitsInput h)) n)

end Probe

/-! ## Existence, kept apart

The statements above are for every selected composite. That one exists is stated here, case by
case: with a star in `M`, under `HMGU`; with none, with no hypothesis on unifiers. -/

section Existence

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {G A B : CaseSort genSignature.Base} {p M : RawConstellation signature}

/-- **With a star in `M`, a selected composite exists under `HMGU`** (generated; ledger G1.comp,
given S0.*, S1.wire, L.hMGU, with the supplied selection `IsSelectedExecution` (S0.exec); the
review of #517, item 8: "Keep existence separate"): for a case-defined `p : Γ → A` and a per-star
arrow `M : A → B` with a star, at the generated types. With principal unifiers a composite exists
(#510's `contextComposition`, by #503's site chain at R00's root relocations), and it is a selected
composite (`selectedComposite_iff_composite`). `HMGU` is used here only, for existence. -/
theorem exists_selectedComposite (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) (hMne : ∃ j, (M j).isSome = true)
    (hMGU : HMGU) : ∃ E, SelectedCompositeExecution a p M E := by
  obtain ⟨E, hE⟩ := (contextComposition hg ha hb hp hM hMne).1 hMGU
  exact ⟨E, (selectedComposite_iff_composite hg hp hM hMne E).mpr hE⟩

/-- **With no star in `M`, a selected composite exists, with no `HMGU`** (generated; ledger G1.comp,
given S0.*, S1.wire, with the supplied selection `IsSelectedExecution` (S0.exec); the review of
#517, item 8: "Keep existence separate; empty M needs no HMGU"): for a case-defined `p : Γ → A`
and a per-star arrow `M : A → B` with no star, the empty constellation is a selected composite
(`selectedComposite_iff_eq_empty`), at R00's root relocations. No principal unifier is asked: no
correct saturated diagram discharges the cut, so there is no representative, and no principal
solution to choose. -/
theorem exists_selectedComposite_empty (hg : κ g = some G) (hp : CaseArrow κ g a p)
    (hM : PerStarArrow κ a b M) (hM₀ : ∀ j, ¬ Occurs M j) :
    ∃ E, SelectedCompositeExecution a p M E :=
  ⟨_, (selectedComposite_iff_eq_empty hg hp hM hM₀ _).mpr rfl⟩

/-- **The empty constellation is a per-star arrow, between any generated types** (support; ledger
S0.sequent): it has no star, so finite support, typing and the arrow shape hold of it
(`typed_empty`, `plainArrowShape_empty`). So the candidates with no star are not a void case: the
statements for an `M` with no star have this instance, at every `A` and `B`. It is the empty
constellation at inhabited sorts: no empty type, and no arrow from or to one, is claimed. No
choice. -/
theorem perStarArrow_empty : PerStarArrow κ a b (emptyConstellation signature) :=
  ⟨⟨0, fun _ h => by cases h⟩, typed_empty, plainArrowShape_empty.shape⟩

/-- **The selected composites of a context with a candidate that may have no star** (generated;
ledger G1.D4, given S0.*, S1.wire, L.hMGU, with the supplied selection `IsSelectedExecution`
(S0.exec); the review of #517, item 8; the reviews of #512, #514 and #516, item 7 of each): for a
case-defined `p : Γ → A` and a per-star arrow `M : A → B`, with or without a star, between
generated types,
- *existence, per case*: with a star in `M` and principal unifiers, a selected composite exists
  (`exists_selectedComposite`); with no star in `M`, one exists, with no hypothesis on unifiers
  (`exists_selectedComposite_empty`);
- for *every* selected composite `E`:
  - *the count*: at each pair `(γ, y)` of `R_p`, the occurrences of `E` that admit `γ` number `n`
    iff `M ⊎ [−i(y)]` has `n` anchored diagram classes (`selectedComposite_admitsInput_count`), iff
    the flat probe at `γ`, at any relocations, has `n` classes of complete paths
    (`flatAnchoredClassCount_iff_selectedComposite`);
  - *membership*: `E` is a member of `⊢ Γ^⊥, B` iff `ContextOK p M`
    (`selectedComposite_arrowSequent_iff_contextOK`);
  - *equivalence to a case-defined arrow*: `E` is `≃_c` to one iff `ContextOK p M` and
    `ReachablyFunctional p M` (`selectedComposite_equivC_caseArrow_iff`).

`HMGU` is a hypothesis of existence only, and only with a star in `M`. With no star in `M`, `E` is
the empty constellation, the counts are zero, `M` is reachably functional, and `ContextOK`,
membership and the equivalence fail (`selectedComposite_admitsInput_count_empty`,
`selectedComposite_not_arrowSequent_empty`, `selectedComposite_equivC_caseArrow_empty`). The
selection is supplied; nothing is claimed at a sort with no closed value. -/
theorem contextSelected (hg : κ g = some G) (ha : κ a = some A) (hb : κ b = some B)
    (hp : CaseArrow κ g a p) (hM : PerStarArrow κ a b M) :
    ((∃ j, (M j).isSome = true) → HMGU → ∃ E, SelectedCompositeExecution a p M E) ∧
      ((∀ j, ¬ Occurs M j) → ∃ E, SelectedCompositeExecution a p M E) ∧
      ∀ E, SelectedCompositeExecution a p M E →
        (∀ γ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
          ∀ n,
            (ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq n ↔
              AnchoredClassCount (arrowLocation κ a b) (rootSite 0) M y n) ∧
            ∀ ρ₀ ρ₁, CompositeRelocations ρ₀ ρ₁ →
              (FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ p M γ n ↔
                ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E γ) Eq
                  n)) ∧
        (arrowSequent κ g b E ↔ ContextOK κ g a b p M) ∧
        ((∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f) ↔
          ContextOK κ g a b p M ∧ ReachablyFunctional κ g a b p M) :=
  ⟨fun hMne hMGU => exists_selectedComposite hg ha hb hp hM hMne hMGU,
    fun hM₀ => exists_selectedComposite_empty hg hp hM hM₀,
    fun _ hE => ⟨fun _ _ hpy n =>
        ⟨(selectedComposite_admitsInput_count hg ha hb hp hM hE hpy n).2, fun _ _ hρ =>
          flatAnchoredClassCount_iff_selectedComposite hg ha hb hρ hp hM hE hpy n⟩,
      selectedComposite_arrowSequent_iff_contextOK hg ha hb hp hM hE,
      selectedComposite_equivC_caseArrow_iff hg ha hb hp hM hE⟩⟩

end Existence

end TranscendentalSyntax.MLL.CaseTyped
