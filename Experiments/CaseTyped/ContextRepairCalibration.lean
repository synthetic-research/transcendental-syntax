import Experiments.CaseTyped.ContextRepair
import Experiments.CaseTyped.ContextDeterminacyCalibration
import Experiments.CaseTyped.CutDischarge
import Experiments.CaseTyped.PerStarCalibration

/-!
# R_c⁺: a calibration of the extensional repair (the review of #516, items 3 and 6)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of `CaseTyped.ContextRepair`,
along one context, HD3d's constant `f = a` at `1 → 2`. Each claim about composites is quantified
over every composite, and each existence claim is stated apart, under `HMGU`, so that nothing holds
by vacuity.

**What it proves.**
- *`M_a`, both ways* (`contextRepair_ctxRepeat`): `f` then #502's `M_a = {a → ⋆, a → ⋆, b → ⋆}`
  (`ctxRepeatA`) is reachably total and reachably functional, and fails `ContextOK`. The positive
  regression of the extensional repair: the ground table `{⋆ → ⋆}` at `1 → 1` (`ctxUnitTable`) is a
  case-defined arrow whose relation is exactly `R_{M_a} ∘ R_f = {(⋆, ⋆)}`, and every composite has
  that relation. The negative regression of raw `≃_c`: no composite is `≃_c` to the table, nor to
  any case-defined arrow (#516).
- *Nondeterministic fibres* (`contextRepair_ctxTwoOutputs`): `f` then `{a → v, a → w}`
  (`ctxTwoOutputs`), two stars at `a` with distinct closed outputs, has a total composite relation
  that is not functional, and fails `ContextOK`; no case-defined arrow has that relation; and every
  composite has two occurrences admitting `⋆`, is exhaustive, and is no member. Whether an
  R_c-shaped member has the relation is decided by the fibre `{v, w}`:
  - *no, at the anti-diagonal of `2 × 2`* (`ctxAntiFibre_not_realisable`,
    `contextRepair_ctxAntiFibre`): for `M_⊥ = {a → pair(a, b), a → pair(b, a)}` (`ctxAntiFibre`),
    no single pattern realises the fibre (#495's anti-diagonal), so no R_c-shaped arrow has the
    composite relation, and no member does;
  - *yes, at the two values of `2`* (`contextRepair_ctxFullFibre`): for `M_⊤ = {a → a, a → b}`
    (`ctxFullFibre`), #496's `[+i(x), −o(y)]` at `1 → 2` is an R_c-shaped member with the composite
    relation, its pattern `y` realising the fibre; yet no composite is `≃_c` to it.
- *Tables of closed rows* (`rowTable_perStarArrow`, `arrowRel_rowTable_iff`,
  `admitsInput_rowTable_iff`): #504's `rowTable` with rows of closed values is a per-star arrow,
  whose relation is its set of rows and whose admitting stars are the rows that a value guards.
- *A fresh output variable at unit* (`contextRepair_ctxFreshOne`, with
  `composite_ctxConstInl_calFreshOutput_star`): `f` then #496's `[+i(x), −o(y)]` at `2 → 1`
  (`calFreshOutput`, `y` fresh) is `ContextOK`, reachably total and reachably functional. Every
  star of every composite holds `+i(⋆)` and `−o(v)` with `v` a variable: the fresh variable
  survives the cut, read off the principal solution of each occurrence's class. So every composite
  is an R_c-shaped member with relation `{(⋆, ⋆)}` that is not determinate, and no case-defined
  arrow; its normal form `E°` is one, `≃_c` to it, and it is `≃_c` to the table `{⋆ → ⋆}`.
- *No compatible pair* (`contextRepair_ctxTwiceB`): `f` then #502's `[+i(b), −o(⋆)]` twice
  (`ctxTwiceB`) is reachably functional, vacuously, and not reachably total: the composite relation
  is empty, no case-defined arrow has it, and every composite is empty.
- *What the repair forgets* (`contextRepair_ctxRepeat_occurrences`): `M_a` and
  `M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`) have one repaired arrow along `f`, the table
  `{⋆ → ⋆}`, which has one star, as every case-defined arrow `1 → 1` has one star admitting `⋆`;
  their composites have one relation, and every composite of `f` then `M_a` has two occurrences,
  keyed `(0, 0)` and `(0, 1)` by #503's pair bijection, each relating `⋆` to `⋆`, against one, keyed
  `(0, 0)`, for `M_b`. So the repair is by relation, and keeps no occurrence key.
- *The graph criterion counts outputs, not classes* (`contextObservations_ctxRepeat`): the graph
  probe at `(a, ⋆)` has two anchored classes against `M_a` and one against `M_b`, and both are
  reachably functional along `f`: the observational reading of reachable functionality allows
  duplicates at one output.

**Source contract.**
- The review of #516, item 3: "constant context followed by calFreshOutput at 2→1 with a fresh
  output variable at unit; prove actual residual fresh-variable survival using principal
  output/variant lemmas, then failure of raw determinacy and success of E° (at least for a supplied
  concrete execution; universal claim only if justified). Semantic singletonhood alone does not
  prove syntactic determinacy or fresh-variable survival. A zero-compatible-pair fixture would also
  make explicit that reachable functionality alone permits empty fibres."
- The review of #516, item 6: "RepeatA should be the positive regression of extensional repair and
  negative regression of raw EquivC. For nondeterministic fibres, separately test single-pattern
  realizability (anti-diagonal #495), and do not assume arbitrary total relations admit shaped
  representatives. Compare labelled bundles retaining duplicate occurrence keys and witnesses
  (#515), not a quotient by pointwise multiplicities".
- The review of #510, its P3: "Failure of ContextOK does not preclude a shaped extensional
  representative. Characterize when the union of reachable fibres is realizable".
- The HD4 record, issuecomment-7327782545 (its body, line by line). HD4f, l. 37: "The duplicate-star
  example at b is functionally single-valued but fails ContextOK at b". HD4e, l. 31: "If context
  only covers reachable values with multiple occurrences that nevertheless give equal/realizable
  fibres, a separate extensional repair can exist even though ContextOK fails". HD4b, l. 15: "At x
  with multiple matches, the union need not be a single instance set (reuse #495 anti-diagonal
  fixture)".
- The HD3 record, issuecomment-7327598315, HD3d (`f`, the constant `a`).
- DT's final report §1.5, l. 225: "at 2×2, the anti-diagonal is not realisable".

**What is not claimed.** That a composite is a case-defined arrow, or equal to the table; that the
repair composes. A comparison with labelled bundles themselves: they are the sliced extension's,
where `M_a` and `M_b` with their labelled multiplicities are a stated fixture, not proved
(`fixtureRepeatMultiplicities`, in `CaseTyped.Sliced.Targets`); only what the repair drops, the
occurrences and their keys, is checked here, and no quotient of composites by pointwise
multiplicities is defined. For
nondeterministic fibres, no general theorem beyond
`CaseTyped.ContextRepair`'s `exists_member_compositeRel_iff`: a criterion on the stars of a
candidate for the union of the fibres of the stars admitting a reached input to be one instance
set is open, and the two fixtures decide two cases only. No Gate 0 definition, no `ContextOK`, no
`ReachablyFunctional` and no target is changed.

**Choices made here.**
- *The fixtures* are #502's, #505's and #496's where they exist, imported, not redefined:
  `ctxRepeatA` (`CaseTyped.ContextCalibration`), `ctxConstInl`
  (`CaseTyped.ContextSpecializationCalibration`) and `calFreshOutput`
  (`CaseTyped.CompositionCalibration`).
- *The repaired arrow* is named as the ground table that `CaseTyped.ContextRepair` builds,
  `groundSplit (genValues 1) fun _ => ⋆`, the one closed star `[+i(⋆), −o(⋆)]`.
- *A candidate with two outputs at one guard* is no ground split, which has one output per guard:
  it is written with #504's `rowTable`, one closed star per row, as #515's `calClosedOutputs` is a
  list of ground stars. The two fixtures are its instances at the anti-diagonal of `2 × 2` and at
  the two values of `2`.
- *"A single pattern realises the fibre"* is `∃ Δ u, InT Δ B u ∧ ∀ z, InstanceSet Δ u z ↔ …`, a
  term of `T_B` under some sort context whose instance set is the fibre, as
  `Fixtures.fixtureAntiDiagonal` states it.
- *The relation of a context* is written out, `∃ y, R_f γ y ∧ R_M y z`, with no composite, in the
  statements that need none.
- *The fresh output at unit* is the review's: #496's `calFreshOutput` placed at `2 → 1`, where
  #516's first fixture places it at `2 → 2`. Its survival is stated for every composite, every
  representative and every principal solution, and at any output sort: the proof reads the class's
  principal solution, as `not_caseArrow_calFreshUnit_composite` does for `[+i(x), −o(y)]` then
  `id_1`. A star "holds `+i(⋆)` and `−o(v)`": the two rays are exhibited, and that it has no other
  ray is not stated.
- *The zero-compatible-pair fixture* is #510's empty-output regression, `ctxTwiceB`, whose two
  factors are typed at one middle sort, as the review of #517 asks of such a pair.
- *Occurrence keys* are the pairs of `composite_perStarArrows`' bijection of a composite's
  occurrences with the solvable pairs of factor stars, as #515's provenance fixtures state them: an
  existential bijection, for one representative family. *Witnesses* are read as each occurrence's
  own relation (`StarJointRel` at its star): the two occurrences of `M_a`'s composites relate the
  same one pair.

**Choice.** `Classical.choice` is used by the fixture theorems about composites or members, through
`CaseTyped.Composition`, IC6, D1-a and D1-b: `contextRepair_ctxRepeat`,
`contextRepair_ctxTwoOutputs`, `contextRepair_ctxAntiFibre`, `contextRepair_ctxFullFibre`,
`composite_ctxConstInl_calFreshOutput_star`, `contextRepair_ctxFreshOne`,
`contextRepair_ctxTwiceB` and `contextRepair_ctxRepeat_occurrences`; and by
`contextObservations_ctxRepeat`, through #516's fixture and the anchored graph probes. The data and
the relational facts use none: `ctxUnitTable`, `rowTable_perStarArrow`, `arrowRel_rowTable_iff`,
`admitsInput_rowTable_iff`, `ctxTwoOutputs`, `ctxAntiFibre`, `ctxFullFibre`,
`ctxTwoOutputs_arrowRel`, `ctxTwoOutputs_compositeRel` and `ctxAntiFibre_not_realisable`.

**Ledger** (plan §4). Scope: base. Calibration: the data `ctxUnitTable` (G1.cmor), `ctxTwoOutputs`,
`ctxAntiFibre` and `ctxFullFibre` (G1.rel); the fixture theorems `contextRepair_ctxRepeat` (G1.D4,
given S0.*, S1.wire, L.hMGU), `contextRepair_ctxTwoOutputs` (G1.comp, given S0.*, S1.wire, L.hMGU),
`ctxAntiFibre_not_realisable` (G1.rel, given S0.*), `contextRepair_ctxAntiFibre` and
`contextRepair_ctxFullFibre` (G1.rel, given S0.*, S1.wire, L.hMGU),
`composite_ctxConstInl_calFreshOutput_star` (G1.comp, given S0.*, S1.wire),
`contextRepair_ctxFreshOne` and `contextRepair_ctxTwiceB` (G1.D4, given S0.*, S1.wire, L.hMGU),
`contextRepair_ctxRepeat_occurrences` (G1.comp, given S0.*, S1.wire, L.hMGU), and
`contextObservations_ctxRepeat` (G1.rel, given S0.*); with the HD4 record, and HD3's for `f`.
Support: the lemmas on tables of closed rows and on `ctxTwoOutputs`' relation
(S0.sequent). Four helpers are private: the rows of `ctxTwoOutputs`, and the solvable pairs of `f`
then a ground split, then `M_a`, then `M_b`. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ContextRepair`, for the theorems (`ReachablyTotal`,
`caseArrow_groundSplit_reachable`, `composite_equivC_repair_iff_contextOK`,
`composite_exhaustiveAt_iff_reachablyTotal`, `exists_caseArrow_compositeRel_iff`,
`exists_member_compositeRel_iff`); `CaseTyped.ContextDeterminacyCalibration`, for #516's fixture
(`contextDeterminacy_ctxRepeat`); `CaseTyped.CutDischarge`, for #504's tables (`rowTable`,
`rowTable_apply`, `occurs_rowTable`, `plainArrowShape_rowTable`); and
`CaseTyped.PerStarCalibration`, for the relation of a closed ground star
(`starJointRel_groundStar_iff`). Through them:
- the calibration modules `CaseTyped.ContextCompositionCalibration`
  (`groundSplit_two_one_perStarArrow`, `classCount_eq_length`, `contextComposition_ctxTwiceB`),
  `CaseTyped.ContextCalibration` (`ctxRepeatA`, `ctxRepeatB`, `ctxTwiceB`,
  `typed_groundSplit_two_one`, `inl_unit_ne_inr_unit`),
  `CaseTyped.ContextSpecializationCalibration` (`ctxConstInl`, `ctxConstInl_arrowRel`,
  `ctxConstInl_caseArrow`) and `CaseTyped.CompositionCalibration` (`calFreshOutput`,
  `calFreshOutput_rcShaped`, `calFreshOutput_arrowSequent`, `calFreshOutput_arrowRel`,
  `genValues_two`);
- `CaseTyped.Realisation` (`realPlusPartialMap_arrowRel`, `Fixtures.fixtureAntiDiagonal_holds`,
  `rayTyped_groundStar`), `CaseTyped.Members` (`rcShaped_of_arrowSequent`,
  `arrowSequent_of_equivC`), `CaseTyped.ContextComposition` (`composite_admitsInput_count`,
  `contextComposition`, `admitsInput_unique_of_rcShaped`), `CaseTyped.ContextDeterminacy`
  (`composite_caseArrow_freshNormal`, `composite_equivC_caseArrow_iff`), `CaseTyped.Composition`
  (`composite_line`, `composite_solves_iff`, `composite_outputStar_payloads`,
  `composite_perStarArrows`, `SolvablePair`), `CaseTyped.ChainExecutions`
  (`LinkDiagram.exists_eq_subst_solutionAt`), `CaseTyped.CopyLaw` (`exists_var_of_subst_eq_var`)
  and `CaseTyped.AnchoredProbes` (`exists_starJointRel_of_admitsInput`,
  `GraphAnchoredClassCount`, `anchoredGraphProbe_count`).

It is a calibration module: it imports `CaseTyped.ContextDeterminacyCalibration` and
`CaseTyped.PerStarCalibration` to reuse their fixtures and lemmas, as the brief of this step
allows, and no other calibration module directly; no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## `M_a`, both ways: the repair's positive regression, and raw `≃_c`'s negative one -/

/-- **The ground table `{⋆ → ⋆}` at `1 → 1`** (calibration; ledger G1.cmor; the review of #516,
item 6: "by explicit ground-table realization"): the ground split over `V_1` with the output `⋆`,
the one closed star `[+i(⋆), −o(⋆)]`. It is the ground table that `CaseTyped.ContextRepair` builds
for a context `1 → A → 1` that is reachably total, every candidate into `1` being reachably
functional. -/
def ctxUnitTable : RawConstellation signature := groundSplit (genValues .one) fun _ => unitTerm

section Repeat

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`f` then `M_a`: the extensional repair holds, by relation, and raw `≃_c` fails** (calibration;
ledger G1.D4, given S0.*, S1.wire, L.hMGU; the review of #516, item 6: "RepeatA should be the
positive regression of extensional repair and negative regression of raw EquivC"; HD4f, l. 37: "The
duplicate-star example at b is functionally single-valued but fails ContextOK at b"). At
`1 → 2 → 1`, `f` (`ctxConstInl`) reaches `a = inl ⋆` alone, where stars `0` and `1` of
`M_a = {a → ⋆, a → ⋆, b → ⋆}` (`ctxRepeatA`) admit the input, each with the output `⋆`. So `M_a`
is reachably total and reachably functional along `f`, and `ContextOK f M_a` fails
(`contextDeterminacy_ctxRepeat`, #516).
- *The repair, positive*: the ground table `{⋆ → ⋆}` (`ctxUnitTable`) is a case-defined arrow
  `1 → 1`; its relation is exactly `{(⋆, ⋆)}`, which is `R_{M_a} ∘ R_f`
  (`caseArrow_groundSplit_reachable`); and every composite of `f` then `M_a` has that relation. An
  equality of relations.
- *Raw `≃_c`, negative*: no composite of `f` then `M_a` is `≃_c` to the table
  (`composite_equivC_repair_iff_contextOK`), nor to any case-defined arrow (#516,
  `composite_equivC_caseArrow_iff`).

With principal unifiers a composite exists, so neither clause holds by vacuity. -/
theorem contextRepair_ctxRepeat (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    ReachablyTotal κ g a b .one ctxConstInl ctxRepeatA ∧
      ReachablyFunctional κ g a b ctxConstInl ctxRepeatA ∧
      ¬ ContextOK κ g a b ctxConstInl ctxRepeatA ∧
      CaseArrow κ g b ctxUnitTable ∧
      (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) ctxUnitTable
        γ z ↔ γ = unitTerm ∧ z = unitTerm) ∧
      (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) ctxUnitTable
          γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
            γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatA y z) ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl ctxRepeatA E) ∧
      ∀ E, CompositeExecution a ctxConstInl ctxRepeatA E →
        (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
          ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) ctxUnitTable
            γ z) ∧
        ¬ EquivC (arrowLocation κ g b) E ctxUnitTable ∧
        ¬ ∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f := by
  obtain ⟨hrelA, -, hrfA, hnokA, -, -, -, hex, hallA, -⟩ := contextDeterminacy_ctxRepeat hg ha hb
  have hcase := ctxConstInl_caseArrow hg ha
  have hrel := ctxConstInl_arrowRel hg ha
  have hA : PerStarArrow κ a b ctxRepeatA :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inlTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hAne : ∃ j, (ctxRepeatA j).isSome = true := ⟨0, rfl⟩
  -- the output that each closed value of `1` reaches: `⋆`, through `a`
  have hu : ∀ γ, IsValue genSignature .one γ → ∃ y,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatA y
          unitTerm := fun γ hγ =>
    ⟨inlTerm unitTerm, (hrel _ _).mpr ⟨eq_unitTerm_of_isValue_one hγ, rfl⟩, (hrelA _).mpr rfl⟩
  obtain ⟨hT, hTrel⟩ := caseArrow_groundSplit_reachable (u := fun _ => unitTerm) hg ha hb hcase
    hrfA hu
  have hTunit : ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1)
      ctxUnitTable γ z ↔ γ = unitTerm ∧ z = unitTerm := fun γ z => by
    refine (hTrel γ z).trans ⟨?_, ?_⟩
    · rintro ⟨y, hpy, hyz⟩
      obtain ⟨rfl, rfl⟩ := (hrel γ y).mp hpy
      exact ⟨rfl, (hrelA z).mp hyz⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨inlTerm unitTerm, (hrel _ _).mpr ⟨rfl, rfl⟩, (hrelA _).mpr rfl⟩
  refine ⟨fun γ hγ => let ⟨y, h₁, h₂⟩ := hu γ hγ; ⟨y, _, h₁, h₂⟩, hrfA, hnokA, hT, hTunit,
    hTrel, fun hMGU => (hex hMGU).1, fun E hE => ?_⟩
  obtain ⟨hEf, hiff⟩ :=
    composite_equivC_repair_iff_contextOK hg ha hb hcase hA hAne hE hT hTrel
  exact ⟨hEf, fun h => hnokA (hiff.mp h), (hallA E hE).2.2.2⟩

end Repeat

/-! ## Tables of closed rows: their typing, relation and admitting stars

#504's `rowTable`, one closed star per row, with rows of closed values of `A` and `B`: a per-star
arrow `A → B`, which two rows with one guard keep from being R_c-shaped. Unlike a ground split, it
may give one guard several outputs. -/

section RowTables

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F : List (Term signature × Term signature)}

/-- **A table of rows of closed values of `A` and `B` is a per-star arrow `A → B`** (support;
ledger S0.sequent): its stars are below its length (`occurs_rowTable`), each is typed under the
empty context (`rayTyped_groundStar`), and it has the arrow shape (`plainArrowShape_rowTable`). No
condition on the guards: two rows may share one. -/
theorem rowTable_perStarArrow (ha : κ a = some A) (hb : κ b = some B)
    (hF : ∀ r ∈ F, IsValue genSignature A r.1 ∧ IsValue genSignature B r.2) :
    PerStarArrow κ a b (rowTable F) := by
  refine ⟨⟨F.length, fun _ hk => occurs_rowTable.mp hk⟩, fun k s hs => ?_,
    (plainArrowShape_rowTable fun r hr =>
      ⟨InTWith.plainTerm (hF r hr).1, InTWith.plainTerm (hF r hr).2⟩).shape⟩
  rw [rowTable_apply, Option.map_eq_some_iff] at hs
  obtain ⟨r, hr, rfl⟩ := hs
  have hrF := hF r (List.mem_of_getElem? hr)
  exact ⟨fun _ => none, rayTyped_groundStar ha hb hrF.1 (isValue_iff_inT_none.mp hrF.2)⟩

/-- **The relation of a table of closed rows is its set of rows** (support; ledger S0.sequent): it
relates `x` to `y` exactly when `(x, y)` is a row, each star relating its guard to its output and
nothing else (`starJointRel_groundStar_iff`, with `jointRel_singleton_iff`). -/
theorem arrowRel_rowTable_iff (ha : κ a = some A) (hb : κ b = some B)
    (hF : ∀ r ∈ F, IsValue genSignature A r.1 ∧ IsValue genSignature B r.2)
    {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) (rowTable F) x y ↔
      (x, y) ∈ F := by
  refine (jointRel_singleton_iff (rowTable_perStarArrow ha hb hF).shape
    (pairValues x y)).symm.trans ⟨?_, fun h => ?_⟩
  · rintro ⟨k, s, hs, hsj⟩
    rw [rowTable_apply, Option.map_eq_some_iff] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    have hrF := hF r (List.mem_of_getElem? hr)
    obtain ⟨hx, hy⟩ := (starJointRel_groundStar_iff ha hb hrF.1 hrF.2 x y).mp hsj
    rw [hx, hy]
    exact List.mem_of_getElem? hr
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
    have hxy := hF _ h
    exact ⟨k, groundStar x y, by rw [rowTable_apply, hk]; rfl,
      (starJointRel_groundStar_iff ha hb hxy.1 hxy.2 x y).mpr ⟨rfl, rfl⟩⟩

/-- **The stars of a table of closed rows that admit a value are the rows it guards** (support;
ledger S0.sequent): star `k` admits `x` exactly when row `k` has the guard `x`. An admitting star
realises some output (`exists_starJointRel_of_admitsInput`), and a star that realises a pair admits
its input (`admitsInput_of_starJointRel`). -/
theorem admitsInput_rowTable_iff (ha : κ a = some A) (hb : κ b = some B)
    (hF : ∀ r ∈ F, IsValue genSignature A r.1 ∧ IsValue genSignature B r.2)
    {x : Term signature} {k : Nat} :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) (rowTable F) x k ↔
      ∃ r, F[k]? = some r ∧ r.1 = x := by
  have hsh := (rowTable_perStarArrow ha hb hF).shape
  constructor
  · intro h
    obtain ⟨s, z, hs, hsj⟩ := exists_starJointRel_of_admitsInput hsh h
    rw [rowTable_apply, Option.map_eq_some_iff] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    have hrF := hF r (List.mem_of_getElem? hr)
    exact ⟨r, hr, ((starJointRel_groundStar_iff ha hb hrF.1 hrF.2 x z).mp hsj).1.symm⟩
  · rintro ⟨r, hr, rfl⟩
    have hrF := hF r (List.mem_of_getElem? hr)
    exact admitsInput_of_starJointRel hsh (s := groundStar r.1 r.2)
      (by rw [rowTable_apply, hr]; rfl)
      ((starJointRel_groundStar_iff ha hb hrF.1 hrF.2 r.1 r.2).mpr ⟨rfl, rfl⟩)

end RowTables

/-! ## Nondeterministic fibres: two branches at `a` with two outputs

The review of #516, item 6: "For nondeterministic fibres, separately test single-pattern
realizability (anti-diagonal #495), and do not assume arbitrary total relations admit shaped
representatives". Along `f`, a candidate with two stars at `a` and two distinct outputs has a
total, non-functional composite relation, and fails `ContextOK`. Whether an R_c-shaped member has
that relation is decided by the fibre: no for the anti-diagonal of `2 × 2`, yes for the two values
of `2`. -/

/-- **`{a → v, a → w}` at `2 → B`** (calibration; ledger G1.rel; HD4e, issuecomment-7327782545,
l. 31: "If context only covers reachable values with multiple occurrences that nevertheless give
equal/realizable fibres"): the table of the two rows `(inl ⋆, v)` and `(inl ⋆, w)` (#504's
`rowTable`), two closed stars with the guard `a = inl ⋆`. For `v ≠ w` it relates `a` to both. -/
def ctxTwoOutputs (v w : Term signature) : RawConstellation signature :=
  rowTable [(inlTerm unitTerm, v), (inlTerm unitTerm, w)]

/-- **`M_⊥ = {a → pair(a, b), a → pair(b, a)}` at `2 → 2 × 2`** (calibration; ledger G1.rel; DT
report §1.5, l. 225, "at 2×2, the anti-diagonal is not realisable"; HD4b, l. 15: "At x with
multiple matches, the union need not be a single instance set (reuse #495 anti-diagonal fixture)"):
two branches at `a` whose outputs are the anti-diagonal of `2 × 2`. -/
def ctxAntiFibre : RawConstellation signature :=
  ctxTwoOutputs (pairTerm (inlTerm unitTerm) (inrTerm unitTerm))
    (pairTerm (inrTerm unitTerm) (inlTerm unitTerm))

/-- **`M_⊤ = {a → a, a → b}` at `2 → 2`** (calibration; ledger G1.rel): two branches at `a` whose
outputs are the two values of `2`, the instance set of a variable. -/
def ctxFullFibre : RawConstellation signature :=
  ctxTwoOutputs (inlTerm unitTerm) (inrTerm unitTerm)

section TwoOutputs

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {B : CaseSort genSignature.Base}

/-- **The rows of `{a → v, a → w}` are closed values** (support; private, S0.pres). -/
private theorem ctxTwoOutputs_rows {v w : Term signature} (hv : IsValue genSignature B v)
    (hw : IsValue genSignature B w) :
    ∀ r ∈ [(inlTerm unitTerm, v), (inlTerm unitTerm, w)],
      IsValue genSignature Fixtures.two r.1 ∧ IsValue genSignature B r.2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨.inl .unit, hv⟩
  · rw [List.mem_singleton.mp hr]
    exact ⟨.inl .unit, hw⟩

/-- **`{a → v, a → w}` relates `a` to `v` and to `w`, and nothing else** (support; ledger
S0.sequent), for closed values `v` and `w` of `B` (`arrowRel_rowTable_iff`). No choice. -/
theorem ctxTwoOutputs_arrowRel (ha : κ a = some Fixtures.two) (hb : κ b = some B)
    {v w : Term signature} (hv : IsValue genSignature B v) (hw : IsValue genSignature B w)
    (y z : Term signature) :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) (ctxTwoOutputs v w)
      y z ↔ y = inlTerm unitTerm ∧ (z = v ∨ z = w) := by
  refine (arrowRel_rowTable_iff ha hb (ctxTwoOutputs_rows hv hw)).trans ⟨fun h => ?_, ?_⟩
  · rcases List.mem_cons.mp h with e | h
    · exact ⟨(Prod.mk.inj e).1, .inl (Prod.mk.inj e).2⟩
    · have e := List.mem_singleton.mp h
      exact ⟨(Prod.mk.inj e).1, .inr (Prod.mk.inj e).2⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **The composite relation of `f` then `{a → v, a → w}` relates `⋆` to `v` and to `w`, and
nothing else** (support; ledger S0.sequent): `R_M ∘ R_f`, with `f` reaching `a` alone
(`ctxConstInl_arrowRel`). The relation is written out, with no composite. No choice. -/
theorem ctxTwoOutputs_compositeRel (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some B) {v w : Term signature} (hv : IsValue genSignature B v)
    (hw : IsValue genSignature B w) (γ z : Term signature) :
    (∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
        γ y ∧
      ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
        (ctxTwoOutputs v w) y z) ↔ γ = unitTerm ∧ (z = v ∨ z = w) :=
  ⟨fun ⟨y, hpy, hyz⟩ => ⟨((ctxConstInl_arrowRel hg ha γ y).mp hpy).1,
      ((ctxTwoOutputs_arrowRel ha hb hv hw y z).mp hyz).2⟩,
    fun ⟨hγ, hz⟩ => ⟨inlTerm unitTerm, (ctxConstInl_arrowRel hg ha _ _).mpr ⟨hγ, rfl⟩,
      (ctxTwoOutputs_arrowRel ha hb hv hw _ _).mpr ⟨rfl, hz⟩⟩⟩

/-- **`f` then `{a → v, a → w}`, `v ≠ w`: reachably total, not reachably functional, not
`ContextOK`, and no case-defined arrow has the composite relation** (calibration; ledger G1.comp,
given S0.*, S1.wire, L.hMGU; the review of #516, item 6: "For nondeterministic fibres …"). At
`1 → 2 → B`, for two distinct closed values `v` and `w` of `B`: `f` (`ctxConstInl`) reaches
`a = inl ⋆` alone, where both stars of the table admit the input (`admitsInput_rowTable_iff`),
with the outputs `v` and `w`. So
- the table is a per-star arrow `2 → B`; the composite relation `R_M ∘ R_f` relates `⋆` to `v` and
  to `w` alone (`ctxTwoOutputs_compositeRel`), so `ReachablyTotal` holds and `ReachablyFunctional`
  fails; and `ContextOK` fails, two stars admitting `a`;
- no case-defined arrow has the composite relation (`exists_caseArrow_compositeRel_iff`): the
  extensional repair of `CaseTyped.ContextRepair` is for functional fibres;
- with principal unifiers a composite exists; and every composite has exactly two occurrences
  admitting `⋆` (`composite_admitsInput_count`), is exhaustive
  (`composite_exhaustiveAt_iff_reachablyTotal`), relates `⋆` to `v` and to `w` alone, and is
  neither R_c-shaped nor a member (#510, #516).

Whether some R_c-shaped member has the composite relation depends on `{v, w}`
(`contextRepair_ctxAntiFibre`, `contextRepair_ctxFullFibre`). -/
theorem contextRepair_ctxTwoOutputs (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some B) {v w : Term signature} (hv : IsValue genSignature B v)
    (hw : IsValue genSignature B w) (hvw : v ≠ w) :
    PerStarArrow κ a b (ctxTwoOutputs v w) ∧
      ReachablyTotal κ g a b .one ctxConstInl (ctxTwoOutputs v w) ∧
      ¬ ReachablyFunctional κ g a b ctxConstInl (ctxTwoOutputs v w) ∧
      ¬ ContextOK κ g a b ctxConstInl (ctxTwoOutputs v w) ∧
      (¬ ∃ f, CaseArrow κ g b f ∧
        ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
              γ y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
              (ctxTwoOutputs v w) y z) ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl (ctxTwoOutputs v w) E) ∧
      ∀ E, CompositeExecution a ctxConstInl (ctxTwoOutputs v w) E →
        ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm) Eq 2 ∧
        ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) .one E ∧
        (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
          γ = unitTerm ∧ (z = v ∨ z = w)) ∧
        ¬ RcShaped κ (arrowPlacement g b) E ∧ ¬ arrowSequent κ g b E := by
  have hrows := ctxTwoOutputs_rows hv hw
  have hcase := ctxConstInl_caseArrow hg ha
  have hrc := hcase.1.toRcShaped
  have hMrel := ctxTwoOutputs_arrowRel (κ := κ) ha hb hv hw
  have hR := ctxTwoOutputs_compositeRel (κ := κ) hg ha hb hv hw
  have hM : PerStarArrow κ a b (ctxTwoOutputs v w) := rowTable_perStarArrow ha hb hrows
  have hMne : ∃ j, (ctxTwoOutputs v w j).isSome = true := ⟨0, rfl⟩
  have hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
      unitTerm (inlTerm unitTerm) := (ctxConstInl_arrowRel hg ha _ _).mpr ⟨rfl, rfl⟩
  have hrt : ReachablyTotal κ g a b .one ctxConstInl (ctxTwoOutputs v w) := fun γ hγ =>
    let ⟨y, h₁, h₂⟩ := (hR γ v).mpr ⟨eq_unitTerm_of_isValue_one hγ, .inl rfl⟩
    ⟨y, v, h₁, h₂⟩
  have hnrf : ¬ ReachablyFunctional κ g a b ctxConstInl (ctxTwoOutputs v w) := fun h =>
    hvw (h unitTerm (inlTerm unitTerm) v w hpy ((hMrel _ _).mpr ⟨rfl, .inl rfl⟩)
      ((hMrel _ _).mpr ⟨rfl, .inr rfl⟩))
  -- both stars admit `a`
  have hadm : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0)
      (ctxTwoOutputs v w) (inlTerm unitTerm) k ↔ k = 0 ∨ k = 1 := fun k => by
    refine (admitsInput_rowTable_iff ha hb hrows).trans ?_
    match k with
    | 0 => exact ⟨fun _ => .inl rfl, fun _ => ⟨_, rfl, rfl⟩⟩
    | 1 => exact ⟨fun _ => .inr rfl, fun _ => ⟨_, rfl, rfl⟩⟩
    | k + 2 => exact ⟨fun ⟨r, hr, _⟩ => by simp at hr, fun h => by omega⟩
  have hnok : ¬ ContextOK κ g a b ctxConstInl (ctxTwoOutputs v w) := fun h => by
    obtain ⟨k, -, huniq⟩ := h unitTerm (inlTerm unitTerm) hpy
    have h0 := huniq 0 ((hadm 0).mpr (.inl rfl))
    have h1 := huniq 1 ((hadm 1).mpr (.inr rfl))
    exact absurd (h0.trans h1.symm) (by decide)
  refine ⟨hM, hrt, hnrf, hnok,
    fun h => hnrf ((exists_caseArrow_compositeRel_iff hg ha hb hcase).mp h).2,
    (contextComposition hg ha hb hcase hM hMne).1, fun E hE => ?_⟩
  obtain ⟨-, hErel, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  have hex := (composite_exhaustiveAt_iff_reachablyTotal hg ha hb hcase hM hMne hE).mpr hrt
  exact ⟨((composite_admitsInput_count hg ha hb hcase hM hMne hE hpy 2).1).mpr
      (classCount_eq_length (ks := [0, 1]) (by decide) fun k => by rw [hadm k]; simp),
    hex, fun γ z => (hErel γ z).trans (hR γ z),
    fun hErc => hnok ((composite_rcShaped_exhaustive_iff_contextOK hg ha hb hcase hM hMne
      hE).mp ⟨hErc, hex⟩),
    fun hmem => hnok ((composite_arrowSequent_iff_contextOK hg ha hb hcase hM hMne hE).mp hmem)⟩

end TwoOutputs

section Fibres

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **The fibre of `f` then `M_⊥` is the anti-diagonal, which no single pattern realises, so no
R_c-shaped arrow has the composite relation** (calibration; ledger G1.rel, given S0.*; the review of
#516, item 6: "separately test single-pattern realizability (anti-diagonal #495), and do not assume
arbitrary total relations admit shaped representatives"; DT report §1.5, l. 225, "at 2×2, the
anti-diagonal is not realisable"). At `1 → 2 → 2 × 2`, the composite relation of `f`
(`ctxConstInl`) then `M_⊥ = {a → pair(a, b), a → pair(b, a)}` (`ctxAntiFibre`) relates `⋆` to
`pair(a, b)` and to `pair(b, a)` alone (`ctxTwoOutputs_compositeRel`). So
- *no single pattern*: no term of `T_{2×2}`, under any sort context, has the fibre at `⋆` as its
  instance set (`Fixtures.fixtureAntiDiagonal_holds`, #495);
- *no R_c-shaped arrow*: no R_c-shaped constellation at `1 → 2 × 2` has the composite relation, the
  fibre of an R_c-shaped arrow at a related input being the instance set of one term
  (`realPlusPartialMap_arrowRel`, D1-c's first half).

The relation is written out, with no composite. No choice. -/
theorem ctxAntiFibre_not_realisable (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some Fixtures.twoTwo) :
    (¬ ∃ (Δ : SortCtx genSignature) (u : Term signature),
        InT genSignature Δ Fixtures.twoTwo u ∧ ∀ z, InstanceSet genSignature Δ u z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
              unitTerm y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxAntiFibre
              y z) ∧
      ¬ ∃ h, RcShaped κ (arrowPlacement g b) h ∧
        ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) h γ z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
              γ y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxAntiFibre
              y z := by
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hR := ctxTwoOutputs_compositeRel (κ := κ) hg ha hb (InTWith.pair hl hr)
    (InTWith.pair hr hl)
  have hpat : ¬ ∃ (Δ : SortCtx genSignature) (u : Term signature),
      InT genSignature Δ Fixtures.twoTwo u ∧ ∀ z, InstanceSet genSignature Δ u z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
            unitTerm y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxAntiFibre
            y z := fun ⟨Δ, u, hu, h⟩ =>
    Fixtures.fixtureAntiDiagonal_holds ⟨Δ, u, hu, fun z => (h z).trans
      ((hR unitTerm z).trans ⟨fun h' => h'.2, fun h' => ⟨rfl, h'⟩⟩)⟩
  refine ⟨hpat, fun ⟨h, hh, hrel⟩ => ?_⟩
  obtain ⟨-, Δ, u, hu, hfib⟩ := realPlusPartialMap_arrowRel hg hb hh unitTerm _
    ((hrel _ _).mpr ((hR _ _).mpr ⟨rfl, .inl rfl⟩))
  exact hpat ⟨Δ, u, hu, fun z => (hfib z).symm.trans (hrel unitTerm z)⟩

/-- **`f` then `M_⊥`: a total, non-functional composite relation that no member has** (calibration;
ledger G1.rel, given S0.*, S1.wire, L.hMGU; the review of #516, item 6: "do not assume arbitrary
total relations admit shaped representatives"; the review of #510, P3: "Characterize when the union
of reachable fibres is realizable"; HD4b, l. 15: "At x with multiple matches, the union need not be
a single instance set (reuse #495 anti-diagonal fixture)"). At `1 → 2 → 2 × 2`, along `f`
(`ctxConstInl`), `M_⊥ = {a → pair(a, b), a → pair(b, a)}` (`ctxAntiFibre`) is reachably total,
not reachably functional and not `ContextOK` (`contextRepair_ctxTwoOutputs`). Decided here, for its
composite relation:
- no single pattern realises its fibre at `⋆`, and no R_c-shaped arrow has it
  (`ctxAntiFibre_not_realisable`);
- so no member of `⊢ 1^⊥, 2 × 2` has it, a member being R_c-shaped (D1-a,
  `rcShaped_of_arrowSequent`); that is `exists_member_compositeRel_iff`'s condition failing at `⋆`;
- with principal unifiers a composite exists; and every composite is exhaustive, relates `⋆` to
  `pair(a, b)` and to `pair(b, a)` alone, and is no member.

So this context has no repair by relation: not by a case-defined arrow, and not by a member. -/
theorem contextRepair_ctxAntiFibre (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some Fixtures.twoTwo) :
    ReachablyTotal κ g a b .one ctxConstInl ctxAntiFibre ∧
      ¬ ReachablyFunctional κ g a b ctxConstInl ctxAntiFibre ∧
      ¬ ContextOK κ g a b ctxConstInl ctxAntiFibre ∧
      (¬ ∃ (Δ : SortCtx genSignature) (u : Term signature),
        InT genSignature Δ Fixtures.twoTwo u ∧ ∀ z, InstanceSet genSignature Δ u z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
              unitTerm y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxAntiFibre
              y z) ∧
      (¬ ∃ h, RcShaped κ (arrowPlacement g b) h ∧
        ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) h γ z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
              γ y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxAntiFibre
              y z) ∧
      (¬ ∃ h, arrowSequent κ g b h ∧
        ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) h γ z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
              γ y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxAntiFibre
              y z) ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl ctxAntiFibre E) ∧
      ∀ E, CompositeExecution a ctxConstInl ctxAntiFibre E →
        ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) .one E ∧
        (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
          γ = unitTerm ∧ (z = pairTerm (inlTerm unitTerm) (inrTerm unitTerm) ∨
            z = pairTerm (inrTerm unitTerm) (inlTerm unitTerm))) ∧
        ¬ arrowSequent κ g b E := by
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  obtain ⟨-, hrt, hnrf, hnok, -, hex, hall⟩ := contextRepair_ctxTwoOutputs (g := g) hg ha hb
    (InTWith.pair hl hr) (InTWith.pair hr hl) fun e => inl_unit_ne_inr_unit (pairTerm_inj e).1
  obtain ⟨hpat, hshape⟩ := ctxAntiFibre_not_realisable (g := g) hg ha hb
  exact ⟨hrt, hnrf, hnok, hpat, hshape,
    fun ⟨h, hmem, hrel⟩ => hshape ⟨h, rcShaped_of_arrowSequent hg hb hmem, hrel⟩, hex,
    fun E hE => ⟨(hall E hE).2.1, (hall E hE).2.2.1, (hall E hE).2.2.2.2⟩⟩

/-- **`f` then `M_⊤`: a total, non-functional composite relation that an R_c-shaped member has,
though `ContextOK` fails** (calibration; ledger G1.rel, given S0.*, S1.wire, L.hMGU; the review of
#510, P3: "Failure of ContextOK does not preclude a shaped extensional representative"; HD4e,
l. 31: "multiple occurrences that nevertheless give equal/realizable fibres"). At `1 → 2 → 2`,
along `f` (`ctxConstInl`), `M_⊤ = {a → a, a → b}` (`ctxFullFibre`) is reachably total, not
reachably functional and not `ContextOK` (`contextRepair_ctxTwoOutputs`). Decided here, for its
composite relation:
- *an R_c-shaped member has it*: #496's `[+i(x), −o(y)]` at `1 → 2` (`calFreshOutput`), `y` fresh,
  is an R_c-shaped member of `⊢ 1^⊥, 2` whose relation is the composite relation
  (`calFreshOutput_arrowRel`). An equality of relations;
- *a single pattern realises its fibre at `⋆`* (`exists_member_compositeRel_iff`);
- *no case-defined arrow has it*, the relation not being functional;
- with principal unifiers a composite exists; and no composite is a member, nor `≃_c` to that
  member, `≃_c` to a member being one (`arrowSequent_of_equivC`).

So this relation has a shaped representative, which repairs no composite up to `≃_c`. -/
theorem contextRepair_ctxFullFibre (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some Fixtures.two) :
    ReachablyTotal κ g a b .one ctxConstInl ctxFullFibre ∧
      ¬ ReachablyFunctional κ g a b ctxConstInl ctxFullFibre ∧
      ¬ ContextOK κ g a b ctxConstInl ctxFullFibre ∧
      RcShaped κ (arrowPlacement g b) calFreshOutput ∧ arrowSequent κ g b calFreshOutput ∧
      (∀ γ z,
        ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) calFreshOutput
          γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
            γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxFullFibre
            y z) ∧
      (∃ (Δ : SortCtx genSignature) (u : Term signature), InT genSignature Δ Fixtures.two u ∧
        ∀ z, (∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1)
              ctxConstInl unitTerm y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxFullFibre
              y z) ↔ InstanceSet genSignature Δ u z) ∧
      (¬ ∃ f, CaseArrow κ g b f ∧
        ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
              γ y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxFullFibre
              y z) ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl ctxFullFibre E) ∧
      ∀ E, CompositeExecution a ctxConstInl ctxFullFibre E →
        ¬ arrowSequent κ g b E ∧ ¬ EquivC (arrowLocation κ g b) E calFreshOutput := by
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  obtain ⟨-, hrt, hnrf, hnok, hnocase, hex, hall⟩ := contextRepair_ctxTwoOutputs (g := g) hg ha
    hb hl hr inl_unit_ne_inr_unit
  have hR := ctxTwoOutputs_compositeRel (κ := κ) hg ha hb hl hr
  have hrc := calFreshOutput_rcShaped (κ := κ) hg hb
  have hmem := calFreshOutput_arrowSequent (κ := κ) hg hb
  have hval : ∀ z, IsValue genSignature Fixtures.two z ↔
      z = inlTerm unitTerm ∨ z = inrTerm unitTerm := fun z => by
    rw [← mem_genValues_iff, genValues_two]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  have hone : ∀ γ, IsValue genSignature .one γ ↔ γ = unitTerm := fun γ =>
    ⟨eq_unitTerm_of_isValue_one, fun h => by rw [h]; exact .unit⟩
  have hrel : ∀ γ z,
      ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) calFreshOutput
        γ z ↔
      ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
          γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxFullFibre
          y z := fun γ z =>
    (calFreshOutput_arrowRel hg hb).trans ((and_congr (hone γ) (hval z)).trans (hR γ z).symm)
  exact ⟨hrt, hnrf, hnok, hrc, hmem, hrel,
    (exists_member_compositeRel_iff hg ha hb).mp ⟨_, hrc, hmem, hrel⟩ unitTerm .unit, hnocase,
    hex, fun E hE => ⟨(hall E hE).2.2.2.2,
      fun h => (hall E hE).2.2.2.2 (arrowSequent_of_equivC hg hb hmem h)⟩⟩

end Fibres

/-! ## A fresh output variable at unit: it survives the cut, so the composite is not determinate

The review of #516, item 3: "constant context followed by calFreshOutput at 2→1 with a fresh output
variable at unit; prove actual residual fresh-variable survival using principal output/variant
lemmas, then failure of raw determinacy and success of E° … Semantic singletonhood alone does not
prove syntactic determinacy or fresh-variable survival." The survival is read off the principal
solution of each occurrence's class, as `not_caseArrow_calFreshUnit_composite` reads #496's. -/

section FreshOne

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {B : CaseSort genSignature.Base}

/-- **Every star of a composite of `f` then `[+i(x), −o(y)]` holds `+i(⋆)` and `−o(v)`, `v` a
variable** (calibration; ledger G1.comp, given S0.*, S1.wire; the review of #516, item 3: "prove
actual residual fresh-variable survival using principal output/variant lemmas"): at `1 → 2 → B`,
for every composite `E` of `f` (`ctxConstInl`) then `[+i(x), −o(y)]` (`calFreshOutput`, `y` fresh),
every representative and principal solution that `IsExecution` admits, and every occurrence of `E`,
the star holds the input ray `+i(⋆)` and an output ray `−o(v)` whose payload `v` is a variable.
- The occurrence's class is the line through `f`'s star, the wire and the star of `[+i(x), −o(y)]`
  (`composite_line`), and its output star carries `f`'s input `⋆` and `y`, each under the principal
  solution at its star (`composite_outputStar_payloads`).
- *Survival*: the substitution that sends `x` and the wire's variable to `inl ⋆` and keeps `y` a
  variable solves the class's equations (`composite_solves_iff`), so it factors through the
  principal solution (`LinkDiagram.exists_eq_subst_solutionAt`), whose image of `y` is therefore a
  variable (`exists_var_of_subst_eq_var`).
- The execution's star is a variant of the output star: the renaming keeps the closed `⋆` and
  sends a variable to a variable.

Whatever the sort `B` of the output: the argument reads the terms, not the number of values of
`B`. So the freshness of `y` is not removed by the cut, also where `B` has one value. -/
theorem composite_ctxConstInl_calFreshOutput_star (hg : κ g = some .one)
    (ha : κ a = some Fixtures.two) (hb : κ b = some B) {E : RawConstellation signature}
    (hE : CompositeExecution a ctxConstInl calFreshOutput E) (o : E.Occurrence) :
    ∃ (p q : Fin (E.starAt o).1) (n : Nat),
      (E.starAt o).2 p = LocalisedStellar.siteRay true (rootSite 0) unitTerm ∧
        (E.starAt o).2 q = LocalisedStellar.siteRay false (rootSite 1) (.var n) := by
  have hfs : RcShaped κ (arrowPlacement g a) ctxConstInl :=
    (ctxConstInl_caseArrow hg ha).1.toRcShaped
  have hgs := calFreshOutput_rcShaped (κ := κ) ha hb
  have hfne : ∃ k, (ctxConstInl k).isSome = true := ⟨0, rfl⟩
  have hgne : ∃ j, (calFreshOutput j).isSome = true := ⟨0, rfl⟩
  -- the star's input ray and output ray
  obtain ⟨hEp, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hfs) hfne
    (perStarArrow_of_rcShaped ha hgs) hgne).2 E hE
  have hs : E o.val = some (E.starAt o) := (Option.some_get o.property).symm
  obtain ⟨p₀, π', hp₀⟩ := hEp.shape.input o.val o.property
  obtain ⟨q₀, t, hq₀⟩ := hEp.shape.output o.val o.property
  rw [rayRef_eq_rayAt hs] at hp₀ hq₀
  obtain ⟨p, hp, -⟩ := exists_of_starRayAt hp₀
  obtain ⟨q, hq, -⟩ := exists_of_starRayAt hq₀
  -- the class of the occurrence: `f`'s star, the wire, the star of `[+i(x), −o(y)]`
  obtain ⟨σ₀, σ₁, hσ, hE⟩ := hE
  have hcut₀ : ¬ cutSites (.negAtom a) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom a) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  obtain ⟨rep, hcs, -, -, hvar⟩ := id hE
  obtain ⟨u, π, ρ, hρ⟩ := hvar o
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line hσ hg hfs hfne ha hgs hgne (hcs o).2
  obtain rfl : k = 0 := by
    obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, hc, -⟩ :=
      (groundSplit_eq_some (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mp hs'
    match k, hc with
    | 0, _ => rfl
    | k + 1, hc => simp at hc
  obtain rfl : j = 0 := by
    obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨c, hc, -⟩ := (groundSplit_eq_some (dom := [X]) (u := fun _ => Fixtures.varY)).mp hs'
    match j, hc with
    | 0, _ => rfl
    | j + 1, hc => simp at hc
  have h02 : v₀ ≠ v₂ := fun h => by
    have := congrArg (rep o).map.vertex h
    rw [hv₀, hv₂] at this
    omega
  have h12 : v₁ ≠ v₂ := fun h => by
    have := congrArg (rep o).map.vertex h
    rw [hv₁, hv₂] at this
    omega
  -- the output star's payloads, under the principal solution
  obtain ⟨hOin, hOout⟩ := composite_outputStar_payloads hσ hg hfs hfne ha hgs hgne (hcs o) u
    hcut₀ hcut₁ hv₀ hv₁ hv₂ hcases
    ((rayRef_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mpr
      ⟨unitTerm, rfl, .inl ⟨rfl, rfl⟩⟩)
    ((rayRef_groundSplit (dom := [X]) (u := fun _ => Fixtures.varY)).mpr
      ⟨X, rfl, .inr ⟨rfl, rfl⟩⟩)
  -- a solution that keeps `y` a variable: `x` and the wire's variable take `inl ⋆`
  have hgl : Term.Ground (inlTerm unitTerm) :=
    ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)
  have hgu : Term.Ground unitTerm := ground_of_isValue (S := genSignature) (τ := .one) .unit
  let ξ : Fin (rep o).graph.vertexCount → Nat → Term signature := fun w =>
    if w = v₂ then fun z => if z = 0 then inlTerm unitTerm else .var 1
    else fun _ => inlTerm unitTerm
  have hξ0 : ξ v₀ = fun _ => inlTerm unitTerm := ite_eq_right h02
  have hξ1 : ξ v₁ = fun _ => inlTerm unitTerm := ite_eq_right h12
  have hξ2 : ξ v₂ = fun z => if z = 0 then inlTerm unitTerm else .var 1 := ite_eq_left rfl
  have hξ : (rep o).Solves ξ := by
    refine (composite_solves_iff hσ hg hfs hfne ha hgs hgne (hcs o).2 hv₀ hv₁ hv₂ hcases).mpr
      ⟨fun q' t' hq' => ?_, fun q' w hq' => ?_⟩
    · obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ :=
        (rayRef_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mp hq'
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · rw [(LocalisedStellar.siteRay_inj he).2.2, hξ0, hξ1]
        exact LocalisedStellar.subst_eq_self_of_ground hgl _
    · rcases (calFreshOutput_rayRef hq').2 with ⟨-, he⟩ | ⟨-, he⟩
      · rw [(LocalisedStellar.siteRay_inj he).2.2, hξ1, hξ2]
        rfl
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  obtain ⟨μ, hμ⟩ := (rep o).exists_eq_subst_solutionAt u hξ
  have hμ2 := hμ v₂ 1
  rw [hξ2] at hμ2
  obtain ⟨z₂, hz₂, -⟩ := exists_var_of_subst_eq_var hμ2.symm
  -- a ray of the execution's star, renamed, is the output star's ray at the matching position
  have hO : ∀ i bb ℓ t', (E.starAt o).2 i = LocalisedStellar.siteRay bb ℓ t' →
      ((rep o).outputStar u (cutSites (.negAtom a) (2, []) (3, []))).2 (π.forward i) =
        LocalisedStellar.siteRay bb ℓ (Term.rename ρ.forward t') := fun i bb ℓ t' hi => by
    rw [← hρ i, hi]
    rfl
  refine ⟨p, q, ρ.backward z₂, ?_, ?_⟩
  · -- the input `⋆` is closed: the principal solution and the renaming keep it
    have h := hOin _ _ (hO p true _ π' hp)
    rw [LocalisedStellar.subst_eq_self_of_ground hgu] at h
    rw [hp, ← Term.rename_backward_forward ρ π', h, LocalisedStellar.rename_eq_self_of_ground hgu]
  · -- the output is the principal solution's image of `y`, a variable, renamed
    have h : Term.rename ρ.forward t = .var z₂ := (hOout _ _ (hO q false _ t hq)).trans hz₂
    rw [hq, ← Term.rename_backward_forward ρ t, h]
    rfl

/-- **`f` then `[+i(x), −o(y)]` at `2 → 1`: `ContextOK` and reachably functional, every composite
keeps the fresh variable, so none is determinate, and each normal form is a case-defined arrow**
(calibration; ledger G1.D4, given S0.*, S1.wire, L.hMGU; the review of #516, item 3: "constant
context followed by calFreshOutput at 2→1 with a fresh output variable at unit; prove actual
residual fresh-variable survival using principal output/variant lemmas, then failure of raw
determinacy and success of E° (at least for a supplied concrete execution; universal claim only if
justified). Semantic singletonhood alone does not prove syntactic determinacy or fresh-variable
survival"; #516's "optional regression: a composite under ContextOK and reachable functionality that
is not itself a CaseArrow"). At `1 → 2 → 1`: `f` (`ctxConstInl`) reaches `a = inl ⋆`, which the
one star of `M = [+i(x), −o(y)]` (`calFreshOutput`) alone admits, so `ContextOK f M`; and `M` is
reachably total and reachably functional, `1` having one value. With principal unifiers a composite
exists; and *every* composite `E`, for every representative and principal solution:
- has exactly one occurrence admitting `⋆`, and each of its stars holds `+i(⋆)` and `−o(v)`, `v`
  a variable: the fresh variable survives (`composite_ctxConstInl_calFreshOutput_star`);
- is an R_c-shaped member of `⊢ 1^⊥, 1` with relation `{(⋆, ⋆)}`, a total function;
- is not determinate, its star's sorted output variable not occurring in its input `⋆`, so it is
  no case-defined arrow, though its relation is a function;
- has a normal form `E°` that is a case-defined arrow, with `E ≃_c E°` (#516,
  `composite_caseArrow_freshNormal`), and is `≃_c` to the ground table `{⋆ → ⋆}` (`ctxUnitTable`),
  `ContextOK` holding (`composite_equivC_repair_iff_contextOK`).

The claim is universal: the survival is proved from the principality of each class's solution, not
from one chosen execution. -/
theorem contextRepair_ctxFreshOne (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    ContextOK κ g a b ctxConstInl calFreshOutput ∧
      ReachablyTotal κ g a b .one ctxConstInl calFreshOutput ∧
      ReachablyFunctional κ g a b ctxConstInl calFreshOutput ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl calFreshOutput E) ∧
      ∀ E, CompositeExecution a ctxConstInl calFreshOutput E →
        ClassCount (AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) E unitTerm) Eq 1 ∧
        (∀ o : E.Occurrence, ∃ (p q : Fin (E.starAt o).1) (n : Nat),
          (E.starAt o).2 p = LocalisedStellar.siteRay true (rootSite 0) unitTerm ∧
            (E.starAt o).2 q = LocalisedStellar.siteRay false (rootSite 1) (.var n)) ∧
        RcShaped κ (arrowPlacement g b) E ∧ arrowSequent κ g b E ∧
        (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
          γ = unitTerm ∧ z = unitTerm) ∧
        ¬ Determinate (arrowLocation κ g b) (arrowPlacement g b) E ∧
        ¬ CaseArrow κ g b E ∧
        CaseArrow κ g b (freshNormal (rootSite 1) .one E) ∧
        EquivC (arrowLocation κ g b) E (freshNormal (rootSite 1) .one E) ∧
        EquivC (arrowLocation κ g b) E ctxUnitTable := by
  have hcase := ctxConstInl_caseArrow hg ha
  have hrc := hcase.1.toRcShaped
  have hrel := ctxConstInl_arrowRel hg ha
  have hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
      unitTerm (inlTerm unitTerm) := (hrel _ _).mpr ⟨rfl, rfl⟩
  have hM : PerStarArrow κ a b calFreshOutput :=
    perStarArrow_of_rcShaped ha (calFreshOutput_rcShaped ha hb)
  have hMne : ∃ j, (calFreshOutput j).isSome = true := ⟨0, rfl⟩
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  -- the one star admits `a`, and no other star does
  have hzero : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calFreshOutput
      (inlTerm unitTerm) k → k = 0 := fun k h => by
    obtain ⟨c, -, hc, -⟩ := exists_subst_of_admitsInput_groundSplit (dom := [X])
      (u := fun _ => Fixtures.varY) h
    match k, hc with
    | 0, _ => rfl
    | k + 1, hc => simp at hc
  have hadm : ∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) calFreshOutput
      (inlTerm unitTerm) k ↔ k = 0 := fun k => by
    refine ⟨hzero k, ?_⟩
    rintro rfl
    obtain ⟨k', hk'⟩ := exists_admitsInput_of_arrowRel
      ((calFreshOutput_arrowRel (κ := κ) ha hb).mpr ⟨hl, .unit⟩)
    obtain rfl := hzero k' hk'
    exact hk'
  have hok : ContextOK κ g a b ctxConstInl calFreshOutput := fun γ y h => by
    obtain ⟨-, rfl⟩ := (hrel γ y).mp h
    exact ⟨0, (hadm 0).mpr rfl, fun k' hk' => (hadm k').mp hk'⟩
  -- every candidate into `1` is reachably functional: `1` has one value
  have hrf : ReachablyFunctional κ g a b ctxConstInl calFreshOutput := fun _ _ z z' _ hz hz' =>
    (eq_unitTerm_of_isValue_one (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) hz).2).trans
      (eq_unitTerm_of_isValue_one (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
        (arrowLocation_sortAt_output.trans hb) hz').2).symm
  -- the composite relation: `⋆` to `⋆`
  have hR : ∀ γ z,
      (∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
          γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) calFreshOutput
          y z) ↔ γ = unitTerm ∧ z = unitTerm := fun γ z =>
    ⟨fun ⟨y, hpy', hyz⟩ => ⟨((hrel γ y).mp hpy').1,
        eq_unitTerm_of_isValue_one ((calFreshOutput_arrowRel ha hb).mp hyz).2⟩,
      fun ⟨hγ, hz⟩ => ⟨inlTerm unitTerm, (hrel _ _).mpr ⟨hγ, rfl⟩,
        (calFreshOutput_arrowRel ha hb).mpr ⟨hl, by rw [hz]; exact .unit⟩⟩⟩
  -- the repaired table, `≃_c` to the composites under `ContextOK`
  obtain ⟨hT, hTrel⟩ := caseArrow_groundSplit_reachable (u := fun _ => unitTerm) hg ha hb hcase
    hrf fun γ hγ => (hR γ unitTerm).mpr ⟨eq_unitTerm_of_isValue_one hγ, rfl⟩
  refine ⟨hok, reachablyTotal_of_contextOK hg ha hcase hM.shape hok, hrf,
    (contextComposition hg ha hb hcase hM hMne).1, fun E hE => ?_⟩
  obtain ⟨hEp, hErel, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  obtain ⟨hErc, -⟩ :=
    (composite_rcShaped_exhaustive_iff_contextOK hg ha hb hcase hM hMne hE).mpr hok
  have hstar := composite_ctxConstInl_calFreshOutput_star hg ha hb hE
  -- not determinate: the star's output variable is sorted, and is not in its input `⋆`
  have hndet : ¬ Determinate (arrowLocation κ g b) (arrowPlacement g b) E := fun hdet => by
    obtain ⟨k₀, hk₀⟩ := exists_occurs_of_rcShaped hErc
    let o : E.Occurrence := ⟨k₀, hk₀⟩
    have hs : E o.val = some (E.starAt o) := (Option.some_get o.property).symm
    obtain ⟨Γ, hΓ⟩ := hEp.typed o.val _ hs
    obtain ⟨p, q, n, hp, hq⟩ := hstar o
    have hΓn : Γ n = some .one := by
      have hT := hΓ q
      rw [hq] at hT
      exact (InTWith.inv_var (inT_of_rayTyped (arrowLocation_sortAt_output.trans hb) hT)).1
    obtain ⟨p', ℓ, t, hℓ, hp', ht⟩ := hdet o.val _ hs Γ hΓ n .one q hΓn
      (by rw [hq]; exact hasVar_siteRay rfl)
    obtain rfl := inputSite_arrow_iff.mp hℓ
    have hk₁ : E.rayRef o.val p.val =
        some (LocalisedStellar.siteRay true (rootSite 0) unitTerm) := by
      rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
    rw [hEp.shape.star_payload_eq hs hk₁ p' hp'] at ht
    exact Term.ground_iff_forall_not_hasVar.mp
      (ground_of_isValue (S := genSignature) (τ := .one) .unit) n ht
  obtain ⟨hN, hEN, -⟩ := composite_caseArrow_freshNormal hg ha hb hcase hM hMne hok hrf hE
  exact ⟨((composite_admitsInput_count hg ha hb hcase hM hMne hE hpy 1).1).mpr
      (classCount_eq_length (ks := [0]) (by decide) fun k => by rw [hadm k]; simp),
    hstar, hErc, (composite_arrowSequent_iff_contextOK hg ha hb hcase hM hMne hE).mpr hok,
    fun γ z => (hErel γ z).trans (hR γ z), hndet, fun h => hndet h.1.determinate, hN, hEN,
    (composite_equivC_repair_iff_contextOK hg ha hb hcase hM hMne hE hT hTrel).2.mpr hok⟩

end FreshOne

/-! ## No compatible pair: reachable functionality alone permits an empty fibre

The review of #516, item 3: "A zero-compatible-pair fixture would also make explicit that reachable
functionality alone permits empty fibres." #510's empty-output regression, `f` then two stars at
`b`, read by the two predicates. -/

section Empty

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`f` then `[+i(b), −o(⋆)]` twice: reachably functional and not reachably total, the fibre at
`⋆` empty, and no case-defined arrow has the composite relation** (calibration; ledger G1.D4, given
S0.*, S1.wire, L.hMGU; the review of #516, item 3: "A zero-compatible-pair fixture would also make
explicit that reachable functionality alone permits empty fibres"; the review of #517, item 5: a
same-sort pair of nonempty well-typed per-star arrows with "no common middle value"). At
`1 → 2 → 1`, `f` (`ctxConstInl`) reaches `a = inl ⋆` alone, and both stars of `ctxTwiceB` have the
guard `b = inr ⋆`: both factors have a star, and no pair is solvable (#510,
`contextComposition_ctxTwiceB`). So
- the composite relation `R_M ∘ R_f` is empty: no star of `ctxTwiceB` admits `a`;
- `ReachablyFunctional f M` holds, vacuously, and `ReachablyTotal f M` fails, as `ContextOK f M`
  does: reachable functionality alone says nothing of the fibre's being inhabited;
- no case-defined arrow has the composite relation (`exists_caseArrow_compositeRel_iff`): the
  extensional repair needs reachable totality;
- with principal unifiers a composite exists; and every composite has no star, the empty relation,
  functional and not total, is not exhaustive, and is `≃_c` to no case-defined arrow (#516). -/
theorem contextRepair_ctxTwiceB (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    ReachablyFunctional κ g a b ctxConstInl ctxTwiceB ∧
      ¬ ReachablyTotal κ g a b .one ctxConstInl ctxTwiceB ∧
      ¬ ContextOK κ g a b ctxConstInl ctxTwiceB ∧
      (∀ γ z, ¬ ∃ y,
        ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxTwiceB y z) ∧
      (¬ ∃ f, CaseArrow κ g b f ∧
        ∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) f γ z ↔
          ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
              γ y ∧
            ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxTwiceB
              y z) ∧
      (HMGU → ∃ E, CompositeExecution a ctxConstInl ctxTwiceB E) ∧
      ∀ E, CompositeExecution a ctxConstInl ctxTwiceB E →
        (∀ k, ¬ Occurs E k) ∧
        (∀ γ z, ¬ ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z) ∧
        ¬ ExhaustiveAt genSignature (arrowLocation κ g b) (rootSite 0) .one E ∧
        ¬ ∃ f, CaseArrow κ g b f ∧ EquivC (arrowLocation κ g b) E f := by
  obtain ⟨-, hnone, -, -, hnok, hex, hall⟩ := contextComposition_ctxTwiceB hg ha hb
  have hcase := ctxConstInl_caseArrow hg ha
  have hrc := hcase.1.toRcShaped
  have hM : PerStarArrow κ a b ctxTwiceB :=
    groundSplit_two_one_perStarArrow ha hb (l := [inrTerm unitTerm, inrTerm unitTerm]) (by simp)
  have hMne : ∃ j, (ctxTwiceB j).isSome = true := ⟨0, rfl⟩
  -- the composite relation is empty: `f` reaches `a`, which no star of `ctxTwiceB` admits
  have hR : ∀ γ z, ¬ ∃ y,
      ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl γ y ∧
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxTwiceB y z := by
    rintro γ z ⟨y, hpy, hyz⟩
    obtain ⟨-, rfl⟩ := (ctxConstInl_arrowRel hg ha γ y).mp hpy
    obtain ⟨k, hk⟩ := exists_admitsInput_of_arrowRel hyz
    exact hnone k hk
  have hnrt : ¬ ReachablyTotal κ g a b .one ctxConstInl ctxTwiceB := fun h =>
    let ⟨y, z, h₁, h₂⟩ := h unitTerm .unit
    hR unitTerm z ⟨y, h₁, h₂⟩
  refine ⟨fun γ y z _ hpy hz _ => absurd ⟨y, hpy, hz⟩ (hR γ z), hnrt, hnok, hR,
    fun h => hnrt ((exists_caseArrow_compositeRel_iff hg ha hb hcase).mp h).1, hex,
    fun E hE => ?_⟩
  obtain ⟨-, hErel, -⟩ := (composite_perStarArrows hg ha hb (perStarArrow_of_rcShaped hg hrc)
    (exists_occurs_of_rcShaped hrc) hM hMne).2 E hE
  exact ⟨(hall E hE).1, fun γ z h => hR γ z ((hErel γ z).mp h), (hall E hE).2.2.2,
    fun h => hnok ((composite_equivC_caseArrow_iff hg ha hb hcase hM hMne hE).mp h).1⟩

end Empty

/-! ## What the repair forgets: one repaired arrow, two occurrences against one

`M_a` and `M_b` have one composite relation along `f`, so one repaired arrow; their composites have
two occurrences and one. The repair is by relation: it keeps no occurrence of the composite, no
key of #503's pair bijection, and no witness of which star produced a pair (#515's provenance
results). Nothing is quotiented here: the occurrences are counted, keyed and compared, not
identified. -/

section Forgets

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **The solvable pairs of `f` then a ground split with the output `⋆`** (support; private,
S0.exec): `f`'s one star, with each star whose guard unifies with `f`'s output `inl ⋆`. -/
private theorem solvablePair_ctxConstInl_iff {l : List (Term signature)} {k j : Nat} :
    SolvablePair ctxConstInl (groundSplit l fun _ => unitTerm) k j ↔
      k = 0 ∧ ∃ c, l[j]? = some c ∧ LocalisedStellar.Unifiable (inlTerm unitTerm) c := by
  constructor
  · rintro ⟨q, t, q', u, hq, hq', hu⟩
    obtain ⟨c₀, hc₀, ⟨-, he⟩ | ⟨-, he⟩⟩ :=
      (rayRef_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mp hq
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    obtain ⟨c, hc, ⟨-, he'⟩ | ⟨-, he'⟩⟩ :=
      (rayRef_groundSplit (dom := l) (u := fun _ => unitTerm)).mp hq'
    · rw [(LocalisedStellar.siteRay_inj he).2.2, (LocalisedStellar.siteRay_inj he').2.2] at hu
      refine ⟨?_, c, hc, hu⟩
      match k, hc₀ with
      | 0, _ => rfl
      | k + 1, hc₀ => simp at hc₀
    · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
  · rintro ⟨rfl, c, hc, hu⟩
    exact ⟨1, inlTerm unitTerm, 0, c,
      (rayRef_groundSplit (dom := [unitTerm]) (u := fun _ => inlTerm unitTerm)).mpr
        ⟨unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩,
      (rayRef_groundSplit (dom := l) (u := fun _ => unitTerm)).mpr ⟨c, hc, .inl ⟨rfl, rfl⟩⟩, hu⟩

/-- **The solvable pairs of `f` then `M_a`** (support; private, S0.exec): `f`'s star with each of
the two stars at `a`. -/
private theorem solvablePair_ctxConstInl_ctxRepeatA {k j : Nat} :
    SolvablePair ctxConstInl ctxRepeatA k j ↔ k = 0 ∧ (j = 0 ∨ j = 1) := by
  refine solvablePair_ctxConstInl_iff.trans (and_congr_right fun _ => ?_)
  match j with
  | 0 => exact ⟨fun _ => .inl rfl, fun _ => ⟨_, rfl, fun z => .var z, fun z => .var z, rfl⟩⟩
  | 1 => exact ⟨fun _ => .inr rfl, fun _ => ⟨_, rfl, fun z => .var z, fun z => .var z, rfl⟩⟩
  | 2 =>
      refine ⟨fun ⟨c, hc, hu⟩ => ?_, fun h => by omega⟩
      obtain rfl : inrTerm unitTerm = c := Option.some.inj hc
      exact absurd hu Fixtures.not_unifiable_inl_inr
  | j + 3 => exact ⟨fun ⟨c, hc, _⟩ => by simp at hc, fun h => by omega⟩

/-- **The solvable pairs of `f` then `M_b`** (support; private, S0.exec): `f`'s star with the one
star at `a`. -/
private theorem solvablePair_ctxConstInl_ctxRepeatB {k j : Nat} :
    SolvablePair ctxConstInl ctxRepeatB k j ↔ k = 0 ∧ j = 0 := by
  refine solvablePair_ctxConstInl_iff.trans (and_congr_right fun _ => ?_)
  match j with
  | 0 => exact ⟨fun _ => rfl, fun _ => ⟨_, rfl, fun z => .var z, fun z => .var z, rfl⟩⟩
  | 1 =>
      refine ⟨fun ⟨c, hc, hu⟩ => ?_, fun h => by omega⟩
      obtain rfl : inrTerm unitTerm = c := Option.some.inj hc
      exact absurd hu Fixtures.not_unifiable_inl_inr
  | 2 =>
      refine ⟨fun ⟨c, hc, hu⟩ => ?_, fun h => by omega⟩
      obtain rfl : inrTerm unitTerm = c := Option.some.inj hc
      exact absurd hu Fixtures.not_unifiable_inl_inr
  | j + 3 => exact ⟨fun ⟨c, hc, _⟩ => by simp at hc, fun h => by omega⟩

/-- **`M_a` and `M_b` have one repaired arrow, with one star; their composites have two occurrences
and one** (calibration; ledger G1.comp, given S0.*, S1.wire, L.hMGU; the review of #516, item 6:
"Compare labelled bundles retaining duplicate occurrence keys and witnesses (#515), not a quotient
by pointwise multiplicities"; HD4f, issuecomment-7327782545, l. 37: "Labelled bundles may retain
both histories while recovering a valid extensional result … Do not conflate the two repairs"; the
review of #503: "Retain indexed provenance, rather than treating pointwise multiplicity as
compositional"). At `1 → 2 → 1`, along `f` (`ctxConstInl`), for `M_a = {a → ⋆, a → ⋆, b → ⋆}`
(`ctxRepeatA`) and `M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`):
- *one repaired arrow*: the ground table `{⋆ → ⋆}` (`ctxUnitTable`) is a case-defined arrow whose
  relation is `R_{M_a} ∘ R_f` and is `R_{M_b} ∘ R_f`. It has one star; and every case-defined arrow
  `1 → 1` has exactly one star admitting `⋆` (`admitsInput_unique_of_rcShaped`, IC6), so no repaired
  arrow, whichever is taken, holds two;
- with principal unifiers both composites exist; and for *every* composite `E` of `f` then `M_a`
  and every composite `E'` of `f` then `M_b`:
  - `R_E = R_{E'}`, an equality of relations;
  - `E` has exactly two occurrences, with the keys `(0, 0)` and `(0, 1)` under #503's bijection of
    the occurrences with the solvable pairs (`composite_perStarArrows`), and each relates exactly
    `⋆` to `⋆`; `E'` has exactly one, with the key `(0, 0)`;
  - `E` is not `≃_c` to the table, and `E'` is (`composite_equivC_repair_iff_contextOK`).

So the repair is by relation: it identifies the two contexts, which have one relation, and keeps
neither the composites' occurrences nor their keys. The keys are those of one representative
family, as `IsExecution` admits several. No quotient of composites by multiplicities is defined:
the occurrences of `E` and `E'` are counted and keyed, not identified. -/
theorem contextRepair_ctxRepeat_occurrences (hg : κ g = some .one)
    (ha : κ a = some Fixtures.two) (hb : κ b = some .one) :
    CaseArrow κ g b ctxUnitTable ∧
      (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) ctxUnitTable
          γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
            γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatA y z) ∧
      (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) ctxUnitTable
          γ z ↔
        ∃ y, ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
            γ y ∧
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatB y z) ∧
      (∀ k, Occurs ctxUnitTable k ↔ k = 0) ∧
      (∀ f, CaseArrow κ g b f →
        ∃ k, AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) f unitTerm k ∧
          ∀ k', AdmitsInput genSignature (arrowLocation κ g b) (rootSite 0) f unitTerm k' →
            k' = k) ∧
      (HMGU → (∃ E, CompositeExecution a ctxConstInl ctxRepeatA E) ∧
        ∃ E, CompositeExecution a ctxConstInl ctxRepeatB E) ∧
      ∀ E E', CompositeExecution a ctxConstInl ctxRepeatA E →
        CompositeExecution a ctxConstInl ctxRepeatB E' →
        (∀ γ z, ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E γ z ↔
          ArrowRel genSignature (arrowLocation κ g b) (rootSite 0) (rootSite 1) E' γ z) ∧
        (∃ (o₀ o₁ : E.Occurrence) (pair : E.Occurrence → Nat × Nat), o₀ ≠ o₁ ∧
          (∀ o, o = o₀ ∨ o = o₁) ∧
          (∀ k j, SolvablePair ctxConstInl ctxRepeatA k j ↔ ∃ o, pair o = (k, j)) ∧
          pair o₀ = (0, 0) ∧ pair o₁ = (0, 1)) ∧
        (∀ (o : E.Occurrence) x z,
          StarJointRel genSignature (arrowLocation κ g b) (rootSite 0) [rootSite 1] (E.starAt o)
            (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm) ∧
        (∃ (o₀ : E'.Occurrence) (pair : E'.Occurrence → Nat × Nat), (∀ o, o = o₀) ∧
          (∀ k j, SolvablePair ctxConstInl ctxRepeatB k j ↔ ∃ o, pair o = (k, j)) ∧
          pair o₀ = (0, 0)) ∧
        ¬ EquivC (arrowLocation κ g b) E ctxUnitTable ∧
        EquivC (arrowLocation κ g b) E' ctxUnitTable := by
  obtain ⟨hrelA, hrelB, hrfA, hnokA, hrfB, hokB, -, hex, -, -⟩ :=
    contextDeterminacy_ctxRepeat hg ha hb
  have hcase := ctxConstInl_caseArrow hg ha
  have hrc := hcase.1.toRcShaped
  have hrel := ctxConstInl_arrowRel hg ha
  have hf := perStarArrow_of_rcShaped hg hrc
  have hfne : ∃ k, (ctxConstInl k).isSome = true := ⟨0, rfl⟩
  have hA : PerStarArrow κ a b ctxRepeatA :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inlTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hB : PerStarArrow κ a b ctxRepeatB :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inrTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hAne : ∃ j, (ctxRepeatA j).isSome = true := ⟨0, rfl⟩
  have hBne : ∃ j, (ctxRepeatB j).isSome = true := ⟨0, rfl⟩
  -- one table for both: each closed value of `1` reaches `⋆`, through `a`
  obtain ⟨hT, hTA⟩ := caseArrow_groundSplit_reachable (u := fun _ => unitTerm) hg ha hb hcase
    hrfA fun γ hγ => ⟨inlTerm unitTerm, (hrel _ _).mpr ⟨eq_unitTerm_of_isValue_one hγ, rfl⟩,
      (hrelA _).mpr rfl⟩
  obtain ⟨-, hTB⟩ := caseArrow_groundSplit_reachable (u := fun _ => unitTerm) hg ha hb hcase
    hrfB fun γ hγ => ⟨inlTerm unitTerm, (hrel _ _).mpr ⟨eq_unitTerm_of_isValue_one hγ, rfl⟩,
      (hrelB _).mpr rfl⟩
  refine ⟨hT, hTA, hTB, fun k => ?_, fun f hf' => ?_, hex, fun E E' hE hE' => ?_⟩
  · refine (occurs_groundSplit (dom := genValues .one) (u := fun _ => unitTerm)).trans ?_
    show k < 1 ↔ k = 0
    omega
  · have hfrc := hf'.1.toRcShaped
    obtain ⟨k, hk⟩ := exhaustiveAt_iff_admitsInput.mp
      ((arrowSequent_iff_exhaustiveAt hg hb hfrc).mp hf'.2) unitTerm .unit
    exact ⟨k, hk, fun k' hk' => admitsInput_unique_of_rcShaped hg hfrc hk' hk⟩
  obtain ⟨-, hErel, pair, hinj, hsolv, hrels⟩ :=
    (composite_perStarArrows hg ha hb hf hfne hA hAne).2 E hE
  obtain ⟨-, hErel', pair', hinj', hsolv', -⟩ :=
    (composite_perStarArrows hg ha hb hf hfne hB hBne).2 E' hE'
  -- `E`: two occurrences, keyed by `f`'s star and each of the two stars at `a`
  obtain ⟨o₀, h₀⟩ := (hsolv 0 0).mp (solvablePair_ctxConstInl_ctxRepeatA.mpr ⟨rfl, .inl rfl⟩)
  obtain ⟨o₁, h₁⟩ := (hsolv 0 1).mp (solvablePair_ctxConstInl_ctxRepeatA.mpr ⟨rfl, .inr rfl⟩)
  have hne : o₀ ≠ o₁ := fun h => by
    rw [h, h₁] at h₀
    cases h₀
  have htwo : ∀ o, o = o₀ ∨ o = o₁ := fun o => by
    obtain ⟨hk, hj⟩ := solvablePair_ctxConstInl_ctxRepeatA.mp ((hsolv _ _).mpr ⟨o, rfl⟩)
    rcases hj with hj | hj
    · exact .inl (hinj o o₀ (by rw [h₀]; exact Prod.ext hk hj))
    · exact .inr (hinj o o₁ (by rw [h₁]; exact Prod.ext hk hj))
  -- each occurrence relates `⋆` to `⋆`: the join of `f`'s star and a star `[+i(a), −o(⋆)]`
  have hrelo : ∀ (o : E.Occurrence) x z,
      StarJointRel genSignature (arrowLocation κ g b) (rootSite 0) [rootSite 1] (E.starAt o)
        (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm := fun o x z => by
    obtain ⟨sf, sg, hsf, hsg, h⟩ := hrels o
    obtain ⟨hk, hj⟩ := solvablePair_ctxConstInl_ctxRepeatA.mp ((hsolv _ _).mpr ⟨o, rfl⟩)
    rw [hk] at hsf
    obtain rfl : groundStar unitTerm (inlTerm unitTerm) = sf := Option.some.inj hsf
    have hsg' : sg = groundStar (inlTerm unitTerm) unitTerm := by
      rcases hj with hj | hj <;> rw [hj] at hsg <;> exact (Option.some.inj hsg).symm
    subst hsg'
    rw [h (pairValues x z)]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      exact ⟨((starJointRel_groundStar_iff hg ha .unit (.inl .unit) _ _).mp hxy).1,
        ((starJointRel_groundStar_iff ha hb (.inl .unit) .unit _ _).mp hyz).2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨inlTerm unitTerm,
        (starJointRel_groundStar_iff hg ha .unit (.inl .unit) _ _).mpr ⟨rfl, rfl⟩,
        (starJointRel_groundStar_iff ha hb (.inl .unit) .unit _ _).mpr ⟨rfl, rfl⟩⟩
  -- `E'`: one occurrence
  obtain ⟨o₀', h₀'⟩ := (hsolv' 0 0).mp (solvablePair_ctxConstInl_ctxRepeatB.mpr ⟨rfl, rfl⟩)
  have hone : ∀ o, o = o₀' := fun o => by
    obtain ⟨hk, hj⟩ := solvablePair_ctxConstInl_ctxRepeatB.mp ((hsolv' _ _).mpr ⟨o, rfl⟩)
    exact hinj' o o₀' (by rw [h₀']; exact Prod.ext hk hj)
  obtain ⟨-, hiffA⟩ := composite_equivC_repair_iff_contextOK hg ha hb hcase hA hAne hE hT hTA
  obtain ⟨-, hiffB⟩ := composite_equivC_repair_iff_contextOK hg ha hb hcase hB hBne hE' hT hTB
  exact ⟨fun γ z => (hErel γ z).trans ((hTA γ z).symm.trans ((hTB γ z).trans (hErel' γ z).symm)),
    ⟨o₀, o₁, pair, hne, htwo, hsolv, h₀, h₁⟩, hrelo, ⟨o₀', pair', hone, hsolv', h₀'⟩,
    fun h => hnokA (hiffA.mp h), hiffB.mpr hokB⟩

end Forgets

/-! ## The graph criterion counts outputs, not classes

The review of #516, item 6: "at-most-one distinct output z with an anchored graph witness (not
at-most-one graph class: duplicates at the same z are allowed)". `M_a` has two anchored graph
classes at its one output, and is reachably functional. -/

section Observed

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}

/-- **`M_a` at `(a, ⋆)`: two anchored graph classes at one output, and reachably functional**
(calibration; ledger G1.rel, given S0.*; the review of #516, item 6: "not at-most-one graph class:
duplicates at the same z are allowed"; HD4b, issuecomment-7327782545, l. 15: "two duplicate closed
stars give two input matches but one output value"). At `2 → 1`, the graph probe
`[−i(a)] ⊎ [+o(⋆)]` has exactly two anchored classes against `M_a = {a → ⋆, a → ⋆, b → ⋆}`
(`ctxRepeatA`), one through each star at `a`, and exactly one against
`M_b = {a → ⋆, b → ⋆, b → ⋆}` (`ctxRepeatB`) (`anchoredGraphProbe_count`). Along `f`
(`ctxConstInl`) both are reachably functional: at the one closed input `⋆`, the one output `⋆` has
a witness, so at most one distinct output has (`reachablyFunctional_iff_graphAnchored`). So the
graph criterion of reachable functionality counts the outputs that have a witness, not the
witnesses: it holds of `M_a` with two classes at one output. Branch uniqueness is the other
criterion, #514's flat probe, which has two classes of complete paths for `M_a` and one for `M_b`
(`flatProbe_ctxRepeat`, in `CaseTyped.ContextNaturalityCalibration`): `ContextOK f M_a` fails and
`ContextOK f M_b` holds. -/
theorem contextObservations_ctxRepeat (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) :
    (∀ n, GraphAnchoredClassCount (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatA
        (inlTerm unitTerm) unitTerm n ↔ n = 2) ∧
      (∀ n, GraphAnchoredClassCount (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxRepeatB
        (inlTerm unitTerm) unitTerm n ↔ n = 1) ∧
      ReachablyFunctional κ g a b ctxConstInl ctxRepeatA ∧
      ReachablyFunctional κ g a b ctxConstInl ctxRepeatB ∧
      ¬ ContextOK κ g a b ctxConstInl ctxRepeatA ∧ ContextOK κ g a b ctxConstInl ctxRepeatB := by
  obtain ⟨-, -, hrfA, hnokA, hrfB, hokB, -⟩ := contextDeterminacy_ctxRepeat hg ha hb
  have hi : (arrowLocation κ a b).CaseTypedAt (rootSite 0) Fixtures.two :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have ho : (arrowLocation κ a b).CaseTypedAt (rootSite 1) .one :=
    ⟨arrowLocation_sites.mpr (.inr rfl), arrowLocation_sortAt_output.trans hb⟩
  have hTA : Typed genSignature (arrowLocation κ a b) ctxRepeatA :=
    typed_groundSplit_two_one ha hb (by simp)
  have hTB : Typed genSignature (arrowLocation κ a b) ctxRepeatB :=
    typed_groundSplit_two_one ha hb (by simp)
  have hMA : ArrowShape (rootSite 0) (rootSite 1) ctxRepeatA := arrowShape_groundSplit
  have hMB : ArrowShape (rootSite 0) (rootSite 1) ctxRepeatB := arrowShape_groundSplit
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  -- the stars of a split with the output `⋆` that realise `(a, ⋆)`: those with the guard `a`
  have hreal : ∀ {l : List (Term signature)}, (∀ c ∈ l, IsValue genSignature Fixtures.two c) →
      ∀ k, (∃ s, groundSplit l (fun _ => unitTerm) k = some s ∧
        StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
          (pairValues (inlTerm unitTerm) unitTerm)) ↔ l[k]? = some (inlTerm unitTerm) := by
    intro l hlv k
    constructor
    · rintro ⟨s, hs, hsj⟩
      obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
      rw [((starJointRel_groundStar_iff ha hb (hlv c (List.mem_of_getElem? hc)) .unit _ _).mp
        hsj).1]
      exact hc
    · intro hk
      exact ⟨_, groundSplit_eq_some.mpr ⟨_, hk, rfl⟩,
        (starJointRel_groundStar_iff ha hb hl .unit _ _).mpr ⟨rfl, rfl⟩⟩
  have hkA : ∀ k, k ∈ [0, 1] ↔
      [inlTerm unitTerm, inlTerm unitTerm, inrTerm unitTerm][k]? = some (inlTerm unitTerm) :=
    fun k => by
      match k with
      | 0 => exact ⟨fun _ => rfl, fun _ => by decide⟩
      | 1 => exact ⟨fun _ => rfl, fun _ => by decide⟩
      | 2 => exact ⟨fun h => absurd h (by decide),
          fun h => absurd (Option.some.inj h).symm inl_unit_ne_inr_unit⟩
      | k + 3 => exact ⟨fun h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          omega, fun h => by simp at h⟩
  have hkB : ∀ k, k ∈ [0] ↔
      [inlTerm unitTerm, inrTerm unitTerm, inrTerm unitTerm][k]? = some (inlTerm unitTerm) :=
    fun k => by
      match k with
      | 0 => exact ⟨fun _ => rfl, fun _ => by decide⟩
      | 1 => exact ⟨fun h => absurd h (by decide),
          fun h => absurd (Option.some.inj h).symm inl_unit_ne_inr_unit⟩
      | 2 => exact ⟨fun h => absurd h (by decide),
          fun h => absurd (Option.some.inj h).symm inl_unit_ne_inr_unit⟩
      | k + 3 => exact ⟨fun h => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          omega, fun h => by simp at h⟩
  have hlA : ∀ c ∈ [inlTerm unitTerm, inlTerm unitTerm, inrTerm unitTerm],
      IsValue genSignature Fixtures.two c := fun c hc => by
    have hc' : c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by simpa using hc
    rcases hc' with rfl | rfl
    · exact hl
    · exact hr
  have hlB : ∀ c ∈ [inlTerm unitTerm, inrTerm unitTerm, inrTerm unitTerm],
      IsValue genSignature Fixtures.two c := fun c hc => by
    have hc' : c = inlTerm unitTerm ∨ c = inrTerm unitTerm := by simpa using hc
    rcases hc' with rfl | rfl
    · exact hl
    · exact hr
  exact ⟨fun n => anchoredGraphProbe_count SortOracle.gen rootSite_zero_ne_one hi ho hMA hTA hl
      .unit (ks := [0, 1]) (by decide) (fun k => (hkA k).trans (hreal hlA k).symm) n,
    fun n => anchoredGraphProbe_count SortOracle.gen rootSite_zero_ne_one hi ho hMB hTB hl .unit
      (ks := [0]) (by decide) (fun k => (hkB k).trans (hreal hlB k).symm) n,
    hrfA, hrfB, hnokA, hokB⟩

end Observed

end TranscendentalSyntax.MLL.CaseTyped
