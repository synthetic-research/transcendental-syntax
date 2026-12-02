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

**Source contract.**
- The review of #516, item 6: "RepeatA should be the positive regression of extensional repair and
  negative regression of raw EquivC. For nondeterministic fibres, separately test single-pattern
  realizability (anti-diagonal #495), and do not assume arbitrary total relations admit shaped
  representatives".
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
repair composes. For nondeterministic fibres, no general theorem beyond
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

**Choice.** `Classical.choice` is used by the fixture theorems about composites or members, through
`CaseTyped.Composition`, IC6, D1-a and D1-b: `contextRepair_ctxRepeat`,
`contextRepair_ctxTwoOutputs`, `contextRepair_ctxAntiFibre` and `contextRepair_ctxFullFibre`. The
data and the relational facts use none: `ctxUnitTable`, `rowTable_perStarArrow`,
`arrowRel_rowTable_iff`, `admitsInput_rowTable_iff`, `ctxTwoOutputs`, `ctxAntiFibre`,
`ctxFullFibre`, `ctxTwoOutputs_arrowRel`, `ctxTwoOutputs_compositeRel` and
`ctxAntiFibre_not_realisable`.

**Ledger** (plan §4). Scope: base. Calibration: the data `ctxUnitTable` (G1.cmor), `ctxTwoOutputs`,
`ctxAntiFibre` and `ctxFullFibre` (G1.rel); the fixture theorems `contextRepair_ctxRepeat` (G1.D4,
given S0.*, S1.wire, L.hMGU), `contextRepair_ctxTwoOutputs` (G1.comp, given S0.*, S1.wire, L.hMGU),
`ctxAntiFibre_not_realisable` (G1.rel, given S0.*), and `contextRepair_ctxAntiFibre` and
`contextRepair_ctxFullFibre` (G1.rel, given S0.*, S1.wire, L.hMGU); with the HD4 record, and HD3's
for `f`. Support: the lemmas on tables of closed rows and on `ctxTwoOutputs`' relation
(S0.sequent). One helper is private. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ContextRepair`, for the theorems (`ReachablyTotal`,
`caseArrow_groundSplit_reachable`, `composite_equivC_repair_iff_contextOK`,
`composite_exhaustiveAt_iff_reachablyTotal`, `exists_caseArrow_compositeRel_iff`,
`exists_member_compositeRel_iff`); `CaseTyped.ContextDeterminacyCalibration`, for #516's fixture
(`contextDeterminacy_ctxRepeat`); `CaseTyped.CutDischarge`, for #504's tables (`rowTable`,
`rowTable_apply`, `occurs_rowTable`, `plainArrowShape_rowTable`); and
`CaseTyped.PerStarCalibration`, for the relation of a closed ground star
(`starJointRel_groundStar_iff`). Through them `CaseTyped.ContextCompositionCalibration`
(`groundSplit_two_one_perStarArrow`, `classCount_eq_length`), `CaseTyped.ContextCalibration`
(`ctxRepeatA`, `inl_unit_ne_inr_unit`), `CaseTyped.ContextSpecializationCalibration`
(`ctxConstInl`, `ctxConstInl_arrowRel`, `ctxConstInl_caseArrow`),
`CaseTyped.CompositionCalibration` (`calFreshOutput`, `calFreshOutput_rcShaped`,
`calFreshOutput_arrowSequent`, `calFreshOutput_arrowRel`, `genValues_two`),
`CaseTyped.Realisation` (`realPlusPartialMap_arrowRel`, `Fixtures.fixtureAntiDiagonal_holds`,
`rayTyped_groundStar`), `CaseTyped.Members` (`rcShaped_of_arrowSequent`,
`arrowSequent_of_equivC`), `CaseTyped.ContextComposition` (`composite_admitsInput_count`,
`contextComposition`) and `CaseTyped.AnchoredProbes` (`exists_starJointRel_of_admitsInput`). It is
a calibration module: it imports `CaseTyped.ContextDeterminacyCalibration` and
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
      ctxUnitTable γ z ↔ γ = unitTerm ∧ z = unitTerm := fun γ z => (hTrel γ z).trans ⟨?_, ?_⟩
  · refine ⟨fun γ hγ => let ⟨y, h₁, h₂⟩ := hu γ hγ; ⟨y, _, h₁, h₂⟩, hrfA, hnokA, hT, hTunit,
      hTrel, fun hMGU => (hex hMGU).1, fun E hE => ?_⟩
    obtain ⟨hEf, hiff⟩ :=
      composite_equivC_repair_iff_contextOK hg ha hb hcase hA hAne hE hT hTrel
    exact ⟨hEf, fun h => hnokA (hiff.mp h), (hallA E hE).2.2.2⟩
  · rintro ⟨y, hpy, hyz⟩
    obtain ⟨rfl, rfl⟩ := (hrel γ y).mp hpy
    exact ⟨rfl, (hrelA z).mp hyz⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨inlTerm unitTerm, (hrel _ _).mpr ⟨rfl, rfl⟩, (hrelA _).mpr rfl⟩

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

end TranscendentalSyntax.MLL.CaseTyped
