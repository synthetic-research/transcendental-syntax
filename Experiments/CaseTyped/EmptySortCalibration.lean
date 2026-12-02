import Experiments.CaseTyped.Roles
import Experiments.CaseTyped.Grounding

/-!
# R_c⁺: the empty-sort boundary, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module calibrates F1, grounding (`CaseTyped.Grounding`;
plan issuecomment-7284732686, §3), and the instance sets of B4 at a signature with an uninhabited
base sort, as the review of #480 asks (§3, "Empty-sort boundary"). No definition changes:
`ClosedSorted` and `InstanceSet` are as Gate 0 has them.

**What it defines.**
- For `emptyBaseSignature`, one base sort, `b`, and no base constructor, so `b` is uninhabited while
  `1` is not, a sort oracle without choice (`SortOracle.emptyBase`): `SortOracle.ofData` needs a
  value of every base sort, which this signature has not. The signature was defined here, and moved
  unchanged to `CaseTyped.Sorts`, its lowest actual owner, when `CaseTyped.EmptyTypeCalibration`
  became its second consumer: no module may import a calibration module.
- At `locOne = {o : 1}`, `o = (1, [])`: two sort contexts, `ctxGood`, empty, and `ctxBad`, which
  sorts `x` (name `0`) by `1` and an unused name (`1`) by the uninhabited `b`.
- Two fixture statements, as `CaseTyped.Targets` states its fixtures, for the two calibrations that
  the review asks: `Fixtures.fixtureEmptyBaseOracle` and `Fixtures.fixtureEmptyBaseInstanceSets`.

**What it proves.**
- *F1's oracle path beyond inhabited bases* (`Fixtures.fixtureEmptyBaseOracle_holds`):
  `ε = [+o(x)]`, typed by `ctxBad`, which carries the unused uninhabited entry, against the point
  `[−o(⋆)]`: every diagram of the pair is correct iff it has a sorted ground solution, through
  `SortOracle.emptyBase`, and the one-edge diagram has one. F1 restricts the context to the star's
  variables, so the unused entry is harmless (`BasesInhabited` fails here:
  `emptyBase_not_basesInhabited`).
- *The instance-set phenomenon* (`instanceSet_ctxBad_empty`, `instanceSet_ctxGood`; with the next
  item, `Fixtures.fixtureEmptyBaseInstanceSets_holds`): `⋆` is in `T_1` under both contexts, but
  `⟦⋆⟧` is empty under `ctxBad`, since a closed sorted substitution needs a value of `b` for the
  unused name, and is `{⋆}` under `ctxGood`.
- *Its consequence, the review's hand counterexample* (`not_theorem2Formula_emptyBase`): Theorem 2's
  formula fails at `1` over this signature: take `X = {(ctxBad, ⋆)}` and query `(ctxGood, ⋆)`; the
  point is in `X^⊥⊥` (the Galois inclusion), but `⟦⋆⟧` under `ctxGood` is not covered by the empty
  instance set of `X`'s point. So Theorem 2 at exact sorts needs its hypotheses (`exactness` asks
  `BasesInhabited`) or a convention on unused context entries.

**Source contract.** The review of #480, §3: "Take a signature with one base sort b and no
constructors, so b is uninhabited. Let t = unitTerm at sort one, Γ_good everywhere none, and Γ_bad
assign an unused name sort base b. … InstanceSet under Γ_good is the singleton {unitTerm}, whereas
under Γ_bad it is empty. Thus theorem2Formula S one o itself would be false if asserted for all
arbitrary signatures"; and "An empty-base test of the oracle path (e.g. sort one + empty base, and a
deliberately unused uninhabited context entry) would be a valuable calibration of F1's strengthened
scope."

**What is not claimed.** A decision on the context convention (restricting `ClosedSorted` to the
relevant variables, or asking inhabited contexts): the review leaves it to the extension of instance
sets to empty sorts. That the Gate 0 target `biorthogonalFormula` fails: it is stated at
`genSignature`, where every sort is inhabited.

**Axioms.** No `Classical.choice`.

**Ledger** (plan §4). Scope: base. Calibration: the contexts and the theorems (S0.sorts, S0.pres,
S0.psh); the signature's row moved with it to `CaseTyped.Sorts`. Support: the oracle. Supplied here:
nothing. Generated here: nothing.

**Imports.** `CaseTyped.Grounding`, for F1's oracle path; `CaseTyped.Roles`, for the one-edge
diagram, the point's universe and the Galois connection by role. `emptyBaseSignature` comes from
`CaseTyped.Sorts` through both.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## A signature with an uninhabited base sort

`emptyBaseSignature`, one base sort and no base constructor, is `CaseTyped.Sorts`'. -/

/-- **The base sort has no value** (calibration; ledger S0.sorts). -/
theorem emptyBase_not_inhabited : ¬ SortInhabited emptyBaseSignature (.base ()) := by
  rintro ⟨v, hv⟩
  generalize hs : (CaseSort.base () : CaseSort emptyBaseSignature.Base) = s at hv
  cases hv with
  | var h => exact h
  | unit => cases hs
  | inl _ => cases hs
  | inr _ => cases hs
  | pair _ _ => cases hs
  | @base c _ _ => exact nomatch c

/-- **So not every base sort is inhabited** (calibration; ledger S0.sorts): F1 does not need it. -/
theorem emptyBase_not_basesInhabited : ¬ BasesInhabited emptyBaseSignature :=
  fun h => emptyBase_not_inhabited (h ())

/-- **A value of each inhabited sort of `emptyBaseSignature`** (support; ledger S0.pres): `⋆` at
`1`, the first injection with a value, products of values, and none at `b`. -/
def emptyBaseValue : CaseSort emptyBaseSignature.Base → Option (Term signature)
  | .one => some unitTerm
  | .sum a b => match emptyBaseValue a with
    | some v => some (inlTerm v)
    | none => (emptyBaseValue b).map inrTerm
  | .prod a b => match emptyBaseValue a, emptyBaseValue b with
    | some v, some w => some (pairTerm v w)
    | _, _ => none
  | .base _ => none

private theorem emptyBaseValue_some :
    ∀ {τ : CaseSort emptyBaseSignature.Base} {v : Term signature}, emptyBaseValue τ = some v →
      IsValue emptyBaseSignature τ v
  | .one, _, h => by cases h; exact InTWith.unit
  | .sum a b, v, h => by
      unfold emptyBaseValue at h
      cases ha : emptyBaseValue a with
      | some w =>
          rw [ha] at h
          cases h
          exact InTWith.inl (emptyBaseValue_some ha)
      | none =>
          rw [ha] at h
          cases hb : emptyBaseValue b with
          | none => rw [hb] at h; cases h
          | some w =>
              rw [hb] at h
              cases h
              exact InTWith.inr (emptyBaseValue_some hb)
  | .prod a b, v, h => by
      unfold emptyBaseValue at h
      cases ha : emptyBaseValue a <;> cases hb : emptyBaseValue b <;> rw [ha, hb] at h <;>
        try cases h
      exact InTWith.pair (emptyBaseValue_some ha) (emptyBaseValue_some hb)
  | .base _, _, h => by cases h

private theorem emptyBaseValue_none :
    ∀ {τ : CaseSort emptyBaseSignature.Base}, emptyBaseValue τ = none →
      ¬ SortInhabited emptyBaseSignature τ
  | .one, h, _ => by cases h
  | .sum a b, h, ⟨v, hv⟩ => by
      unfold emptyBaseValue at h
      cases ha : emptyBaseValue a with
      | some w => rw [ha] at h; cases h
      | none =>
          rw [ha] at h
          cases hb : emptyBaseValue b with
          | some w => rw [hb] at h; cases h
          | none =>
              generalize hs : CaseSort.sum a b = s at hv
              cases hv with
              | var h' => exact h'
              | unit => cases hs
              | inl hu => cases hs; exact emptyBaseValue_none ha ⟨_, hu⟩
              | inr hu => cases hs; exact emptyBaseValue_none hb ⟨_, hu⟩
              | pair _ _ => cases hs
              | @base c _ _ => exact nomatch c
  | .prod a b, h, ⟨v, hv⟩ => by
      generalize hs : CaseSort.prod a b = s at hv
      cases hv with
      | var h' => exact h'
      | unit => cases hs
      | inl _ => cases hs
      | inr _ => cases hs
      | pair hu hw =>
          cases hs
          unfold emptyBaseValue at h
          cases ha : emptyBaseValue a with
          | none => exact emptyBaseValue_none ha ⟨_, hu⟩
          | some x =>
              cases hb : emptyBaseValue b with
              | none => exact emptyBaseValue_none hb ⟨_, hw⟩
              | some y => rw [ha, hb] at h; cases h
      | @base c _ _ => exact nomatch c
  | .base _, _, h => emptyBase_not_inhabited h

/-- **A sort oracle for `emptyBaseSignature`, without choice** (support; ledger S0.sorts): a value
at each inhabited sort, none at the others, and no constructor to decode. -/
def SortOracle.emptyBase : SortOracle emptyBaseSignature where
  value := emptyBaseValue
  value_some := emptyBaseValue_some
  value_none := emptyBaseValue_none
  decode := fun _ _ => none
  decode_some := fun h => by cases h
  decode_ctor := fun c => nomatch c

/-! ## Two contexts at `{o : 1}` -/

/-- **The location `{o : 1}`**, `o = (1, [])`, over `emptyBaseSignature` (calibration; ledger
S0.interface). -/
def locOne : Location emptyBaseSignature := Location.single (rootSite 1) .one

/-- **The empty context** (calibration; ledger S0.sorts; the review's `Γ_good`). -/
def ctxGood : SortCtx emptyBaseSignature := fun _ => none

/-- **A context sorting `x` by `1` and the unused name `1` by the uninhabited `b`** (calibration;
ledger S0.sorts; the review's `Γ_bad`, with `x` sorted too, so that it types `ε`). -/
def ctxBad : SortCtx emptyBaseSignature := fun x =>
  if x = 0 then some .one else if x = 1 then some (.base ()) else none

/-- **`⋆` is in `T_1` under both contexts** (calibration; ledger S0.sorts). -/
theorem inT_unit_ctx : InT emptyBaseSignature ctxGood .one unitTerm ∧
    InT emptyBaseSignature ctxBad .one unitTerm :=
  ⟨InTWith.unit, InTWith.unit⟩

/-- **Under `ctxBad`, `⟦⋆⟧` is empty** (calibration; ledger S0.pres; the review of #480, §3): a
closed sorted substitution for `ctxBad` needs a value of `b` for the unused name `1`. -/
theorem instanceSet_ctxBad_empty (v : Term signature) :
    ¬ InstanceSet emptyBaseSignature ctxBad unitTerm v := by
  rintro ⟨θ, hθ, -⟩
  exact emptyBase_not_inhabited ⟨_, hθ 1 _ rfl⟩

/-- **Under `ctxGood`, `⟦⋆⟧` is `{⋆}`** (calibration; ledger S0.pres; the review of #480, §3). -/
theorem instanceSet_ctxGood (v : Term signature) :
    InstanceSet emptyBaseSignature ctxGood unitTerm v ↔ v = unitTerm := by
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact subst_unitTerm θ
  · rintro rfl
    exact ⟨fun _ => unitTerm, ⟨fun _ _ h => by simp [ctxGood] at h, subst_unitTerm _⟩⟩

/-- **Theorem 2's formula fails at `1` over `emptyBaseSignature`** (calibration; ledger G0.biorth;
the review of #480, §3, its hand counterexample to an unrestricted generalisation): with
`X = {(ctxBad, ⋆)}`, the point `[−o(⋆)]`, queried under `ctxGood`, is in `X^⊥⊥` by the Galois
inclusion, but its instance set `{⋆}` is not covered by the empty instance set of `X`'s point. -/
theorem not_theorem2Formula_emptyBase :
    ¬ theorem2Formula emptyBaseSignature .one (rootSite 1) := by
  intro h
  have hX : ∀ Γ x, (Γ = ctxBad ∧ x = unitTerm) → InT emptyBaseSignature Γ .one x := by
    rintro Γ x ⟨rfl, rfl⟩
    exact InTWith.unit
  have key := (h (fun Γ x => Γ = ctxBad ∧ x = unitTerm) hX ctxGood unitTerm InTWith.unit).mp
  have hmem : membersOf locOne (testsOf locOne (pointsOf (rootSite 1)
      (fun Γ x => Γ = ctxBad ∧ x = unitTerm))) (point (rootSite 1) unitTerm) := by
    refine ((polarGalois_holds emptyBaseSignature locOne).2.2.1 _ _ ?_ ?_).mpr (fun _ h => h)
      _ ⟨ctxBad, unitTerm, ⟨rfl, rfl⟩, rfl⟩
    · rintro M ⟨Γ, x, ⟨rfl, rfl⟩, rfl⟩
      exact universeOne_point (Γ := ctxGood) InTWith.unit
    · exact fun T hT => hT.1
  obtain ⟨-, hcov⟩ := key hmem
  obtain ⟨Γ', x, ⟨rfl, rfl⟩, hv⟩ := hcov unitTerm ((instanceSet_ctxGood unitTerm).mpr rfl)
  exact instanceSet_ctxBad_empty unitTerm hv

/-! ## F1's oracle path at `{o : 1}` -/

/-- **`ε = [+o(x)]` is typed at `{o : 1}` by `ctxBad`**, whose unused entry is uninhabited
(calibration; ledger S0.universe). -/
theorem typed_discardStar_ctxBad :
    Typed emptyBaseSignature locOne (discardStar (rootSite 1)) := by
  intro k s hs
  cases k with
  | zero =>
      cases hs
      exact ⟨ctxBad, fun _ => .inl ⟨true, _, X, rfl, rfl,
        .inl ⟨.one, rfl, InTWith.var ⟨rfl, _, InTWith.unit⟩⟩⟩⟩
  | succ k => cases hs

/-- **The point `[−o(⋆)]` is typed at `{o : 1}`** (calibration; ledger S0.universe). -/
theorem typed_pointUnit_one : Typed emptyBaseSignature locOne (point (rootSite 1) unitTerm) :=
  typed_point (Γ := ctxGood) InTWith.unit

/-- **The link of `[−o(⋆)] ⊎ [+o(x)]` at `{o : 1}`** (calibration; ledger S0.duality). -/
theorem dualC_pointUnit_discard :
    DualC locOne (LocalisedStellar.siteRay false (rootSite 1) unitTerm)
      (LocalisedStellar.siteRay true (rootSite 1) X) :=
  ⟨false, _, unitTerm, X, rfl, rfl, plainTerm_ctorTerm (plainTerm_branchTerm _), plainTerm_X,
    .inl ⟨.one, rfl, rfl⟩⟩

namespace Fixtures

/-- **F1's oracle path at a signature with an uninhabited base sort** (fixture; ledger S0.psh;
the review of #480, §3): `BasesInhabited` fails, `ε` is typed by a context with an unused
uninhabited entry, every diagram of `[−o(⋆)] ⊎ ε` is correct iff it has a sorted ground solution,
through the choice-free `SortOracle.emptyBase`, and the one-edge diagram has one. -/
def fixtureEmptyBaseOracle : Prop :=
  ¬ BasesInhabited emptyBaseSignature ∧ ctxBad 1 = some (.base ()) ∧
    ¬ SortInhabited emptyBaseSignature (.base ()) ∧
    (∀ δ : PairDiagram locOne (point (rootSite 1) unitTerm)
      (discardStar (rootSite 1)), δ.Correct ↔ δ.GroundCorrect locOne) ∧
    (pointConsumerDiagram dualC_pointUnit_discard).GroundCorrect locOne

/-- **F1's oracle path at an uninhabited base, proved** (calibration; ledger S0.psh; the review of
#480, §3). -/
theorem fixtureEmptyBaseOracle_holds : fixtureEmptyBaseOracle :=
  ⟨emptyBase_not_basesInhabited, rfl, emptyBase_not_inhabited,
    pairDiagram_correct_iff_groundCorrect_of_oracle SortOracle.emptyBase typed_pointUnit_one
      typed_discardStar_ctxBad,
    (pairDiagram_correct_iff_groundCorrect_of_oracle SortOracle.emptyBase typed_pointUnit_one
      typed_discardStar_ctxBad _).mp (pointConsumerDiagram_correct dualC_pointUnit_discard)⟩

/-- **The instance sets under a context with an unused uninhabited entry** (fixture; ledger S0.pres;
the review of #480, §3): `⟦⋆⟧` is empty under `ctxBad` and `{⋆}` under `ctxGood`, and Theorem 2's
formula fails at `1` over `emptyBaseSignature`. -/
def fixtureEmptyBaseInstanceSets : Prop :=
  (∀ v, ¬ InstanceSet emptyBaseSignature ctxBad unitTerm v) ∧
    (∀ v, InstanceSet emptyBaseSignature ctxGood unitTerm v ↔ v = unitTerm) ∧
    ¬ theorem2Formula emptyBaseSignature .one (rootSite 1)

/-- **The instance sets, proved** (calibration; ledger S0.pres; the review of #480, §3). -/
theorem fixtureEmptyBaseInstanceSets_holds : fixtureEmptyBaseInstanceSets :=
  ⟨instanceSet_ctxBad_empty, instanceSet_ctxGood, not_theorem2Formula_emptyBase⟩

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
