import Experiments.CaseTyped.ContextNaturality
import Experiments.CaseTyped.ContextProbe
import Experiments.CaseTyped.ContextCompositionCalibration

/-!
# R_c⁺: a calibration of the context track's follow-ups

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of `CaseTyped.ContextNaturality`
and `CaseTyped.ContextProbe`, after the reviews of #505 (P2) and #510 (P0). Each claim about
composites is quantified over every composite, and each existence claim is stated apart, under
`HMGU` where it needs it, so that nothing holds by vacuity.

**What it proves.**
- *An ill-typed branch that admission cannot see* (`contextOK_illTyped`), the review of #505's
  P2. At `1 → 1 + 1`, `M_ill = {[+i(⋆), −o(inl ⋆)], [+i(⋆), −o(inr (inl ⋆))]}` (`ctxIllTyped`) has
  the arrow shape star by star but is not typed: its second branch's output is no term of `1 + 1`
  (`not_inT_two_inr_inl_unit`), so only its first branch admits `⋆`. So `ContextOK id M_ill`
  holds, and the relational theorem, whose hypotheses are the arrow shape and `ContextOK`, applies:
  the specialization is an R_c-shaped member relating `⋆` to `inl ⋆` alone, the ill-typed branch
  dropped. But the anchored probe `M_ill ⊎ [−i(⋆)]` has two classes, `D_c` linking the point to
  every guard at the case-typed input (`anchoredClassCount_congr_dualC`); and the cut sees both
  branches: at `1 → 1 + (1 + 1)` `M_ill` is a per-star arrow, where `ContextOK` fails, and every
  composite of the identity then `M_ill` (`CompositeExecution` does not depend on the sorts) has two
  occurrences admitting `⋆`, whose guards share it, so no composite is R_c-shaped at `1 → 1 + 1`
  either. So the operational theorems keep their typed per-star domain (`PerStarArrow`).
- *The flat probe tells apart what raw `≃_c` identifies* (`flatProbe_ctxRepeat`): for #502's
  `M_a ≃_c M_b` and the constant `f = inl ⋆`, the flat probe at `⋆` has two classes of complete
  paths for `M_a` and one for `M_b`, as `ContextOK` fails for `M_a` and holds for `M_b`.
- *Equivariance is not literal equality* (`contextSpecialization_rename_ctxFreshVar`), the review
  of #505's P2: along the identity on `1`, `M_y = {[+i(⋆), −o(y)]}` (`ctxFreshVar`) specializes
  to its fresh output `y`; a renaming of its star that moves `y` gives a specialization that is a
  different constellation, though `≃_c` with one relation.

**Source contract.**
- The review of #505, issuecomment-7339543221 (its P2): "the weaker assumptions of the relational
  theorem are justified by admitting-star witnesses, but ill-typed branches can be invisible to
  admission; add a calibration and retain the typed per-star domain for operational adequacy", and
  "don't mistake literal canonical equality for general semantic equality".
- The review of #510 (its P0, and its remark on B1.5: "The duplicate-branch examples M_a and M_b
  are raw EquivC but distinguished by ContextOK under the same constant context").
- The HD4 record, issuecomment-7327782545: HD4b, l. 13 ("at the case-typed input all guards
  statically partner with the point by DualC, independently of unifiability"), HD4c, ll. 19 and 21,
  and HD4e, l. 31.

**What is not claimed.** The flat probe or the cut-level theorem for a candidate that is not typed;
any statement about the second branch's composite star beyond its guard; any fixture beyond these
three. No Gate 0 definition is changed.

**Choices made here.**
- *The ill-typed branch* is ill-typed at the output, its guard being `⋆`, so that it admits nothing
  at `1 → 1 + 1` and yet meets `p`'s output in the cut. Its behaviour in the cut is read at a second
  output sort, `1 + (1 + 1)`, where `M_ill` is typed: the composites do not depend on the sorts, and
  there #503's per-star composition and #510's count apply (`composite_admitsInput_count`).
- *The anchored count is transferred between the two output sorts* (`dualC_arrowLocation_eq`): `D_c`
  at `⊢ A^⊥, B` reads only which sites are case-typed, the two roots for every typed output.
- *The candidates* are `unitGuardSplit`s, one star per output with the guard `⋆`, and a ground split
  with a variable output; #502's `ctxRepeatA`, `ctxRepeatB` and #505's `ctxConstInl` are imported.

**Choice.** `Classical.choice` is used by `contextOK_illTyped` and `flatProbe_ctxRepeat`, through
the composites, the flat probe's relocations and #505's specialization, and by
`contextSpecialization_rename_ctxFreshVar`, through D1-b and the choice of the specializations. The
data, `unitGuardSplit`'s lemmas, the location lemmas, `not_inT_two_inr_inl_unit`, the admission
lemmas and `specializedOutput_ctxFreshVar` use none.

**Ledger** (plan §4). Scope: base. Calibration: `contextOK_illTyped` (G1.comp),
`flatProbe_ctxRepeat`
(G1.rel) and `contextSpecialization_rename_ctxFreshVar` (G1.eqc), with the HD4 record (and HD3's for
`f`); the data `unitGuardSplit`, `ctxIllTyped` (G1.comp), `ctxFreshVar`, `ctxFreshVarCtx` (G1.eqc).
Support: the candidates' stars, rays, shape, support and admission (S0.sequent), their typing
(S0.universe), the case-typed sites (S0.interface), `D_c`'s equality (S0.duality), the anchored
count's transfer (S0.psh), the ill-typed output (S0.sorts) and the fresh specialized output
(S0.pres). Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ContextNaturality` (`isContextSpecialization_rename_eq`,
`contextSpecialization_rename_equivC`, `arrowShape_renameRawConstellation`,
`contextOK_renameRawConstellation_iff`); `CaseTyped.ContextProbe`
(`flatAnchoredClassCount_iff_classCount`, `FlatAnchoredClassCount`); and
`CaseTyped.ContextCompositionCalibration`, for `classCount_eq_length` and
`groundSplit_two_one_perStarArrow`, and through it #502's and #505's fixtures (`ctxRepeatA`,
`ctxRepeatB`, `ctxRepeat_admits`, `ctxConstInl`, `ctxConstInl_arrowRel`, `contextOK_ctxRepeat`).
Through them `CaseTyped.ContextComposition` (`contextComposition`, `composite_admitsInput_count`),
`CaseTyped.ContextSpecialization` (`contextSpecialization`, `exists_isContextSpecialization`),
`CaseTyped.AnchoredProbes` (`anchoredClassCount_iff_classCount`), `CaseTyped.CopyLawExecutions`
(`arrow_guards_apart`), `CaseTyped.Composition` (`caseArrow_idArrow`, `arrowRel_idArrow`) and
`CaseTyped.Realisation` (`groundStar`, `rayTyped_groundStar`, `arrowShape_groundSplit`,
`rayRef_groundSplit`). It is a calibration module: it imports
`CaseTyped.ContextCompositionCalibration`
and, through it, the calibration modules that one imports, none of `TreeCalibration`,
`ErasureCalibration` or `EmptySortCalibration`; no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Candidates with the one guard `⋆` -/

section UnitGuard

/-- **`{[+i(⋆), −o(v)] : v ∈ outs}`** (calibration data; ledger S0.sequent): one star for each
output, every one with the guard `⋆`, so any two of them admit the same input. -/
def unitGuardSplit (outs : List (Term signature)) : RawConstellation signature :=
  RawConstellation.ofList (outs.map (groundStar unitTerm))

variable {outs : List (Term signature)}

/-- **The stars of `unitGuardSplit`** (support; ledger S0.sequent). -/
theorem unitGuardSplit_eq_some {k : Nat} {s : RawStar signature} :
    unitGuardSplit outs k = some s ↔ ∃ v, outs[k]? = some v ∧ s = groundStar unitTerm v := by
  show (outs.map (groundStar unitTerm))[k]? = some s ↔ _
  rw [List.getElem?_map, Option.map_eq_some_iff]
  exact ⟨fun ⟨v, hv, he⟩ => ⟨v, hv, he.symm⟩, fun ⟨v, hv, he⟩ => ⟨v, hv, he.symm⟩⟩

/-- **The rays of `unitGuardSplit`** (support; ledger S0.sequent): `+i(⋆)` at `0` and `−o(v)` at
`1`. -/
theorem rayRef_unitGuardSplit {k p : Nat} {x : Term signature} :
    (unitGuardSplit outs).rayRef k p = some x ↔ ∃ v, outs[k]? = some v ∧
      ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) unitTerm) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v)) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨v, hv, rfl⟩ := unitGuardSplit_eq_some.mp hs
    rw [LocalisedStellar.rayRef_of_some hs] at h
    refine ⟨v, hv, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | n + 2, h =>
        rw [dite_eq_right (show ¬ n + 2 < (groundStar unitTerm v).1 from
          Nat.not_lt.mpr (Nat.le_add_left 2 n))] at h
        cases h
  · rintro ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [LocalisedStellar.rayRef_of_some (unitGuardSplit_eq_some.mpr ⟨v, hv, rfl⟩)]
      rfl
    · rw [LocalisedStellar.rayRef_of_some (unitGuardSplit_eq_some.mpr ⟨v, hv, rfl⟩)]
      rfl

/-- **`unitGuardSplit` has the arrow shape** (support; ledger S0.sequent). -/
theorem arrowShape_unitGuardSplit : ArrowShape (rootSite 0) (rootSite 1) (unitGuardSplit outs) where
  sign h := by
    obtain ⟨v, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_unitGuardSplit.mp h
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨v, hv, -⟩ := unitGuardSplit_eq_some.mp hs
    exact ⟨0, unitTerm, rayRef_unitGuardSplit.mpr ⟨v, hv, .inl ⟨rfl, rfl⟩⟩⟩
  output k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨v, hv, -⟩ := unitGuardSplit_eq_some.mp hs
    exact ⟨1, v, rayRef_unitGuardSplit.mpr ⟨v, hv, .inr ⟨rfl, rfl⟩⟩⟩
  uniq h h' := by
    obtain ⟨v, -, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := rayRef_unitGuardSplit.mp h <;>
      obtain ⟨v', -, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := rayRef_unitGuardSplit.mp h'
    · rfl
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · rfl

/-- **`unitGuardSplit` has finite support** (support; ledger S0.sequent). -/
theorem supportBelow_unitGuardSplit : (unitGuardSplit outs).SupportBelow outs.length := by
  intro k hk
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨v, hv, -⟩ := unitGuardSplit_eq_some.mp hs
  exact (List.getElem?_eq_some_iff.mp hv).1

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {B : CaseSort genSignature.Base}

/-- **`unitGuardSplit` is typed at `1 → B` when its outputs are closed values of `B`** (support;
ledger S0.universe). -/
theorem typed_unitGuardSplit (ha : κ a = some .one) (hb : κ b = some B)
    (h : ∀ v ∈ outs, IsValue genSignature B v) :
    Typed genSignature (arrowLocation κ a b) (unitGuardSplit outs) := by
  intro k s hs
  obtain ⟨v, hv, rfl⟩ := unitGuardSplit_eq_some.mp hs
  exact ⟨fun _ => none, rayTyped_groundStar ha hb .unit
    (InTWith.mono (fun _ _ h => h.elim) (h v (List.mem_of_getElem? hv)))⟩

/-- **A star of `unitGuardSplit` whose output is a closed value of `B` admits `⋆`** (support; ledger
S0.sequent). -/
theorem admitsInput_unitGuardSplit (ha : κ a = some .one) (hb : κ b = some B) {k : Nat}
    {v : Term signature} (hv : outs[k]? = some v) (hvB : IsValue genSignature B v) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) (unitGuardSplit outs) unitTerm k :=
  ⟨groundStar unitTerm v, fun _ => none, ⟨0, Nat.zero_lt_two⟩, unitTerm,
    unitGuardSplit_eq_some.mpr ⟨v, hv, rfl⟩,
    rayTyped_groundStar ha hb .unit (InTWith.mono (fun _ _ h => h.elim) hvB), rfl,
    fun _ => unitTerm, (fun _ _ h => by cases h),
    LocalisedStellar.subst_eq_self_of_ground
      (ground_of_isValue (S := genSignature) (τ := .one) .unit) _⟩

end UnitGuard

/-! ## Reading the arrows' location, and the anchored count through `D_c` -/

section Location

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b b' : Nat}
  {A B B' : CaseSort S.Base}

/-- **The case-typed sites of `⊢ A^⊥, B` are its two roots** (support; ledger S0.interface). -/
theorem isCaseTyped_arrowLocation_iff (ha : κ a = some A) (hb : κ b = some B) {ℓ : StableSite} :
    (arrowLocation κ a b).IsCaseTyped ℓ ↔ ℓ = rootSite 0 ∨ ℓ = rootSite 1 := by
  constructor
  · rintro ⟨τ, hs, -⟩
    exact arrowLocation_sites.mp hs
  · rintro (rfl | rfl)
    · exact (arrowLocation_isCaseTyped ha hb).1
    · exact (arrowLocation_isCaseTyped ha hb).2

/-- **`D_c` at `⊢ A^⊥, B` does not see the sort `B`** (support; ledger S0.duality): it reads a
location through its case-typed sites, which are the two roots for every typed output. -/
theorem dualC_arrowLocation_eq (ha : κ a = some A) (hb : κ b = some B) (hb' : κ b' = some B') :
    DualC (arrowLocation κ a b) = DualC (arrowLocation κ a b') := by
  funext x y
  apply propext
  unfold DualC
  simp only [isCaseTyped_arrowLocation_iff ha hb, isCaseTyped_arrowLocation_iff ha hb']

/-- **The anchored count reads a location through `D_c` alone** (support; ledger S0.psh): two
locations with one typed duality give the same anchored classes. -/
theorem anchoredClassCount_congr_dualC {L L' : Location S} (h : DualC L = DualC L')
    {i : StableSite} {M : RawConstellation signature} {x : Term signature} {n : Nat} :
    AnchoredClassCount L i M x n ↔ AnchoredClassCount L' i M x n := by
  unfold AnchoredClassCount PairDiagram
  rw [h]

end Location

/-! ## An ill-typed branch that admission cannot see (the review of #505, P2) -/

section IllTyped

/-- **`inr (inl ⋆)` is no term of `1 + 1`** (support; ledger S0.sorts): `inl ⋆` is no term of `1`.
-/
theorem not_inT_two_inr_inl_unit {Γ : SortCtx genSignature} :
    ¬ InT genSignature Γ Fixtures.two (inrTerm (inlTerm unitTerm)) := by
  intro h
  rcases InTWith.inv_ctorTerm h with ⟨hf, -⟩ | ⟨hf, -⟩ | ⟨-, a, b, he, hu⟩ | ⟨hf, -⟩ | ⟨c, -⟩
  · exact absurd hf (by decide)
  · exact absurd hf (by decide)
  · injection he with ha hb
    subst hb
    rcases InTWith.inv_ctorTerm hu with ⟨hf, -⟩ | ⟨-, a', b', he', -⟩ | ⟨hf, -⟩ | ⟨hf, -⟩ |
      ⟨c, -⟩
    · exact absurd hf (by decide)
    · cases he'
    · exact absurd hf (by decide)
    · exact absurd hf (by decide)
    · exact nomatch c
  · exact absurd hf (by decide)
  · exact nomatch c

/-- **`M_ill = {[+i(⋆), −o(inl ⋆)], [+i(⋆), −o(inr (inl ⋆))]}`** (calibration data; ledger
G1.comp): two branches with the one guard `⋆`; the second's output is a term of `1 + (1 + 1)` and
no term of `1 + 1`. -/
def ctxIllTyped : RawConstellation signature :=
  unitGuardSplit [inlTerm unitTerm, inrTerm (inlTerm unitTerm)]

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b b' : Nat}

/-- **At `1 → 1 + 1`, the first branch of `M_ill` admits `⋆`, and the second admits nothing**
(support; ledger S0.sequent): no sort context types the second, its output being no term of
`1 + 1` (`not_inT_two_inr_inl_unit`). -/
theorem admitsInput_ctxIllTyped_iff (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (k : Nat) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxIllTyped unitTerm k ↔ k = 0 := by
  constructor
  · rintro ⟨s, Γ, -, -, hs, hΓ, -, -⟩
    obtain ⟨v, hv, rfl⟩ := unitGuardSplit_eq_some.mp hs
    match k, hv with
    | 0, _ => rfl
    | 1, hv =>
        cases hv
        exact absurd (inT_of_rayTyped (arrowLocation_sortAt_output.trans hb)
          (hΓ ⟨1, Nat.one_lt_two⟩)) not_inT_two_inr_inl_unit
    | n + 2, hv => cases hv
  · rintro rfl
    exact admitsInput_unitGuardSplit ha hb rfl (.inl .unit)

/-- **At `1 → 1 + (1 + 1)`, both branches of `M_ill` admit `⋆`** (support; ledger S0.sequent). -/
theorem admitsInput_ctxIllTyped_wide_iff (ha : κ a = some .one)
    (hb' : κ b' = some (.sum .one Fixtures.two)) (k : Nat) :
    AdmitsInput genSignature (arrowLocation κ a b') (rootSite 0) ctxIllTyped unitTerm k ↔
      k = 0 ∨ k = 1 := by
  constructor
  · rintro ⟨s, -, -, -, hs, -⟩
    obtain ⟨v, hv, -⟩ := unitGuardSplit_eq_some.mp hs
    match k, hv with
    | 0, _ => exact .inl rfl
    | 1, _ => exact .inr rfl
    | n + 2, hv => cases hv
  · rintro (rfl | rfl)
    · exact admitsInput_unitGuardSplit ha hb' rfl (.inl .unit)
    · exact admitsInput_unitGuardSplit ha hb' rfl (.inr (.inl .unit))

/-- **At `1 → 1 + 1`, `M_ill` relates `⋆` to `inl ⋆` alone** (support; ledger S0.sequent): the
second branch, untyped there, realises nothing. -/
theorem ctxIllTyped_arrowRel_iff (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    {y z : Term signature} :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxIllTyped y z ↔
      y = unitTerm ∧ z = inlTerm unitTerm := by
  have hgu : Term.Ground (unitTerm : Term signature) :=
    ground_of_isValue (S := genSignature) (τ := .one) .unit
  have hgl : Term.Ground (inlTerm unitTerm : Term signature) :=
    ground_of_isValue (S := genSignature) (τ := Fixtures.two) (.inl .unit)
  constructor
  · rintro ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, -, rfl, rfl⟩
    obtain ⟨v, hv, rfl⟩ := unitGuardSplit_eq_some.mp hs
    have hπ : π = unitTerm := by
      revert hp
      show (if p.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact ((LocalisedStellar.siteRay_inj e).2.2).symm
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    have ht : t = v := by
      revert hq
      show (if q.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
      · intro e
        exact ((LocalisedStellar.siteRay_inj e).2.2).symm
    subst hπ ht
    match k, hv with
    | 0, hv =>
        cases hv
        exact ⟨LocalisedStellar.subst_eq_self_of_ground hgu σ,
          LocalisedStellar.subst_eq_self_of_ground hgl σ⟩
    | 1, hv =>
        cases hv
        exact absurd (inT_of_rayTyped (arrowLocation_sortAt_output.trans hb)
          (hΓ ⟨1, Nat.one_lt_two⟩)) not_inT_two_inr_inl_unit
    | n + 2, hv => cases hv
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, groundStar unitTerm (inlTerm unitTerm), fun _ => none,
      unitGuardSplit_eq_some.mpr ⟨_, rfl, rfl⟩,
      rayTyped_groundStar ha hb .unit (InTWith.mono (V := fun _ _ => False) (fun _ _ h => h.elim)
        (.inl .unit)),
      ⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, unitTerm, inlTerm unitTerm, rfl, rfl,
      fun _ => unitTerm, (fun _ _ h => by cases h), LocalisedStellar.subst_eq_self_of_ground hgu _,
      LocalisedStellar.subst_eq_self_of_ground hgl _⟩

/-- **An ill-typed branch that admission cannot see** (calibration; ledger G1.comp, given S0.*,
S1.wire, L.hMGU; the review of #505, P2: "the weaker assumptions of the relational theorem are
justified by admitting-star witnesses, but ill-typed branches can be invisible to admission; add a
calibration and retain the typed per-star domain for operational adequacy"). Let `κ a = 1`, `κ b = 1
+ 1`, `κ b' = 1 + (1 + 1)`, `p` the identity on `1` and `M = M_ill` (`ctxIllTyped`).
- *At `1 → 1 + 1` the second branch is ill-typed*: `M` is not typed there, though it has the arrow
  shape star by star; so only the first branch admits `⋆`.
- *So `ContextOK p M` holds, and the relational theorem applies*: its hypotheses are the arrow
  shape and `ContextOK`, with no typing of `M`; the specialization is an R_c-shaped member relating
  `⋆` to `inl ⋆` alone (`contextSpecialization`): the ill-typed branch is dropped.
- *The anchored probe sees both branches*: `M ⊎ [−i(⋆)]` has two anchored classes at `1 → 1 + 1`,
  `D_c` linking the point to every guard at the case-typed input, whatever the star's typing. So
  the reading of `ContextOK` by anchored classes needs `M` typed
  (`contextOK_iff_anchoredClassCount`).

- *At `1 → 1 + (1 + 1)` both branches are typed*: `M` is a per-star arrow there, and
  `ContextOK p M` fails.
- *The cut sees both branches*: a composite of `p` then `M` exists under `HMGU`, and every one
  (`CompositeExecution` does not depend on the sorts) has two occurrences admitting `⋆` at
  `1 → 1 + (1 + 1)` (`composite_admitsInput_count`), whose guards share `⋆`; so no composite is
  R_c-shaped at `1 → 1 + 1` either (`arrow_guards_apart`), although `ContextOK p M` holds there.
  The cut-level characterisation (`composite_rcShaped_exhaustive_iff_contextOK`) keeps its typed
  per-star domain (`PerStarArrow`) for this reason. -/
theorem contextOK_illTyped (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hb' : κ b' = some (.sum .one Fixtures.two)) :
    ¬ Typed genSignature (arrowLocation κ a b) ctxIllTyped ∧
      ArrowShape (rootSite 0) (rootSite 1) ctxIllTyped ∧
      (∀ k, AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxIllTyped unitTerm k ↔
        k = 0) ∧
      ContextOK κ a a b Fixtures.idArrow ctxIllTyped ∧
      (∃ Δ w, IsContextSpecialization κ a a b .one Fixtures.idArrow ctxIllTyped Δ w ∧
        RcShaped κ (arrowPlacement a b) (groundSplit (genValues .one) w) ∧
        arrowSequent κ a b (groundSplit (genValues .one) w) ∧
        ∀ γ z, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
            (groundSplit (genValues .one) w) γ z ↔ γ = unitTerm ∧ z = inlTerm unitTerm) ∧
      AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxIllTyped unitTerm 2 ∧
      PerStarArrow κ a b' ctxIllTyped ∧ ¬ ContextOK κ a a b' Fixtures.idArrow ctxIllTyped ∧
      (HMGU → ∃ E, CompositeExecution a Fixtures.idArrow ctxIllTyped E) ∧
      ∀ E, CompositeExecution a Fixtures.idArrow ctxIllTyped E →
        ClassCount (AdmitsInput genSignature (arrowLocation κ a b') (rootSite 0) E unitTerm) Eq 2 ∧
        ¬ RcShaped κ (arrowPlacement a b) E := by
  have hp := caseArrow_idArrow ha
  have hshape : ArrowShape (rootSite 0) (rootSite 1) ctxIllTyped := arrowShape_unitGuardSplit
  have hM' : PerStarArrow κ a b' ctxIllTyped :=
    ⟨⟨_, supportBelow_unitGuardSplit⟩, typed_unitGuardSplit ha hb' fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact .inl .unit
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact .inr (.inl .unit)
        · exact absurd hv List.not_mem_nil, hshape⟩
  have hMne : ∃ j, (ctxIllTyped j).isSome = true := ⟨0, rfl⟩
  have hpy : ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1) Fixtures.idArrow
      unitTerm unitTerm := (arrowRel_idArrow ha).mpr ⟨rfl, .unit⟩
  -- the identity relates `γ` to `⋆` alone, and then `γ = ⋆`
  have hid : ∀ γ y, ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1)
      Fixtures.idArrow γ y → γ = unitTerm ∧ y = unitTerm := fun γ y h => by
    obtain ⟨rfl, hγ⟩ := (arrowRel_idArrow ha).mp h
    exact ⟨eq_unitTerm_of_isValue_one hγ, eq_unitTerm_of_isValue_one hγ⟩
  have hok : ContextOK κ a a b Fixtures.idArrow ctxIllTyped := fun γ y h => by
    obtain ⟨-, rfl⟩ := hid γ y h
    exact ⟨0, (admitsInput_ctxIllTyped_iff ha hb 0).mpr rfl,
      fun k' hk' => (admitsInput_ctxIllTyped_iff ha hb k').mp hk'⟩
  have hnT : ¬ Typed genSignature (arrowLocation κ a b) ctxIllTyped := fun hT => by
    obtain ⟨Γ, hΓ⟩ := hT 1 _ (unitGuardSplit_eq_some.mpr ⟨_, rfl, rfl⟩)
    exact not_inT_two_inr_inl_unit (inT_of_rayTyped (arrowLocation_sortAt_output.trans hb)
      (hΓ ⟨1, Nat.one_lt_two⟩))
  -- the specialization along `p`
  obtain ⟨Δ, w, hw, -, hrc, -, hmem, hrel, -⟩ := contextSpecialization ha ha hb hp hshape hok
  have hrelw : ∀ γ z, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
      (groundSplit (genValues .one) w) γ z ↔ γ = unitTerm ∧ z = inlTerm unitTerm := by
    intro γ z
    rw [hrel γ z]
    constructor
    · rintro ⟨y, hγy, hyz⟩
      exact ⟨(hid γ y hγy).1, ((ctxIllTyped_arrowRel_iff ha hb).mp hyz).2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨unitTerm, hpy, (ctxIllTyped_arrowRel_iff ha hb).mpr ⟨rfl, rfl⟩⟩
  -- the anchored probe at `1 → 1 + (1 + 1)` counts both branches, and so at `1 → 1 + 1`
  have hi' : (arrowLocation κ a b').CaseTypedAt (rootSite 0) .one :=
    ⟨arrowLocation_sites.mpr (.inl rfl), arrowLocation_sortAt_input.trans ha⟩
  have hadm' : ClassCount (AdmitsInput genSignature (arrowLocation κ a b') (rootSite 0)
      ctxIllTyped unitTerm) Eq 2 :=
    classCount_eq_length (ks := [0, 1]) (by decide) fun k => by
      rw [admitsInput_ctxIllTyped_wide_iff ha hb' k]
      simp
  have hcount : AnchoredClassCount (arrowLocation κ a b) (rootSite 0) ctxIllTyped unitTerm 2 :=
    (anchoredClassCount_congr_dualC (dualC_arrowLocation_eq ha hb hb')).mpr
      ((anchoredClassCount_iff_classCount SortOracle.gen rootSite_zero_ne_one hi' hM'.shape
        hM'.typed .unit 2).mpr hadm')
  have hnok' : ¬ ContextOK κ a a b' Fixtures.idArrow ctxIllTyped := fun hok' => by
    obtain ⟨k, -, huniq⟩ := hok' unitTerm unitTerm hpy
    have h0 := huniq 0 ((admitsInput_ctxIllTyped_wide_iff ha hb' 0).mpr (.inl rfl))
    have h1 := huniq 1 ((admitsInput_ctxIllTyped_wide_iff ha hb' 1).mpr (.inr rfl))
    exact absurd (h0.trans h1.symm) (by decide)
  obtain ⟨hex, -⟩ := contextComposition ha ha hb' hp hM' hMne
  refine ⟨hnT, hshape, admitsInput_ctxIllTyped_iff ha hb, hok, ⟨Δ, w, hw, hrc, hmem, hrelw⟩,
    hcount, hM', hnok', hex, fun E hE => ?_⟩
  -- two occurrences admit `⋆`, as two branches admit it at `1 → 1 + (1 + 1)`
  have h2 : ClassCount (AdmitsInput genSignature (arrowLocation κ a b') (rootSite 0) E unitTerm)
      Eq 2 := ((composite_admitsInput_count ha ha hb' hp hM' hMne hE hpy 2).1).mpr hadm'
  refine ⟨h2, fun hErc => ?_⟩
  obtain ⟨rep, hP, hdist, -⟩ := h2
  obtain ⟨s₀, -, p₀, π₀, hs₀, -, hp₀, σ₀, -, hπ₀⟩ := hP 0
  obtain ⟨s₁, -, p₁, π₁, hs₁, -, hp₁, σ₁, -, hπ₁⟩ := hP 1
  have h₀ : E.rayRef (rep 0) p₀.val = some (LocalisedStellar.siteRay true (rootSite 0) π₀) := by
    rw [rayRef_eq_rayAt hs₀, starRayAt_val, hp₀]
  have h₁ : E.rayRef (rep 1) p₁.val = some (LocalisedStellar.siteRay true (rootSite 0) π₁) := by
    rw [rayRef_eq_rayAt hs₁, starRayAt_val, hp₁]
  exact arrow_guards_apart ha hErc (fun h => absurd (hdist 0 1 h) (by decide)) h₀ h₁
    ⟨σ₀, σ₁, hπ₀.trans hπ₁.symm⟩

end IllTyped

/-! ## The flat probe on #502's repeated branches -/

section FlatProbe

variable {κ : Nat → Option (CaseSort genSignature.Base)} {g a b : Nat}
  {ρ₀ ρ₁ : SiteRelocation}

/-- **The flat probe tells apart what raw `≃_c` identifies** (calibration; ledger G1.rel, given
S0.*, S1.wire; HD4c, l. 21, and l. 19: "Use f constant a from HD3: ContextOK(f,M), not
ContextOK(f,M')"; the review of #510, P0 and its B1.5 remark): at `1 → 2 → 1`, for the constant `f =
inl ⋆` (`ctxConstInl`) and `M_a = {a → ⋆, a → ⋆, b → ⋆}`, `M_b = {a → ⋆, b → ⋆, b → ⋆}`
(`ctxRepeatA`, `ctxRepeatB`), which are `≃_c` (#502), the flat probe at the one closed input `⋆` has
two classes of complete paths for `M_a` and one for `M_b`, for any relocations of the composite
(`flatAnchoredClassCount_iff_classCount`): an interaction observation, read on one diagram of `γ`,
`f`, the wire and `M`, that separates them, as `ContextOK` does
(`contextOK_iff_flatAnchoredClassCount`). -/
theorem flatProbe_ctxRepeat (hg : κ g = some .one) (ha : κ a = some Fixtures.two)
    (hb : κ b = some .one) (hρ : CompositeRelocations ρ₀ ρ₁) :
    EquivC (arrowLocation κ a b) ctxRepeatB ctxRepeatA ∧
      FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ ctxConstInl ctxRepeatA unitTerm 2 ∧
      FlatAnchoredClassCount (arrowLocation κ g b) a ρ₀ ρ₁ ctxConstInl ctxRepeatB unitTerm 1 ∧
      ¬ ContextOK κ g a b ctxConstInl ctxRepeatA ∧ ContextOK κ g a b ctxConstInl ctxRepeatB := by
  obtain ⟨hcase, hokB, hnokA, -, -, heq⟩ := contextOK_ctxRepeat hg ha hb
  have hpy : ArrowRel genSignature (arrowLocation κ g a) (rootSite 0) (rootSite 1) ctxConstInl
      unitTerm (inlTerm unitTerm) := (ctxConstInl_arrowRel hg ha _ _).mpr ⟨rfl, rfl⟩
  have hA : PerStarArrow κ a b ctxRepeatA :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inlTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  have hB : PerStarArrow κ a b ctxRepeatB :=
    groundSplit_two_one_perStarArrow ha hb (l := [inlTerm unitTerm, inrTerm unitTerm,
      inrTerm unitTerm]) (by simp)
  refine ⟨heq, (flatAnchoredClassCount_iff_classCount hg ha hb hρ hcase hA hpy 2).mpr ?_,
    (flatAnchoredClassCount_iff_classCount hg ha hb hρ hcase hB hpy 1).mpr ?_, hnokA, hokB⟩
  · exact classCount_eq_length (ks := [0, 1]) (by decide) fun k => by
      rw [(ctxRepeat_admits ha hb k).2.1]
      simp
  · exact classCount_eq_length (ks := [0]) (by decide) fun k => by
      rw [(ctxRepeat_admits ha hb k).1]
      simp

end FlatProbe

/-! ## A renaming moves a fresh variable: equivariance is not literal equality -/

section FreshRename

/-- **`M_y = {[+i(⋆), −o(y)]}`** (calibration data; ledger G1.rel): one star at `1 → 1`, whose
output is the fresh variable `y`, variable `1`. -/
def ctxFreshVar : RawConstellation signature := groundSplit [unitTerm] fun _ => .var 1

/-- **The sort context of `M_y`'s star** (calibration data; ledger G1.rel): `y : 1`. -/
def ctxFreshVarCtx : SortCtx genSignature := fun x => if x = 1 then some .one else none

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **`M_y`'s one star admits `⋆`, and no other index does** (support; ledger S0.sequent). -/
theorem admitsInput_ctxFreshVar_iff (ha : κ a = some .one) (hb : κ b = some .one) (k : Nat) :
    AdmitsInput genSignature (arrowLocation κ a b) (rootSite 0) ctxFreshVar unitTerm k ↔ k = 0 := by
  constructor
  · rintro ⟨s, -, -, -, hs, -⟩
    obtain ⟨c, hc, -⟩ := groundSplit_eq_some.mp hs
    exact Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp hc).1
  · rintro rfl
    refine ⟨groundStar unitTerm (.var 1), ctxFreshVarCtx, ⟨0, Nat.zero_lt_two⟩, unitTerm, rfl,
      rayTyped_groundStar ha hb .unit (.var ⟨rfl, sortInhabited_gen .one⟩), rfl, fun _ => unitTerm,
      (fun x s hx => ?_), LocalisedStellar.subst_eq_self_of_ground
        (ground_of_isValue (S := genSignature) (τ := .one) .unit) _⟩
    unfold ctxFreshVarCtx at hx
    split at hx
    · cases hx
      exact .unit
    · cases hx

/-- **The specialized pattern of `M_y` at `⋆` is `y` itself** (support; ledger S0.pres): the guard
`⋆` has no variable, so `t_{0,⋆}` keeps the fresh output `y`. -/
theorem specializedOutput_ctxFreshVar {y : Term signature} {k : Nat} {Δ : SortCtx genSignature}
    {v : Term signature}
    (h : SpecializedOutput genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) ctxFreshVar
      y k Δ v) : v = .var 1 := by
  obtain ⟨s, -, p, q, π, t, σ, hs, -, hp, hq, -, -, -, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
  have hc' : c = unitTerm := by
    have := List.mem_of_getElem? hc
    simpa using this
  subst hc'
  have hπ : π = unitTerm := by
    revert hp
    show (if p.val = 0 then _ else _) = _ → _
    split
    · intro e
      exact ((LocalisedStellar.siteRay_inj e).2.2).symm
    · intro e
      exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
  have ht : t = .var 1 := by
    revert hq
    show (if q.val = 0 then _ else _) = _ → _
    split
    · intro e
      exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    · intro e
      exact ((LocalisedStellar.siteRay_inj e).2.2).symm
  subst hπ ht
  show (if 1 ∈ (unitTerm : Term signature).varList then σ 1 else .var 1) = .var 1
  refine ite_eq_right fun hm => ?_
  exact Term.ground_iff_forall_not_hasVar.mp
    (ground_of_isValue (S := genSignature) (τ := .one) .unit) 1 (Term.hasVar_of_mem_varList hm)

/-- **Equivariance is not literal equality** (calibration; ledger G1.rel; the review of #505, P2:
"don't mistake literal canonical equality for general semantic equality"). At `1 → 1`, along the
identity, `ContextOK id M_y` holds and specializations exist; for every renaming `ν` of `M_y`'s star
that moves `y`, every specialization of `M_y` carries `−o(y)` and every one of `ν · M_y` carries
`−o(ν(y))` (`isContextSpecialization_rename_eq`), so the two ground splits are different
constellations, though `≃_c` with one relation (`contextSpecialization_rename_equivC`). Such `ν`
exist. By contrast the specialization along `p` is literally the one along any `p' ≃_c p`
(`groundSplit_eq_of_equivC`). -/
theorem contextSpecialization_rename_ctxFreshVar (ha : κ a = some .one) (hb : κ b = some .one) :
    ContextOK κ a a b Fixtures.idArrow ctxFreshVar ∧
      (∃ Δ w, IsContextSpecialization κ a a b .one Fixtures.idArrow ctxFreshVar Δ w) ∧
      (∃ ν : Nat → VariablePermutation, (ν 0).forward 1 ≠ 1) ∧
      ∀ ν : Nat → VariablePermutation, (ν 0).forward 1 ≠ 1 →
        (∃ Δ' w', IsContextSpecialization κ a a b .one Fixtures.idArrow
          (renameRawConstellation ν ctxFreshVar) Δ' w') ∧
        ∀ Δ w Δ' w', IsContextSpecialization κ a a b .one Fixtures.idArrow ctxFreshVar Δ w →
          IsContextSpecialization κ a a b .one Fixtures.idArrow
            (renameRawConstellation ν ctxFreshVar) Δ' w' →
          w unitTerm = .var 1 ∧ w' unitTerm = .var ((ν 0).forward 1) ∧
          groundSplit (genValues .one) w ≠ groundSplit (genValues .one) w' ∧
          EquivC (arrowLocation κ a b) (groundSplit (genValues .one) w')
            (groundSplit (genValues .one) w) := by
  have hp := caseArrow_idArrow ha
  have hM : ArrowShape (rootSite 0) (rootSite 1) ctxFreshVar := arrowShape_groundSplit
  have hpy : ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1) Fixtures.idArrow
      unitTerm unitTerm := (arrowRel_idArrow ha).mpr ⟨rfl, .unit⟩
  have hok : ContextOK κ a a b Fixtures.idArrow ctxFreshVar := fun γ y h => by
    obtain ⟨rfl, hγ⟩ := (arrowRel_idArrow ha).mp h
    rw [eq_unitTerm_of_isValue_one hγ]
    exact ⟨0, (admitsInput_ctxFreshVar_iff ha hb 0).mpr rfl,
      fun k' hk' => (admitsInput_ctxFreshVar_iff ha hb k').mp hk'⟩
  have hu : unitTerm ∈ genValues .one := List.mem_singleton_self _
  refine ⟨hok, exists_isContextSpecialization ha ha hp hM hok, ?_, fun ν hν => ⟨?_, ?_⟩⟩
  · obtain ⟨ν₀, hν₀⟩ := VariablePermutation.exists_extending [(1, 2)] (by simp)
    exact ⟨fun _ => ν₀, by rw [hν₀ (1, 2) (List.mem_singleton_self _)]; decide⟩
  · exact exists_isContextSpecialization ha ha hp (arrowShape_renameRawConstellation ν hM)
      ((contextOK_renameRawConstellation_iff ν).mpr hok)
  · intro Δ w Δ' w' hw hw'
    obtain ⟨y, k, -, hspec⟩ := hw unitTerm hu
    have hw₁ : w unitTerm = .var 1 := specializedOutput_ctxFreshVar hspec
    have hw₂ : w' unitTerm = .var ((ν 0).forward 1) := by
      rw [(isContextSpecialization_rename_eq ν ha ha hb hp hM hok hw hw' unitTerm hu unitTerm 0 hpy
        ((admitsInput_ctxFreshVar_iff ha hb 0).mpr rfl)).2, hw₁]
      rfl
    refine ⟨hw₁, hw₂, fun he => hν ?_,
      (contextSpecialization_rename_equivC ν ha ha hb hp hM hok hw hw').2⟩
    have h0 := congrArg (fun X : RawConstellation signature => X.rayRef 0 1) he
    have e₁ : (groundSplit (genValues .one) w).rayRef 0 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) (w unitTerm)) :=
      rayRef_groundSplit.mpr ⟨unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩
    have e₂ : (groundSplit (genValues .one) w').rayRef 0 1 =
        some (LocalisedStellar.siteRay false (rootSite 1) (w' unitTerm)) :=
      rayRef_groundSplit.mpr ⟨unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩
    rw [e₁, e₂, hw₁, hw₂] at h0
    have h2 := (LocalisedStellar.siteRay_inj (Option.some.inj h0)).2.2
    injection h2 with h3
    exact h3.symm

end FreshRename

end TranscendentalSyntax.MLL.CaseTyped
