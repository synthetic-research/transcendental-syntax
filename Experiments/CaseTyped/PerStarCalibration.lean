import Experiments.CaseTyped.Composition

/-!
# R_c⁺: a calibration of the per-star composition beyond R_c-shape (HD4e)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the regression that the per-star composition of
`CaseTyped.Composition` (`composite_perStarArrows`) asks for, to show that it is not vacuous outside
R_c-shape: a composite whose second factor is a per-star arrow (`PerStarArrow`) but not R_c-shaped.

**What it proves.** At `1 → 2 → 1`, with `2 = 1 + 1` (`Fixtures.two`) and `b = inr ⋆`:
- *The factors*: `f_b = [+i(⋆), −o(b)]`, the constant `b` (`calConstInr`), and
  `M_dup = [+i(b), −o(⋆)] ⊎ [+i(b), −o(⋆)]` (`calDupInr`), two copies of one closed star. Both are
  per-star arrows (`calConstInr_perStarArrow`, `calDupInr_perStarArrow`); `M_dup` is not R_c-shaped,
  its two guards being equal, so unifiable (`not_rcShaped_calDupInr`). So the R_c-shaped composition
  lemmas (`composite_execution_shaped` and the rest) do not apply to it, and none is applied.
- *The solvable pairs* (`solvablePair_calConstInr_calDupInr`): the one star of `f_b` with each star
  of `M_dup`, and no other.
- *The composite* (`calConstInr_calDupInr_composite`): with principal unifiers a composite exists;
  and every composite is a per-star arrow `1 → 1` with exactly two occurrences, each with the
  relation `{(⋆, ⋆)}`, whose guards unify, so it is not R_c-shaped either.
- *A ground star's relation* (`starJointRel_groundStar_iff`): the star `[+i(c), −o(v)]`, for closed
  values `c` and `v`, relates `c` to `v` and nothing else; the per-star join reads both factors'
  stars with it.

**Source contract.** The #58 records, by comment id.
- HD4 (issuecomment-7327782545), HD4e: "Stronger operational cut target: extend #496's per-star
  geometry/grounding/actualisation lemmas from RcShaped factors to merely finite typed per-star
  ArrowShape (plain payloads/pads), with no split disjointness on M. Do not apply existing
  composite_execution_shaped to invalid M. Under HMGU existence by SiteChain keyed by solvable
  pairs. For any such execution p;M, per-output-star joint relation is the existential join of its
  factor-star relations, and each compatible pair occurs once."
- HD4b, its example: "two duplicate closed stars give two input matches but one output value"; and
  HD4f: "The duplicate-star example at b is functionally single-valued but fails ContextOK at b".
  `M_dup` is that duplicate star at `b`, and `f_b` reaches it: so `M_dup` is the invalid `M` of
  HD4e, and the two occurrences are its "residual occurrences whose input admits γ", for `γ = ⋆`.
- HD3 (issuecomment-7327598315), HD3d: the closed-guard arrow `h : 2 → 1` with guards `a` and `b`,
  and the constant `f`; here the guards are equal instead.

**What is not claimed.** HD4c's `ContextOK` and HD4e's specialization, which need the anchored
counts of porter HF3; anything about the composite's membership, exhaustiveness or `≃_c` class; the
composite's presentation beyond its occurrences, relations and guards; any other fixture. The count
is of actual occurrences of every execution, not of shadows or of distinct residual terms: the two
occurrences carry stars that are variants of each other.

**Choices made here.**
- *The constellations* are `CaseTyped.Realisation`'s ground splits: `f_b` of the one guard `⋆` with
  output `b`, `M_dup` of the guard list `[b, b]` with output `⋆`.
- *The types and atoms*: `1` and `2 = 1 + 1` at any atoms `a`, `b` that `κ` sends to them, as in
  `CaseTyped.CompositionCalibration`; the composite is cut at `b` and stands at `1 → 1`.
- *Two occurrences* are found through the bijection of `composite_perStarArrows` with the solvable
  pairs, rather than through the diagram slots directly.

**Choice.** `Classical.choice` is used by `calConstInr_calDupInr_composite`, through
`composite_perStarArrows` (the cut union's relocations, `freezeRay`, the executions' generic
lemmas, and the choice of each occurrence's pair). The constellations, their shape, typing and
solvable pairs, `not_rcShaped_calDupInr` and `starJointRel_groundStar_iff` use none.

**Ledger** (plan §4). Scope: base. Calibration: the two constellations (data) and the theorems
(G1.comp); support: `calDupInr_guard` and `starJointRel_groundStar_iff` (S0.sequent). Supplied here:
nothing. Generated here: nothing.

**Imports.** `CaseTyped.Composition`, for the per-star composition (`composite_perStarArrows`,
`SolvablePair`) and `compositeRelocations_root`; through it `CaseTyped.ArrowPlacement`
(`PerStarArrow`, `arrowLocation_sortAt_input`), `CaseTyped.CopyLawExecutions`
(`arrow_guards_apart`), `CaseTyped.Realisation` (`groundSplit`, `groundStar` and their lemmas),
`CaseTyped.JointRelations` (`StarJointRel`, `pairValues`), `CaseTyped.RelationalInvariance`
(`rayRef_eq_rayAt`, `exists_of_starRayAt`), `CaseTyped.Grounding` (`ground_of_isValue`,
`isValue_subst_of_closedSorted`, the sorted grounding), `CaseTyped.PointBiorthogonals`
(`eq_unitTerm_of_isValue_one`) and `CaseTyped.Sorts` (`isValue_iff_inT_none`, `sortInhabited_gen`).
It is a calibration module: no proof module imports it, and it imports no other calibration module.
`CaseTyped.OccurrenceCalibration`, a calibration module, imports it for
`starJointRel_groundStar_iff`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The factors -/

/-- **`f_b = [+i(⋆), −o(inr ⋆)]`, the constant `b` at `1 → 2`** (calibration; ledger G1.comp; HD3d,
issuecomment-7327598315, the constant `f`): the ground split of the one guard `⋆` with output
`b = inr ⋆` (`groundSplit`). -/
def calConstInr : RawConstellation signature := groundSplit [unitTerm] fun _ => inrTerm unitTerm

/-- **`M_dup = [+i(inr ⋆), −o(⋆)] ⊎ [+i(inr ⋆), −o(⋆)]` at `2 → 1`** (calibration; ledger G1.comp;
HD4b and HD4f, issuecomment-7327782545, "two duplicate closed stars", "The duplicate-star example at
b"): the ground split of the guard list `[b, b]` with output `⋆`, two copies of one closed star. -/
def calDupInr : RawConstellation signature :=
  groundSplit [inrTerm unitTerm, inrTerm unitTerm] fun _ => unitTerm

section Factors

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **`f_b` is a per-star arrow `1 → 2`** (calibration; ledger G1.comp): a ground split has the
arrow shape and finite support, and it is typed, its guard a closed value of `1` and its output one
of `2`. -/
theorem calConstInr_perStarArrow (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    PerStarArrow κ a b calConstInr :=
  ⟨⟨_, supportBelow_groundSplit⟩, typed_groundSplit ha hb (Γ := fun _ _ => none) fun c hc => by
      rw [List.mem_singleton] at hc
      subst hc
      exact ⟨.unit, isValue_iff_inT_none.mp (.inr .unit)⟩,
    arrowShape_groundSplit⟩

/-- **`M_dup` is a per-star arrow `2 → 1`** (calibration; ledger G1.comp): a ground split, typed,
each guard `b` a closed value of `2` and the output a closed value of `1`. -/
theorem calDupInr_perStarArrow (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    PerStarArrow κ b a calDupInr :=
  ⟨⟨_, supportBelow_groundSplit⟩, typed_groundSplit hb ha (Γ := fun _ _ => none) fun c hc => by
      have hc' : c = inrTerm unitTerm := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hc
        exact hc
      subst hc'
      exact ⟨.inr .unit, isValue_iff_inT_none.mp .unit⟩,
    arrowShape_groundSplit⟩

/-- **The guards of `M_dup`** (calibration; ledger G1.comp): its stars `0` and `1` both have the
guard `b = inr ⋆`. -/
theorem calDupInr_guard {j : Nat} (hj : j < 2) :
    calDupInr.rayRef j 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) (inrTerm unitTerm)) := by
  refine rayRef_groundSplit.mpr ⟨inrTerm unitTerm, ?_, .inl ⟨rfl, rfl⟩⟩
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl

/-- **`M_dup` is not R_c-shaped** (calibration; ledger G1.comp; HD4e, "with no split disjointness on
M"): its two stars are alternatives of the input's split, and their guards, both `b`, unify,
contrary to B10's disjointness (`arrow_guards_apart`). -/
theorem not_rcShaped_calDupInr (hb : κ b = some Fixtures.two) :
    ¬ RcShaped κ (arrowPlacement b a) calDupInr := fun hrc =>
  arrow_guards_apart hb hrc (k := 0) (k' := 1) (by decide) (calDupInr_guard (by decide))
    (calDupInr_guard (by decide)) ⟨fun z => .var z, fun z => .var z, rfl⟩

/-- **The solvable pairs of `f_b` then `M_dup`** (calibration; ledger G1.comp): the one star of
`f_b` with each of the two stars of `M_dup`, its output `b` meeting both guards `b`, and no other
pair. -/
theorem solvablePair_calConstInr_calDupInr {k j : Nat} :
    SolvablePair calConstInr calDupInr k j ↔ k = 0 ∧ (j = 0 ∨ j = 1) := by
  constructor
  · rintro ⟨q, t, q', u, hq, hq', -⟩
    have hk : k < 1 := occurs_groundSplit.mp (RawConstellation.isSome_of_rayRef hq)
    have hj : j < 2 := occurs_groundSplit.mp (RawConstellation.isSome_of_rayRef hq')
    refine ⟨?_, ?_⟩
    · match k, hk with
      | 0, _ => rfl
    · match j, hj with
      | 0, _ => exact .inl rfl
      | 1, _ => exact .inr rfl
  · rintro ⟨rfl, hj⟩
    refine ⟨1, inrTerm unitTerm, 0, inrTerm unitTerm,
      rayRef_groundSplit.mpr ⟨unitTerm, rfl, .inr ⟨rfl, rfl⟩⟩,
      calDupInr_guard (hj.elim (fun h => h ▸ Nat.zero_lt_two) (fun h => h ▸ Nat.one_lt_two)),
      fun z => .var z, fun z => .var z, rfl⟩

end Factors

/-! ## The relation of a ground star -/

section GroundStar

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base}

/-- **A ground star relates its guard to its output, and nothing else** (calibration; ledger
G1.comp): the star `[+i(c), −o(v)]`, for closed values `c` of `A` and `v` of `B`, has the sorted
closed instance `(x, y)` exactly when `x = c` and `y = v`, a closed substitution fixing both. -/
theorem starJointRel_groundStar_iff (ha : κ a = some A) (hb : κ b = some B) {c v : Term signature}
    (hc : IsValue genSignature A c) (hv : IsValue genSignature B v) (x y : Term signature) :
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] (groundStar c v)
        (pairValues x y) ↔ x = c ∧ y = v := by
  constructor
  · rintro ⟨Γ, -, σ, -, hin, hout⟩
    have h₀ := hin ⟨0, Nat.zero_lt_two⟩ c rfl
    have h₁ := hout 0 (by decide) ⟨1, Nat.one_lt_two⟩ v rfl
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc)] at h₀
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv)] at h₁
    exact ⟨h₀.symm, h₁.symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun _ => none, rayTyped_groundStar ha hb hc (isValue_iff_inT_none.mp hv),
      fun z => .var z, fun _ _ hz => (by cases hz), fun j π hj => ?_, fun n hn j t hj => ?_⟩
    · revert hj
      show (if j.val = 0 then _ else _) = _ → _
      split
      · intro e
        rw [← (LocalisedStellar.siteRay_inj e).2.2]
        exact LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hc) _
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      revert hj
      show (if j.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
      · intro e
        rw [← (LocalisedStellar.siteRay_inj e).2.2]
        exact LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv) _

end GroundStar

/-! ## The composite -/

section Composite

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **`f_b` then `M_dup`: two occurrences, each relating `⋆` to `⋆`, with unifiable guards**
(calibration; ledger G1.comp; HD4e, issuecomment-7327782545; HD4b and HD4f, the duplicate star at
`b`): at `1 → 2 → 1`,
- `f_b` and `M_dup` are per-star arrows, and `M_dup` is not R_c-shaped;
- with principal unifiers, `f_b` then `M_dup` has a composite;
- every composite `E` is a per-star arrow `1 → 1` (`composite_perStarArrows`) with exactly two
  occurrences, one for each solvable pair (`solvablePair_calConstInr_calDupInr`); each occurrence's
  star relates exactly `⋆` to `⋆`, the join of `f_b`'s star, `⋆ ↦ b`, with `M_dup`'s, `b ↦ ⋆`
  (`starJointRel_groundStar_iff`); and the two occurrences' guards unify, each a term of `T_1`, so
  `E` is not R_c-shaped (`arrow_guards_apart`).
So the per-star composition holds of a cut that the R_c-shaped composition cannot take, and its
residual is not R_c-shaped either: HD4e's raw operational cut outside R_c-shape, with each solvable
pair occurring once. -/
theorem calConstInr_calDupInr_composite (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    (PerStarArrow κ a b calConstInr ∧ PerStarArrow κ b a calDupInr ∧
      ¬ RcShaped κ (arrowPlacement b a) calDupInr) ∧
    (HMGU → ∃ E, CompositeExecution b calConstInr calDupInr E) ∧
    ∀ E, CompositeExecution b calConstInr calDupInr E →
      PerStarArrow κ a a E ∧
      (∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁) ∧
      (∀ o x z, StarJointRel genSignature (arrowLocation κ a a) (rootSite 0) [rootSite 1]
          (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm) ∧
      (∃ k k' p p' π π', k ≠ k' ∧
        E.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        E.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π') ∧
        LocalisedStellar.Unifiable π π') ∧
      ¬ RcShaped κ (arrowPlacement a a) E := by
  have hf := calConstInr_perStarArrow ha hb
  have hg := calDupInr_perStarArrow ha hb
  have hfne : ∃ k, (calConstInr k).isSome = true := ⟨0, rfl⟩
  have hgne : ∃ j, (calDupInr j).isSome = true := ⟨0, rfl⟩
  obtain ⟨hex, hall⟩ := composite_perStarArrows ha hb ha hf hfne hg hgne
  refine ⟨⟨hf, hg, not_rcShaped_calDupInr hb⟩, fun hMGU => ?_, fun E hE => ?_⟩
  · obtain ⟨E, hE⟩ := hex hMGU _ _ compositeRelocations_root
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  obtain ⟨hEp, -, pair, hinj, hsolv, hrels⟩ := hall E hE
  -- the two occurrences, one for each solvable pair
  obtain ⟨o₀, h₀⟩ := (hsolv 0 0).mp (solvablePair_calConstInr_calDupInr.mpr ⟨rfl, .inl rfl⟩)
  obtain ⟨o₁, h₁⟩ := (hsolv 0 1).mp (solvablePair_calConstInr_calDupInr.mpr ⟨rfl, .inr rfl⟩)
  have hne : o₀ ≠ o₁ := fun h => by
    rw [h, h₁] at h₀
    cases h₀
  have htwo : ∀ o, o = o₀ ∨ o = o₁ := fun o => by
    obtain ⟨hk, hj⟩ := solvablePair_calConstInr_calDupInr.mp ((hsolv _ _).mpr ⟨o, rfl⟩)
    rcases hj with hj | hj
    · exact .inl (hinj o o₀ (by rw [h₀]; exact Prod.ext hk hj))
    · exact .inr (hinj o o₁ (by rw [h₁]; exact Prod.ext hk hj))
  -- each occurrence relates `⋆` to `⋆`
  have hrel : ∀ o x z, StarJointRel genSignature (arrowLocation κ a a) (rootSite 0) [rootSite 1]
      (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm := fun o x z => by
    obtain ⟨sf, sg, hsf, hsg, h⟩ := hrels o
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hsf
    obtain ⟨c', hc', rfl⟩ := groundSplit_eq_some.mp hsg
    have hcu : c = unitTerm := by
      have := List.mem_of_getElem? hc
      simpa using this
    have hcb : c' = inrTerm unitTerm := by
      have := List.mem_of_getElem? hc'
      simpa using this
    subst hcu hcb
    rw [h (pairValues x z)]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨hx, -⟩ := (starJointRel_groundStar_iff ha hb .unit (.inr .unit) _ _).mp hxy
      obtain ⟨-, hz⟩ := (starJointRel_groundStar_iff hb ha (.inr .unit) .unit _ _).mp hyz
      exact ⟨hx, hz⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨inrTerm unitTerm,
        (starJointRel_groundStar_iff ha hb .unit (.inr .unit) _ _).mpr ⟨rfl, rfl⟩,
        (starJointRel_groundStar_iff hb ha (.inr .unit) .unit _ _).mpr ⟨rfl, rfl⟩⟩
  -- each occurrence's guard is a term of `T_1`, whose closed instances are `⋆`
  have hguard : ∀ o : E.Occurrence, ∃ p π, E.rayRef o.val p =
      some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
      ∀ ζ : Nat → Term signature, ∃ θ, Term.subst θ π = unitTerm := fun o => by
    obtain ⟨p, π, hp⟩ := hEp.shape.input o.val o.property
    have hs : E o.val = some (E.starAt o) := (Option.some_get o.property).symm
    obtain ⟨Γ, hΓ⟩ := hEp.typed o.val _ hs
    rw [rayRef_eq_rayAt hs] at hp
    obtain ⟨i, hi, -⟩ := exists_of_starRayAt hp
    have hπ : InT genSignature Γ .one π :=
      inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hi ▸ hΓ i)
    refine ⟨p, π, by rw [rayRef_eq_rayAt hs]; exact hp, fun ζ =>
      ⟨SortOracle.gen.sortedGrounding Γ ζ, eq_unitTerm_of_isValue_one
        (isValue_subst_of_closedSorted (SortOracle.gen.closedSorted_sortedGrounding
          (fun _ s _ => sortInhabited_gen s) ζ) hπ)⟩⟩
  obtain ⟨p₀, π₀, hp₀, hπ₀⟩ := hguard o₀
  obtain ⟨p₁, π₁, hp₁, hπ₁⟩ := hguard o₁
  obtain ⟨α, hα⟩ := hπ₀ fun z => .var z
  obtain ⟨β, hβ⟩ := hπ₁ fun z => .var z
  have hover : ∃ k k' p p' π π', k ≠ k' ∧
      E.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
      E.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π') ∧
      LocalisedStellar.Unifiable π π' :=
    ⟨o₀.val, o₁.val, p₀, p₁, π₀, π₁, fun h => hne (Subtype.ext h), hp₀, hp₁,
      ⟨α, β, hα.trans hβ.symm⟩⟩
  refine ⟨hEp, ⟨o₀, o₁, hne, htwo⟩, hrel, hover, fun hEs => ?_⟩
  obtain ⟨k, k', p, p', π, π', hkk, hp, hp', hu⟩ := hover
  exact arrow_guards_apart ha hEs hkk hp hp' hu

end Composite

end TranscendentalSyntax.MLL.CaseTyped
