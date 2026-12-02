import Experiments.CaseTyped.ProvenanceCalibration
import Experiments.CaseTyped.PerStarCalibration

/-!
# R_c⁺: what an occurrence of a composite counts, a calibration (the review of #503)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module checks the two regressions that the review of #503
asks of the per-star composition of `CaseTyped.Composition` (`composite_perStarArrows`): a solvable
pair with several closed intermediate values, and the review's hand example on pointwise
multiplicity. An occurrence of a composite is a solvable pair of factor stars: not a closed
intermediate value, and not a count that the factors' pointwise multiplicities determine.

**What it proves.** At `1 → 2 → 1`, with `2 = 1 + 1` (`Fixtures.two`), `a = inl ⋆` and `b = inr ⋆`,
for every execution (every `CompositeExecution`), with an execution's existence under `HMGU` a
separate clause, so that nothing holds by vacuity, and counting actual occurrences
(`E.Occurrence`):
- *One solvable pair, two intermediate values, one occurrence*
  (`calFreshCollapseGeneric_intermediateValues`): `f = [+i(x), −o(y)]` at `1 → 2`
  (`calFreshOutput`) and `g_gen = [+i(w), −o(⋆)]` at `2 → 1` (`calCollapseGeneric`) have one
  solvable pair, the star of each; its closed sorted intermediate values, as
  `solvablePair_iff_intermediateValue` reads them, are `a` and `b`; and every composite has exactly
  one occurrence, the one of that pair under `composite_perStarArrows`' bijection.
- *Pointwise multiplicity is not compositional* (`calClosedOutputs_multiplicity`): `f` and
  `f₂ = [+i(⋆), −o(a)] ⊎ [+i(⋆), −o(b)]` (`calClosedOutputs`), the closed instances of `f`'s star as
  two separate stars, relate the same closed pairs, `⋆` to `a` and `⋆` to `b`, each by exactly one
  star: their pointwise multiplicities are identical. `f₂` is a per-star arrow and is not
  R_c-shaped, its two guards being `⋆`. Composed with `g_gen`, every composite of `f` has one
  occurrence and every composite of `f₂` has two, each occurrence relating exactly `⋆` to `⋆`: the
  composites' multiplicities at `(⋆, ⋆)` are one and two.
- *`f₂`'s stars, rays, shape and typing* (`calClosedOutputs_eq_some`, `rayRef_calClosedOutputs`,
  `arrowShape_calClosedOutputs`, `calClosedOutputs_perStarArrow`, `not_rcShaped_calClosedOutputs`).

**Source contract.**
- The review of #503 (a comment on #503): "Prove the closed sorted intermediate-value
  characterization of SolvablePair and test one compatible pair admitting multiple intermediate
  values. Occurrence count is not a count of closed intermediate witnesses"; and "Retain indexed
  provenance, rather than treating pointwise multiplicity as compositional. For example, one
  unconstrained output star 1→2 versus two separate closed output stars have identical pointwise
  multiplicities; composing either with a single unconstrained 2→1 star gives one versus two
  residual occurrences. This hand example is a suggested regression, not a checked result."
- HD3, #58 comment 7327598315: HD3a's compatible key ("∃ x_0,...,x_n of their respective sorts,
  ∀i R_{i,k_i}(x_{i-1},x_i)"); HD3c, "injectivity depends on whether intermediate value sequences
  are separated by key tuples, not solely on whether the total endpoint relation is functional";
  HD3e, "With g_gen the two ground histories map to one residual occurrence".
- HD4, #58 comment 7327782545, HD4e: "each compatible pair occurs once".

**What is not claimed.** Nothing about the composites' membership, `≃_c` class or presentation
beyond their occurrences and the occurrences' relations; no reduced witness records or histories
(HD2, HD3c); nothing on flat chains (HD3a); no higher structure. The multiplicities are compared
pair by pair, by the star indices that relate a pair, not as a function into the numbers.

**Choices made here.**
- *`f`* is `calFreshOutput`, whose guard is the variable `x : 1`, as
  `CaseTyped.ProvenanceCalibration` takes it for HD3e: its output is the review's unconstrained
  one, and `x` has one value, `⋆`.
- *`f₂`* is the list of the stars `[+i(⋆), −o(v)]`, for the values `v` of `2` in `genValues`'
  order, written with `CaseTyped.Realisation`'s `groundStar`. It is no ground split, which has one
  star per guard.
- *Identical pointwise multiplicities* are stated as: at every closed pair, each factor has at most
  one star relating it (`StarJointRel`), and one factor has one exactly when the other does
  (`JointRel`).
- *An occurrence's pair* is `composite_perStarArrows`' bijection with the solvable pairs, which is
  stated for some representative family, as `IsExecution` admits several.

**Choice.** `Classical.choice` is used by the two theorems about composites,
`calFreshCollapseGeneric_intermediateValues` and `calClosedOutputs_multiplicity`, through
`composite_perStarArrows` (the cut union's relocations, `freezeRay`, the executions' generic lemmas
and the choice of each occurrence's pair). `f₂`, its stars, rays, shape and typing, and
`not_rcShaped_calClosedOutputs` use none.

**Ledger** (plan §4). Scope: base. Calibration: `calClosedOutputs` (data, G1.comp);
`calClosedOutputs_perStarArrow` and `not_rcShaped_calClosedOutputs` (G1.comp, given S0.*); and the
two theorems about composites (G1.comp, given S0.*, S1.wire and L.hMGU: each executes a wired cut,
with an existence clause under `HMGU`). Support: `f₂`'s stars, rays and shape (S0.sequent). The
five helpers on the factors' stars and solvable pairs are private. Supplied here: nothing.
Generated here: nothing.

**Imports.** `CaseTyped.ProvenanceCalibration`, for `calCollapseGeneric`
(`calCollapseGeneric_rayRef`, `calCollapseGeneric_rcShaped`, `calCollapseGeneric_arrowRel`) and
`inlTerm_unit_ne_inrTerm_unit`, and through it `CaseTyped.CompositionCalibration`
(`calFreshOutput`, `calFreshOutput_rayRef`, `calFreshOutput_rcShaped`, `calFreshOutput_arrowRel`,
`genValues_two`) and `CaseTyped.Composition` (`composite_perStarArrows`, `SolvablePair`,
`solvablePair_iff_intermediateValue`, `compositeRelocations_root`); and
`CaseTyped.PerStarCalibration`, for the relation of a closed ground star
(`starJointRel_groundStar_iff`). Both are calibration modules, which no proof module imports; no
module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Two closed output stars -/

/-- **`f₂ = [+i(⋆), −o(a)] ⊎ [+i(⋆), −o(b)]` at `1 → 2`, two separate closed output stars**
(calibration; ledger G1.comp; the review of #503: "two separate closed output stars"): the star
`[+i(⋆), −o(v)]` for each value `v` of `2`, in `genValues`' order: the closed instances of
`calFreshOutput`'s star at its guard's one value `⋆`, each its own star. -/
def calClosedOutputs : RawConstellation signature :=
  RawConstellation.ofList ((genValues Fixtures.two).map (groundStar unitTerm))

/-- **The stars of `f₂`** (support; ledger S0.sequent): its star `k` is `[+i(⋆), −o(v)]` for the
`k`-th value `v` of `2`. -/
theorem calClosedOutputs_eq_some {k : Nat} {s : RawStar signature} :
    calClosedOutputs k = some s ↔
      ∃ v, (genValues Fixtures.two)[k]? = some v ∧ s = groundStar unitTerm v := by
  show ((genValues Fixtures.two).map (groundStar unitTerm))[k]? = some s ↔ _
  rw [List.getElem?_map, Option.map_eq_some_iff]
  exact ⟨fun ⟨v, hv, he⟩ => ⟨v, hv, he.symm⟩, fun ⟨v, hv, he⟩ => ⟨v, hv, he.symm⟩⟩

/-- **The rays of `f₂`** (support; ledger S0.sequent): the star of `v` has `+i(⋆)` at `0` and
`−o(v)` at `1`, and no other ray. -/
theorem rayRef_calClosedOutputs {k p : Nat} {x : Term signature} :
    calClosedOutputs.rayRef k p = some x ↔ ∃ v, (genValues Fixtures.two)[k]? = some v ∧
      ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) unitTerm) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) v)) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨v, hv, rfl⟩ := calClosedOutputs_eq_some.mp hs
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
    · rw [LocalisedStellar.rayRef_of_some (calClosedOutputs_eq_some.mpr ⟨v, hv, rfl⟩)]
      rfl
    · rw [LocalisedStellar.rayRef_of_some (calClosedOutputs_eq_some.mpr ⟨v, hv, rfl⟩)]
      rfl

/-- **`f₂` has the arrow shape** (support; ledger S0.sequent): each star holds one `+` ray at the
input and one `−` ray at the output, and nothing else. -/
theorem arrowShape_calClosedOutputs : ArrowShape (rootSite 0) (rootSite 1) calClosedOutputs where
  sign h := by
    obtain ⟨v, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_calClosedOutputs.mp h
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨v, hv, -⟩ := calClosedOutputs_eq_some.mp hs
    exact ⟨0, unitTerm, rayRef_calClosedOutputs.mpr ⟨v, hv, .inl ⟨rfl, rfl⟩⟩⟩
  output k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨v, hv, -⟩ := calClosedOutputs_eq_some.mp hs
    exact ⟨1, v, rayRef_calClosedOutputs.mpr ⟨v, hv, .inr ⟨rfl, rfl⟩⟩⟩
  uniq h h' := by
    obtain ⟨v, -, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := rayRef_calClosedOutputs.mp h <;>
      obtain ⟨v', -, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := rayRef_calClosedOutputs.mp h'
    · rfl
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · rfl

section Factors

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}

/-- **`f₂` is a per-star arrow `1 → 2`** (calibration; ledger G1.comp): two stars, of the arrow
shape, each typed under the empty context, its guard `⋆` a value of `1` and its output a value of
`2`. -/
theorem calClosedOutputs_perStarArrow (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    PerStarArrow κ a b calClosedOutputs := by
  refine ⟨⟨2, fun k hk => ?_⟩, fun k s hs => ?_, arrowShape_calClosedOutputs⟩
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨v, hv, -⟩ := calClosedOutputs_eq_some.mp hs
    have h := (List.getElem?_eq_some_iff.mp hv).1
    rwa [genValues_two] at h
  · obtain ⟨v, hv, rfl⟩ := calClosedOutputs_eq_some.mp hs
    exact ⟨fun _ => none, rayTyped_groundStar ha hb .unit
      (isValue_iff_inT_none.mp (mem_genValues_iff.mp (List.mem_of_getElem? hv)))⟩

/-- **`f₂` is not R_c-shaped** (calibration; ledger G1.comp): its two stars are alternatives of the
input's split, and their guards, both `⋆`, unify, contrary to B10's disjointness
(`arrow_guards_apart`). -/
theorem not_rcShaped_calClosedOutputs (ha : κ a = some .one) :
    ¬ RcShaped κ (arrowPlacement a b) calClosedOutputs := fun hrc =>
  arrow_guards_apart ha hrc (k := 0) (k' := 1) (by decide)
    (rayRef_calClosedOutputs.mpr ⟨inlTerm unitTerm, rfl, .inl ⟨rfl, rfl⟩⟩)
    (rayRef_calClosedOutputs.mpr ⟨inrTerm unitTerm, rfl, .inl ⟨rfl, rfl⟩⟩)
    ⟨fun z => .var z, fun z => .var z, rfl⟩

end Factors

/-! ## One solvable pair, two intermediate values, one occurrence -/

section Composites

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}

/-- **The relation of `f`'s star** (support; private, S0.sequent): the one star `[+i(x), −o(y)]`
of `calFreshOutput` relates the value `⋆` to every value of `2`, its relation being the arrow's. -/
private theorem starJointRel_calFreshOutput (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (x y : Term signature) :
    StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1]
        (groundStar X Fixtures.varY) (pairValues x y) ↔
      x = unitTerm ∧ IsValue genSignature Fixtures.two y := by
  have hsh := (perStarArrow_of_rcShaped ha (calFreshOutput_rcShaped (κ := κ) ha hb)).shape
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := (calFreshOutput_arrowRel ha hb).mp
      ((jointRel_singleton_iff hsh (pairValues x y)).mp ⟨0, _, rfl, h⟩)
    exact ⟨eq_unitTerm_of_isValue_one hx, hy⟩
  · rintro ⟨rfl, hy⟩
    obtain ⟨k, s, hk, h⟩ := (jointRel_singleton_iff hsh (pairValues unitTerm y)).mpr
      ((calFreshOutput_arrowRel ha hb).mpr ⟨.unit, hy⟩)
    obtain ⟨d, hd, rfl⟩ := (groundSplit_eq_some (dom := [X]) (u := fun _ => Fixtures.varY)).mp hk
    obtain rfl : d = X := by
      match k, hd with
      | 0, hd => exact (Option.some.inj hd).symm
      | k + 1, hd => simp at hd
    exact h

/-- **The relation of `g_gen`'s star** (support; private, S0.sequent): the one star
`[+i(w), −o(⋆)]` of `calCollapseGeneric` relates every value of `2` to `⋆`. -/
private theorem starJointRel_calCollapseGeneric (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) (y z : Term signature) :
    StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1]
        (groundStar X unitTerm) (pairValues y z) ↔
      IsValue genSignature Fixtures.two y ∧ z = unitTerm := by
  have hsh := (perStarArrow_of_rcShaped hb (calCollapseGeneric_rcShaped (κ := κ) hb hc)).shape
  constructor
  · intro h
    exact (calCollapseGeneric_arrowRel hb hc).mp
      ((jointRel_singleton_iff hsh (pairValues y z)).mp ⟨0, _, rfl, h⟩)
  · intro hyz
    obtain ⟨k, s, hk, h⟩ := (jointRel_singleton_iff hsh (pairValues y z)).mpr
      ((calCollapseGeneric_arrowRel hb hc).mpr hyz)
    obtain ⟨d, hd, rfl⟩ := (groundSplit_eq_some (dom := [X]) (u := fun _ => unitTerm)).mp hk
    obtain rfl : d = X := by
      match k, hd with
      | 0, hd => exact (Option.some.inj hd).symm
      | k + 1, hd => simp at hd
    exact h

/-- **The solvable pairs of `f` then `g_gen`** (support; private, S0.exec): the one star of
each. -/
private theorem solvablePair_calFreshOutput_calCollapseGeneric {k j : Nat} :
    SolvablePair calFreshOutput calCollapseGeneric k j ↔ k = 0 ∧ j = 0 := by
  constructor
  · rintro ⟨q, t, q', u, hq, hq', -⟩
    exact ⟨(calFreshOutput_rayRef hq).1, (calCollapseGeneric_rayRef hq').1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, Fixtures.varY, 0, X,
      (rayRef_groundSplit (dom := [X]) (u := fun _ => Fixtures.varY)).mpr
        ⟨X, rfl, .inr ⟨rfl, rfl⟩⟩,
      (rayRef_groundSplit (dom := [X]) (u := fun _ => unitTerm)).mpr ⟨X, rfl, .inl ⟨rfl, rfl⟩⟩,
      fun _ => X, fun z => .var z, rfl⟩

/-- **One solvable pair, two closed intermediate values, one occurrence** (calibration; ledger
G1.comp; the review of #503: "test one compatible pair admitting multiple intermediate values.
Occurrence count is not a count of closed intermediate witnesses"; HD3e, #58 comment 7327598315:
"With g_gen the two ground histories map to one residual occurrence"): at `1 → 2 → 1`, with
`f = calFreshOutput = [+i(x), −o(y)]` and `g_gen = calCollapseGeneric = [+i(w), −o(⋆)]`,
- the one star of `f` and the one star of `g_gen` form a solvable pair, and no other pair does;
- its closed sorted intermediate values, the values of `2` that `f`'s star outputs and `g_gen`'s
  star admits (`solvablePair_iff_intermediateValue`), are exactly `a` and `b`, which are distinct;
- with principal unifiers a composite exists (`composite_perStarArrows`);
- and every composite has exactly one occurrence, whose pair, under `composite_perStarArrows`'
  bijection of the occurrences with the solvable pairs, is that pair.
So an occurrence of a composite is a solvable pair of stars, not a closed intermediate value: here
one occurrence carries two. -/
theorem calFreshCollapseGeneric_intermediateValues (ha : κ a = some .one)
    (hb : κ b = some Fixtures.two) (hc : κ c = some .one) :
    (∀ k j, SolvablePair calFreshOutput calCollapseGeneric k j ↔ k = 0 ∧ j = 0) ∧
    (∀ y, (IsValue genSignature Fixtures.two y ∧
        (∃ x, StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1]
          (groundStar X Fixtures.varY) (pairValues x y)) ∧
        ∃ z, StarJointRel genSignature (arrowLocation κ b c) (rootSite 0) [rootSite 1]
          (groundStar X unitTerm) (pairValues y z)) ↔
      y = inlTerm unitTerm ∨ y = inrTerm unitTerm) ∧
    inlTerm unitTerm ≠ inrTerm unitTerm ∧
    (HMGU → ∃ E, CompositeExecution b calFreshOutput calCollapseGeneric E) ∧
    ∀ E, CompositeExecution b calFreshOutput calCollapseGeneric E →
      ∃ (o₀ : E.Occurrence) (pair : E.Occurrence → Nat × Nat), (∀ o, o = o₀) ∧
        (∀ k j, SolvablePair calFreshOutput calCollapseGeneric k j ↔ ∃ o, pair o = (k, j)) ∧
        pair o₀ = (0, 0) := by
  have hf := perStarArrow_of_rcShaped ha (calFreshOutput_rcShaped (κ := κ) ha hb)
  have hg := perStarArrow_of_rcShaped hb (calCollapseGeneric_rcShaped (κ := κ) hb hc)
  obtain ⟨hex, hall⟩ := composite_perStarArrows ha hb hc hf ⟨0, rfl⟩ hg ⟨0, rfl⟩
  refine ⟨fun _ _ => solvablePair_calFreshOutput_calCollapseGeneric, fun y => ⟨?_, ?_⟩,
    inlTerm_unit_ne_inrTerm_unit, fun hMGU => ?_, fun E hE => ?_⟩
  · rintro ⟨hy, -, -⟩
    exact mem_genValues_two.mp (mem_genValues_iff.mpr hy)
  · intro hy'
    have hy : IsValue genSignature Fixtures.two y := by
      rcases hy' with rfl | rfl
      · exact .inl .unit
      · exact .inr .unit
    exact ⟨hy, ⟨unitTerm, (starJointRel_calFreshOutput ha hb _ _).mpr ⟨rfl, hy⟩⟩,
      ⟨unitTerm, (starJointRel_calCollapseGeneric hb hc _ _).mpr ⟨hy, rfl⟩⟩⟩
  · obtain ⟨E, hE⟩ := hex hMGU _ _ compositeRelocations_root
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  obtain ⟨-, -, pair, hinj, hsolv, -⟩ := hall E hE
  obtain ⟨o₀, h₀⟩ := (hsolv 0 0).mp (solvablePair_calFreshOutput_calCollapseGeneric.mpr ⟨rfl, rfl⟩)
  refine ⟨o₀, pair, fun o => hinj o o₀ ?_, hsolv, h₀⟩
  obtain ⟨hk, hj⟩ := solvablePair_calFreshOutput_calCollapseGeneric.mp ((hsolv _ _).mpr ⟨o, rfl⟩)
  rw [h₀]
  exact Prod.ext hk hj

/-! ## Pointwise multiplicity is not compositional -/

/-- **The relation of `f₂`'s star `k`** (support; private, S0.sequent): the star `[+i(⋆), −o(v)]`
relates `⋆` to `v` and nothing else (`starJointRel_groundStar_iff`). -/
private theorem starJointRel_calClosedOutputs (ha : κ a = some .one)
    (hb : κ b = some Fixtures.two) {k : Nat} {s : RawStar signature}
    (hs : calClosedOutputs k = some s) :
    ∃ v, (genValues Fixtures.two)[k]? = some v ∧ ∀ x y,
      (StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
        (pairValues x y) ↔ x = unitTerm ∧ y = v) := by
  obtain ⟨v, hv, rfl⟩ := calClosedOutputs_eq_some.mp hs
  exact ⟨v, hv, starJointRel_groundStar_iff ha hb .unit
    (mem_genValues_iff.mp (List.mem_of_getElem? hv))⟩

/-- **The solvable pairs of `f₂` then `g_gen`** (support; private, S0.exec): each star of `f₂`
with the one star of `g_gen`, whose guard is a variable. -/
private theorem solvablePair_calClosedOutputs_calCollapseGeneric {k j : Nat} :
    SolvablePair calClosedOutputs calCollapseGeneric k j ↔ (k = 0 ∨ k = 1) ∧ j = 0 := by
  constructor
  · rintro ⟨q, t, q', u, hq, hq', -⟩
    obtain ⟨v, hv, -⟩ := rayRef_calClosedOutputs.mp hq
    have hk := (List.getElem?_eq_some_iff.mp hv).1
    rw [genValues_two] at hk
    exact ⟨by simp only [List.length_cons, List.length_nil] at hk; omega,
      (calCollapseGeneric_rayRef hq').1⟩
  · rintro ⟨hk, rfl⟩
    have hv : ∃ v, (genValues Fixtures.two)[k]? = some v := by
      rcases hk with rfl | rfl
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := hv
    exact ⟨1, v, 0, X, rayRef_calClosedOutputs.mpr ⟨v, hv, .inr ⟨rfl, rfl⟩⟩,
      (rayRef_groundSplit (dom := [X]) (u := fun _ => unitTerm)).mpr ⟨X, rfl, .inl ⟨rfl, rfl⟩⟩,
      fun z => .var z, fun _ => v, Term.subst_var v⟩

/-- **Pointwise multiplicity is not compositional** (calibration; ledger G1.comp; the review of
#503: "Retain indexed provenance, rather than treating pointwise multiplicity as compositional. For
example, one unconstrained output star 1→2 versus two separate closed output stars have identical
pointwise multiplicities; composing either with a single unconstrained 2→1 star gives one versus
two residual occurrences"): at `1 → 2 → 1`, with `f = calFreshOutput = [+i(x), −o(y)]`,
`f₂ = calClosedOutputs = [+i(⋆), −o(a)] ⊎ [+i(⋆), −o(b)]` and `g_gen = calCollapseGeneric =
[+i(w), −o(⋆)]`,
- `f`, `f₂` and `g_gen` are per-star arrows, and `f₂` is not R_c-shaped;
- *identical pointwise multiplicities*: at every closed pair `(x, y)`, some star of `f` relates it
  exactly when some star of `f₂` does (`JointRel`), and each of `f` and `f₂` has at most one star
  relating it: both relate `⋆` to `a` and `⋆` to `b`, each by one star;
- with principal unifiers, both composites with `g_gen` exist;
- for every composite `E` of `f` then `g_gen` and every composite `E'` of `f₂` then `g_gen`, `E`
  has exactly one occurrence and `E'` exactly two, one for each solvable pair
  (`composite_perStarArrows`), and every occurrence of either relates exactly `⋆` to `⋆`, the join
  of its pair's star relations.
So the composites' multiplicities at `(⋆, ⋆)` are one and two, although the first factors'
multiplicities agree everywhere and the second factor is the same: the occurrences of a composite
are indexed by its factors' stars, which pointwise multiplicities forget. -/
theorem calClosedOutputs_multiplicity (ha : κ a = some .one) (hb : κ b = some Fixtures.two)
    (hc : κ c = some .one) :
    (PerStarArrow κ a b calFreshOutput ∧ PerStarArrow κ a b calClosedOutputs ∧
      ¬ RcShaped κ (arrowPlacement a b) calClosedOutputs ∧
      PerStarArrow κ b c calCollapseGeneric) ∧
    (∀ x y,
      (JointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] calFreshOutput
          (pairValues x y) ↔
        JointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] calClosedOutputs
          (pairValues x y)) ∧
      (∀ k k' s s', calFreshOutput k = some s → calFreshOutput k' = some s' →
        StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
          (pairValues x y) →
        StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] s'
          (pairValues x y) → k = k') ∧
      ∀ k k' s s', calClosedOutputs k = some s → calClosedOutputs k' = some s' →
        StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] s
          (pairValues x y) →
        StarJointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1] s'
          (pairValues x y) → k = k') ∧
    (HMGU → (∃ E, CompositeExecution b calFreshOutput calCollapseGeneric E) ∧
      ∃ E', CompositeExecution b calClosedOutputs calCollapseGeneric E') ∧
    ∀ E E', CompositeExecution b calFreshOutput calCollapseGeneric E →
      CompositeExecution b calClosedOutputs calCollapseGeneric E' →
      ((∃ o₀ : E.Occurrence, ∀ o, o = o₀) ∧
        ∀ o x z, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
          (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm) ∧
      (∃ o₀ o₁ : E'.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁) ∧
      ∀ o x z, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
        (E'.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm := by
  have hf := perStarArrow_of_rcShaped ha (calFreshOutput_rcShaped (κ := κ) ha hb)
  have hf₂ := calClosedOutputs_perStarArrow (κ := κ) ha hb
  have hg := perStarArrow_of_rcShaped hb (calCollapseGeneric_rcShaped (κ := κ) hb hc)
  have hva : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  -- the stars of `f`: one, `[+i(x), −o(y)]`
  have hfstar : ∀ {k s}, calFreshOutput k = some s → k = 0 ∧ s = groundStar X Fixtures.varY :=
    fun {k s} hk => by
      obtain ⟨d, hd, rfl⟩ := (groundSplit_eq_some (dom := [X]) (u := fun _ => Fixtures.varY)).mp hk
      match k, hd with
      | 0, hd =>
          obtain rfl : d = X := (Option.some.inj hd).symm
          exact ⟨rfl, rfl⟩
      | k + 1, hd => simp at hd
  -- the star of `g_gen`: `[+i(w), −o(⋆)]`
  have hgstar : ∀ {j s}, calCollapseGeneric j = some s → s = groundStar X unitTerm :=
    fun {j s} hj => by
      obtain ⟨d, hd, rfl⟩ := (groundSplit_eq_some (dom := [X]) (u := fun _ => unitTerm)).mp hj
      match j, hd with
      | 0, hd =>
          obtain rfl : d = X := (Option.some.inj hd).symm
          rfl
      | j + 1, hd => simp at hd
  -- the joint relation of `f₂`: `⋆` to the values of `2`
  have hjoint₂ : ∀ x y, JointRel genSignature (arrowLocation κ a b) (rootSite 0) [rootSite 1]
      calClosedOutputs (pairValues x y) ↔ x = unitTerm ∧ IsValue genSignature Fixtures.two y := by
    intro x y
    constructor
    · rintro ⟨k, s, hs, h⟩
      obtain ⟨v, hv, hiff⟩ := starJointRel_calClosedOutputs ha hb hs
      obtain ⟨hx, hy⟩ := (hiff x y).mp h
      rw [hy]
      exact ⟨hx, mem_genValues_iff.mp (List.mem_of_getElem? hv)⟩
    · rintro ⟨rfl, hy⟩
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (mem_genValues_iff.mpr hy)
      have hs : calClosedOutputs k = some (groundStar unitTerm y) :=
        calClosedOutputs_eq_some.mpr ⟨y, hk, rfl⟩
      obtain ⟨v, hv, hiff⟩ := starJointRel_calClosedOutputs ha hb hs
      exact ⟨k, _, hs, (hiff unitTerm y).mpr ⟨rfl, Option.some.inj (hk.symm.trans hv)⟩⟩
  refine ⟨⟨hf, hf₂, not_rcShaped_calClosedOutputs ha, hg⟩, fun x y => ⟨?_, ?_, ?_⟩,
    fun hMGU => ?_, fun E E' hE hE' => ?_⟩
  · -- the same closed pairs
    refine ⟨fun ⟨k, s, hs, h⟩ => ?_, fun h => ?_⟩
    · obtain ⟨-, rfl⟩ := hfstar hs
      exact (hjoint₂ x y).mpr ((starJointRel_calFreshOutput ha hb x y).mp h)
    · exact ⟨0, _, rfl, (starJointRel_calFreshOutput ha hb x y).mpr ((hjoint₂ x y).mp h)⟩
  · -- at most one star of `f`
    intro k k' s s' hs hs' _ _
    rw [(hfstar hs).1, (hfstar hs').1]
  · -- at most one star of `f₂`: the output `y` names it
    intro k k' s s' hs hs' h h'
    obtain ⟨v, hv, hiff⟩ := starJointRel_calClosedOutputs ha hb hs
    obtain ⟨v', hv', hiff'⟩ := starJointRel_calClosedOutputs ha hb hs'
    have e : v = v' := ((hiff x y).mp h).2.symm.trans ((hiff' x y).mp h').2
    rw [← e] at hv'
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hv).1
      (genValues_nodup Fixtures.two)).mp (hv.trans hv'.symm)
  · -- existence
    obtain ⟨hex, -⟩ := composite_perStarArrows ha hb hc hf ⟨0, rfl⟩ hg ⟨0, rfl⟩
    obtain ⟨hex₂, -⟩ := composite_perStarArrows ha hb hc hf₂ ⟨0, rfl⟩ hg ⟨0, rfl⟩
    obtain ⟨E, hE⟩ := hex hMGU _ _ compositeRelocations_root
    obtain ⟨E', hE'⟩ := hex₂ hMGU _ _ compositeRelocations_root
    exact ⟨⟨E, _, _, compositeRelocations_root, hE⟩, ⟨E', _, _, compositeRelocations_root, hE'⟩⟩
  -- every composite of `f`: one occurrence, relating `⋆` to `⋆`
  obtain ⟨-, hall⟩ := composite_perStarArrows ha hb hc hf ⟨0, rfl⟩ hg ⟨0, rfl⟩
  obtain ⟨-, -, pair, hinj, hsolv, hrels⟩ := hall E hE
  obtain ⟨o₀, h₀⟩ := (hsolv 0 0).mp (solvablePair_calFreshOutput_calCollapseGeneric.mpr ⟨rfl, rfl⟩)
  have hone : ∀ o, o = o₀ := fun o => hinj o o₀ (by
    obtain ⟨hk, hj⟩ := solvablePair_calFreshOutput_calCollapseGeneric.mp ((hsolv _ _).mpr ⟨o, rfl⟩)
    rw [h₀]
    exact Prod.ext hk hj)
  have hrelE : ∀ o x z, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0) [rootSite 1]
      (E.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm := fun o x z => by
    obtain ⟨sf, sg, hsf, hsg, h⟩ := hrels o
    obtain ⟨-, rfl⟩ := hfstar hsf
    obtain rfl := hgstar hsg
    rw [h (pairValues x z)]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      exact ⟨((starJointRel_calFreshOutput ha hb _ _).mp hxy).1,
        ((starJointRel_calCollapseGeneric hb hc _ _).mp hyz).2⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨inlTerm unitTerm, (starJointRel_calFreshOutput ha hb _ _).mpr ⟨rfl, hva⟩,
        (starJointRel_calCollapseGeneric hb hc _ _).mpr ⟨hva, rfl⟩⟩
  -- every composite of `f₂`: two occurrences, each relating `⋆` to `⋆`
  obtain ⟨-, hall₂⟩ := composite_perStarArrows ha hb hc hf₂ ⟨0, rfl⟩ hg ⟨0, rfl⟩
  obtain ⟨-, -, pair₂, hinj₂, hsolv₂, hrels₂⟩ := hall₂ E' hE'
  obtain ⟨o₀', h₀'⟩ := (hsolv₂ 0 0).mp
    (solvablePair_calClosedOutputs_calCollapseGeneric.mpr ⟨.inl rfl, rfl⟩)
  obtain ⟨o₁', h₁'⟩ := (hsolv₂ 1 0).mp
    (solvablePair_calClosedOutputs_calCollapseGeneric.mpr ⟨.inr rfl, rfl⟩)
  have hne : o₀' ≠ o₁' := fun h => by
    rw [h, h₁'] at h₀'
    cases h₀'
  have htwo : ∀ o, o = o₀' ∨ o = o₁' := fun o => by
    obtain ⟨hk, hj⟩ :=
      solvablePair_calClosedOutputs_calCollapseGeneric.mp ((hsolv₂ _ _).mpr ⟨o, rfl⟩)
    rcases hk with hk | hk
    · exact .inl (hinj₂ o o₀' (by rw [h₀']; exact Prod.ext hk hj))
    · exact .inr (hinj₂ o o₁' (by rw [h₁']; exact Prod.ext hk hj))
  have hrelE' : ∀ o x z, StarJointRel genSignature (arrowLocation κ a c) (rootSite 0)
      [rootSite 1] (E'.starAt o) (pairValues x z) ↔ x = unitTerm ∧ z = unitTerm := fun o x z => by
    obtain ⟨sf, sg, hsf, hsg, h⟩ := hrels₂ o
    obtain rfl := hgstar hsg
    rw [h (pairValues x z)]
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨v, -, hiff⟩ := starJointRel_calClosedOutputs ha hb hsf
      exact ⟨((hiff x y).mp hxy).1, ((starJointRel_calCollapseGeneric hb hc _ _).mp hyz).2⟩
    · rintro ⟨rfl, rfl⟩
      obtain ⟨v, hv, hiff⟩ := starJointRel_calClosedOutputs ha hb hsf
      exact ⟨v, (hiff unitTerm v).mpr ⟨rfl, rfl⟩, (starJointRel_calCollapseGeneric hb hc _ _).mpr
        ⟨mem_genValues_iff.mp (List.mem_of_getElem? hv), rfl⟩⟩
  exact ⟨⟨⟨o₀, hone⟩, hrelE⟩, ⟨o₀', o₁', hne, htwo⟩, hrelE'⟩

end Composites

end TranscendentalSyntax.MLL.CaseTyped
