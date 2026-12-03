import Experiments.CaseTyped.Composition

/-!
# R_c⁺: a calibration of composition (the review of #496's regression fixtures)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration that the review of #496 asks
for `CaseTyped.Composition`: "Add direct Lean regression fixtures: id_2 followed by the two-guard
eta_2 (two solvable star pairs despite one first star); a functional but literally nondeterminate
singleton-sort fresh output; and a nonfunctional first-factor failure of shaped closure (retain GC's
anti-diagonal/realisable-fibre obstruction as separate)."

**What it proves.** Each case composes two members of the arrows' sequent by execution, and each
claim is for every choice of relocations and every execution that `IsExecution` admits, with an
execution under `HMGU`, so that no case holds by vacuity.
- *`id_2` followed by `η_2`* (`calIdEtaTwo_two_pairs`): `id_2 = [+i(x), −o(x)]` has one star, and
  every composite with `η_2 = [+i(inl ⋆), −o(inl ⋆)] ⊎ [+i(inr ⋆), −o(inr ⋆)]` (`calEtaTwo`) has
  exactly two stars, one for each solvable pair of a star of `id_2` and a star of `η_2`: the output
  `x` meets both guards of `η_2` (`calEtaTwo_two_occurrences`). So a composite's classes are not
  keyed by the first factor's star, as `SiteChain.KeyedBy` asks, and DT's "an output with only
  one-value fresh variables meets at most one guard" is false as worded; disjointness holds in
  VDT's per-input wording (R6).
- *A functional but literally non-determinate first factor* (`calFreshUnit_composite`):
  `[+i(x), −o(y)]` at `1 → 1` (`calFreshOutput`), its output variable `y` fresh, of the one-value
  type `1`, is a member with a functional relation and is not determinate, so not case-defined.
  Composed with `id_1`, every composite is an R_c-shaped member with a functional relation
  (`composite_functionalMembers`), and is not determinate either, so not case-defined: a principal
  solution keeps `y` apart from `x` (`not_caseArrow_calFreshUnit_composite`).
- *A non-functional first factor* (`calFreshTwo_composite`): `[+i(x), −o(y)]` at `1 → 2` relates
  `⋆` to both values of `2`. Composed with `η_2`, a member too, every composite has two distinct
  stars whose guards unify, so it is not R_c-shaped, and not a member (D1-a): the functionality of
  `R_f`, which `composite_execution_shaped` assumes, cannot be dropped. The theorem states at least
  two such stars; exactly two, one for each solvable pair, is `calFreshTwo_two_pairs`, by the
  argument of `calIdEtaTwo_two_pairs` (the review of #497, item 3).

**Source contract.**
- The review of #496 (the three fixtures; GC's anti-diagonal kept separate), and the review of #497,
  item 3 (the exact count of the non-functional fixture's stars).
- VDT's final report, claim 4e, l. 215: "DT's 'an output with only one-value fresh variables meets
  at most one guard' is false as worded: id_2's output x meets both guards of η_2. What holds, per
  closed input, suffices"; repair R6, l. 296.
- DT's final report §1.10, l. 332 (the wording VDT corrects); l. 25 (`[+i(x), −o(v:2)]` at `1 → 2`,
  Study 8's counterexample); TFb's report §1.10, l. 379: "disjointness needs a determinate first
  factor; 26 counterexamples otherwise. The units are ~ps for the single-star identity only; the
  η-split identity is only ≃_c".
- The TFa record 7230024791 (corrected) §2 ("at a one-value codomain, [+i(w), −o(v : 1)] ≃_c const
  ⋆"): a non-determinate star with a one-value fresh output.

**What is not claimed.** GC's anti-diagonal, the realisable-fibre obstruction, stays separate: it
is `Fixtures.fixtureAntiDiagonal`, proved in `CaseTyped.Realisation`, and is not restated here.
Nor TFb's count of counterexamples, the composites' presentations up to `~ps`, or any case beyond
the three the review names.

**Choices made here.**
- *The constellations* are written with `CaseTyped.Realisation`'s `groundSplit`, a list of guards
  and an output for each: `η_2` is the ground split of the identity on `genValues 2`, and
  `[+i(x), −o(y)]` the split of the one guard `x` with output `y`, though `x` is no closed value.
- *The types*: `2 = 1 + 1` (`Fixtures.two`) and `1`, at any atoms `a`, `b` that `κ` sends to them.
- *The composites* are cut at the first factor's output atom, as `CompositeExecution` reads them;
  for `id_2` and `η_2`, and for `[+i(x), −o(y)]` and `id_1`, both factors are at one atom `a`.
- *Non-determinacy of the composite* is shown by principality: a solution of the class's equations
  that sends `x` and `y` to two distinct variables factors through the principal solution, which
  therefore sends them to two distinct variables, and a variant keeps them apart.

**Choice.** Every theorem about a composite uses `Classical.choice`, through the cut union's
relocations and `composite_functionalMembers` (IC6, D1-b): `calEtaTwo_two_occurrences`,
`calIdEtaTwo_two_pairs`, `not_caseArrow_calFreshUnit_composite`, `calFreshUnit_composite`,
`calFreshTwo_composite` and `calFreshTwo_two_pairs`; and so do the two membership facts,
`calEtaTwo_arrowSequent` and `calFreshOutput_arrowSequent`, through IC6. The constellations and
their shape, typing, relation and non-determinacy use none: `genValues_two`, `calEtaTwo`,
`calFreshOutput`, `calFreshCtx`, `calEtaTwo_isSome`, `calEtaTwo_input`, `calEtaTwo_rcShaped`,
`calFreshOutput_rayRef`, `calFreshStar_rayTyped`, `calFreshOutput_rcShaped`,
`calFreshOutput_arrowRel` and `not_caseArrow_calFreshOutput`.

**Ledger** (plan §4). Scope: base. Calibration: the data and the theorems (G1.comp). Support:
`genValues_two` (S0.pres), the stars, guards and rays `calEtaTwo_isSome`, `calEtaTwo_input` and
`calFreshOutput_rayRef` (S0.sequent), and `calFreshStar_rayTyped` (S0.universe). Supplied here:
nothing. Generated here: nothing.

**Imports.** `CaseTyped.Composition`, for the composites (`composite_line`,
`composite_solves_iff`, `composite_outputStar_payloads`, `composite_exists_occurrence`,
`composite_execution_stars`, `composite_exists_execution`, `composite_functionalMembers`,
`compositeChain`, `compositeSorted`, `caseArrow_idArrow`); through it `CaseTyped.Members` (D1-a,
`rcShaped_of_arrowSequent`), `CaseTyped.Realisation` (`groundSplit` and its lemmas),
`CaseTyped.ChainExecutions` (`SiteChain.typed_of_execution`,
`LinkDiagram.exists_eq_subst_solutionAt`),
`CaseTyped.CopyLaw` (`exists_var_of_subst_eq_var`) and `CaseTyped.PointBiorthogonals`
(`genValues`, `eq_unitTerm_of_isValue_one`, `instanceSet_self_of_value`). It is a calibration
module: no proof module imports it, and it imports no other calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The constellations -/

/-- **The values of `2`** (support; ledger S0.pres): `inl ⋆` and `inr ⋆`, in that order. -/
theorem genValues_two : genValues Fixtures.two = [inlTerm unitTerm, inrTerm unitTerm] := rfl

/-- **`η_2 = [+i(inl ⋆), −o(inl ⋆)] ⊎ [+i(inr ⋆), −o(inr ⋆)]`** (calibration; ledger G1.comp; VDT
report l. 215; TFb report l. 379, "the η-split identity"): the identity of `2 = 1 + 1` split on its
two values, DT's ground split of the identity on `V_2` (`groundSplit`, over `genValues`). -/
def calEtaTwo : RawConstellation signature := groundSplit (genValues Fixtures.two) fun c => c

/-- **`[+i(x), −o(y)]`, its output variable fresh** (calibration; ledger G1.comp; DT report l. 25,
"f = [+i(x), −o(v:2)] at 1 → 2"; TFa record 7230024791 (corrected) §2, "[+i(w), −o(v : 1)]"): one
star, written as the split of the one guard `x` with output `y` (`groundSplit`); `y` does not occur
in the input. -/
def calFreshOutput : RawConstellation signature := groundSplit [X] fun _ => Fixtures.varY

/-- **The sort context of `[+i(x), −o(y)]` at `A → B`** (calibration; ledger G1.comp): `x : A`,
`y : B`. -/
def calFreshCtx (A B : CaseSort genSignature.Base) : SortCtx genSignature :=
  fun y => if y = 0 then some A else if y = 1 then some B else none

section Constellations

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base}

/-- **`η_2` has two stars, `0` and `1`** (support; ledger S0.sequent). -/
theorem calEtaTwo_isSome {j : Nat} (h : (calEtaTwo j).isSome = true) : j = 0 ∨ j = 1 := by
  have h' := (occurs_groundSplit (dom := genValues Fixtures.two) (u := fun c => c) (k := j)).mp h
  rw [genValues_two] at h'
  simp only [List.length_cons, List.length_nil] at h'
  omega

/-- **The guards of `η_2`** (support; ledger S0.sequent): the star `j` has the `j`-th value of `2`
as its input payload. -/
theorem calEtaTwo_input {j q : Nat} {u : Term signature}
    (h : calEtaTwo.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u)) :
    (genValues Fixtures.two)[j]? = some u := by
  obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ :=
    (rayRef_groundSplit (dom := genValues Fixtures.two) (u := fun c => c)).mp h
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact hc
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **`η_2` is R_c-shaped** at `2 → 2` (calibration; ledger G1.comp): a ground split of the two
distinct closed values (`rcShaped_groundSplit`). -/
theorem calEtaTwo_rcShaped (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    RcShaped κ (arrowPlacement a b) calEtaTwo :=
  rcShaped_groundSplit (dom := genValues Fixtures.two) (u := fun c => c)
    (Γ := fun _ _ => none) ha hb (by rw [genValues_two]; exact List.cons_ne_nil _ _)
    (genValues_nodup _) fun _ hc =>
      ⟨mem_genValues_iff.mp hc, isValue_iff_inT_none.mp (mem_genValues_iff.mp hc)⟩

/-- **`η_2` is a member of `⊢ 2^⊥, 2`** (calibration; ledger G1.comp): every value of `2` is its own
guard's instance (`arrowRel_groundSplit_iff`), so `η_2` is exhaustive, and IC6 on R_c-shaped arrows
applies. -/
theorem calEtaTwo_arrowSequent (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    arrowSequent κ a b calEtaTwo := by
  have hrc := calEtaTwo_rcShaped ha hb
  refine (arrowSequent_iff_exhaustiveAt ha hb hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hrc)).mpr fun c hc => ⟨c, ?_⟩)
  exact (arrowRel_groundSplit_iff (dom := genValues Fixtures.two) (u := fun c => c)
    (Γ := fun _ _ => none) ha hb fun _ hd =>
      ⟨mem_genValues_iff.mp hd, isValue_iff_inT_none.mp (mem_genValues_iff.mp hd)⟩).mpr
    ⟨mem_genValues_iff.mpr hc, instanceSet_self_of_value hc⟩

/-- **The rays of `[+i(x), −o(y)]`** (support; ledger S0.sequent): its one star, at `0`, has
`+i(x)` at `0` and `−o(y)` at `1`. -/
theorem calFreshOutput_rayRef {k p : Nat} {r : Term signature}
    (h : calFreshOutput.rayRef k p = some r) :
    k = 0 ∧ ((p = 0 ∧ r = LocalisedStellar.siteRay true (rootSite 0) X) ∨
      (p = 1 ∧ r = LocalisedStellar.siteRay false (rootSite 1) Fixtures.varY)) := by
  obtain ⟨c, hc, hr⟩ := (rayRef_groundSplit (dom := [X]) (u := fun _ => Fixtures.varY)).mp h
  match k, hc with
  | 0, hc =>
      obtain rfl : X = c := Option.some.inj hc
      exact ⟨rfl, hr⟩
  | k + 1, hc => simp at hc

/-- **The star of `[+i(x), −o(y)]` is typed** at `A → B` under `x : A`, `y : B` (support;
ledger S0.universe). -/
theorem calFreshStar_rayTyped (ha : κ a = some A) (hb : κ b = some B)
    (j : Fin (groundStar X Fixtures.varY).1) :
    RayTyped genSignature (arrowLocation κ a b) (calFreshCtx A B)
      ((groundStar X Fixtures.varY).2 j) := by
  show RayTyped genSignature _ _ (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, X, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans ha, .var ⟨rfl, sortInhabited_gen A⟩⟩⟩
  · exact .inl ⟨false, rootSite 1, Fixtures.varY, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans hb, .var ⟨rfl, sortInhabited_gen B⟩⟩⟩

/-- **`[+i(x), −o(y)]` is R_c-shaped** at `A → B` (calibration; ledger G1.comp), by the shape
converse `rcShaped_of_arrowShape`: one star of the arrow shape, typed. -/
theorem calFreshOutput_rcShaped (ha : κ a = some A) (hb : κ b = some B) :
    RcShaped κ (arrowPlacement a b) calFreshOutput := by
  refine rcShaped_of_arrowShape ha hb arrowShape_groundSplit (fun k s hs => ?_)
    ⟨_, supportBelow_groundSplit⟩ ⟨0, rfl⟩ fun hne h h' =>
      absurd ((calFreshOutput_rayRef h).1.trans (calFreshOutput_rayRef h').1.symm) hne
  obtain ⟨c, hc, rfl⟩ := (groundSplit_eq_some (dom := [X]) (u := fun _ => Fixtures.varY)).mp hs
  match k, hc with
  | 0, hc =>
      obtain rfl : X = c := Option.some.inj hc
      exact ⟨calFreshCtx A B, calFreshStar_rayTyped ha hb⟩
  | k + 1, hc => simp at hc

/-- **The relation of `[+i(x), −o(y)]` at `A → B` relates every closed value to every one**
(calibration; ledger G1.comp): `x` and `y` take any values of their sorts. -/
theorem calFreshOutput_arrowRel (ha : κ a = some A) (hb : κ b = some B) {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) calFreshOutput x y ↔
      IsValue genSignature A x ∧ IsValue genSignature B y := by
  refine ⟨isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
    (arrowLocation_sortAt_output.trans hb), fun ⟨hx, hy⟩ => ?_⟩
  refine ⟨0, groundStar X Fixtures.varY, calFreshCtx A B, rfl, calFreshStar_rayTyped ha hb,
    ⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, X, Fixtures.varY, rfl, rfl,
    fun z => if z = 0 then x else if z = 1 then y else .var z, fun z s hz => ?_, rfl, rfl⟩
  by_cases h0 : z = 0
  · subst h0
    cases hz
    exact hx
  · by_cases h1 : z = 1
    · subst h1
      cases hz
      exact hy
    · exact absurd hz (by simp [calFreshCtx, h0, h1])

/-- **`[+i(x), −o(y)]` is a member of `⊢ A^⊥, B`** (calibration; ledger G1.comp): exhaustive, every
closed value of `A` being related, so IC6 on R_c-shaped arrows applies. -/
theorem calFreshOutput_arrowSequent (ha : κ a = some A) (hb : κ b = some B) :
    arrowSequent κ a b calFreshOutput := by
  have hrc := calFreshOutput_rcShaped ha hb
  exact (arrowSequent_iff_exhaustiveAt ha hb hrc).mpr
    ((exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hrc)).mpr fun _ hc =>
      ⟨genValue B, (calFreshOutput_arrowRel ha hb).mpr ⟨hc, isValue_genValue B⟩⟩)

/-- **`[+i(x), −o(y)]` is not determinate**, so it is no case-defined arrow (calibration; ledger
G1.comp): its output variable `y`, sorted by the star's context, does not occur in its input `x`. -/
theorem not_caseArrow_calFreshOutput (ha : κ a = some A) (hb : κ b = some B) :
    ¬ CaseArrow κ a b calFreshOutput := by
  rintro ⟨hadm, -⟩
  obtain ⟨p, ℓ, t, hℓ, hp, ht⟩ := hadm.determinate 0 (groundStar X Fixtures.varY) rfl
    (calFreshCtx A B) (calFreshStar_rayTyped ha hb) 1 B ⟨1, Nat.one_lt_two⟩ rfl
    (hasVar_siteRay (show (Term.var 1 : Term signature).HasVar 1 from rfl))
  obtain rfl := inputSite_arrow_iff.mp hℓ
  match p, hp with
  | ⟨0, _⟩, hp =>
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hp
      exact absurd (show (0 : Nat) = 1 from ht) (by decide)
  | ⟨1, _⟩, hp => exact absurd (LocalisedStellar.siteRay_inj hp).1 (by decide)

end Constellations

/-! ## Against `η_2`, a variable output meets both guards -/

section EtaTwo

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A : CaseSort genSignature.Base} {f : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **Against `η_2`, a variable output meets both guards** (calibration; ledger G1.comp; VDT report
l. 215): for an R_c-shaped first factor whose star `0` has a variable as its output payload, every
execution of its composite with `η_2` has two distinct occurrences, both through that star, one
through each star of `η_2` (`composite_exists_occurrence`): the two classes lie in different slots'
stars, so they are not one. -/
theorem calEtaTwo_two_occurrences (hρ : CompositeRelocations ρ₀ ρ₁) (ha : κ a = some A)
    (hb : κ b = some Fixtures.two) (hf : RcShaped κ (arrowPlacement a b) f)
    (hf₀ : (f 0).isSome = true)
    (hout : ∀ q t, f.rayRef 0 q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      ∃ n, t = .var n)
    {E : RawConstellation signature}
    {rep : E.Occurrence → LinkDiagram (compositeUnion b ρ₀ ρ₁ f calEtaTwo) DualD}
    (hcs : ∀ o, (rep o).CorrectSaturated)
    (hcov : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f calEtaTwo) DualD, δ.CorrectSaturated →
      ∃ o, δ.IsoRel (rep o)) :
    ∃ (o₀ o₁ : E.Occurrence) (v₀ w₀ : Fin (rep o₀).graph.vertexCount)
      (v₁ w₁ : Fin (rep o₁).graph.vertexCount),
      (rep o₀).map.vertex v₀ = 4 * 0 ∧ (rep o₀).map.vertex w₀ = 2 * 0 + 1 ∧
      (rep o₁).map.vertex v₁ = 4 * 0 ∧ (rep o₁).map.vertex w₁ = 2 * 1 + 1 ∧ o₀ ≠ o₁ := by
  have hgs := calEtaTwo_rcShaped hb hb (κ := κ)
  have hfne : ∃ k, (f k).isSome = true := ⟨0, hf₀⟩
  have hgne : ∃ j, (calEtaTwo j).isSome = true := ⟨0, rfl⟩
  have hθf : ∀ y q t, f.rayRef 0 q = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      Term.subst (fun _ => y) t = y := fun y q t h => by
    obtain ⟨n, rfl⟩ := hout q t h
    rfl
  have hθg : ∀ j c, (genValues Fixtures.two)[j]? = some c → ∀ q u,
      calEtaTwo.rayRef j q = some (LocalisedStellar.siteRay true (rootSite 0) u) →
      Term.subst (fun z => .var z) u = c := fun j c hc q u h => by
    rw [Term.subst_var]
    have h' := calEtaTwo_input h
    rw [hc] at h'
    exact (Option.some.inj h').symm
  obtain ⟨o₀, v₀, w₀, hv₀, hw₀⟩ := composite_exists_occurrence hρ ha hf hfne hb hgs hgne hcs hcov
    (k := 0) (j := 0) hf₀ rfl (hθf (inlTerm unitTerm)) (hθg 0 _ rfl)
  obtain ⟨o₁, v₁, w₁, hv₁, hw₁⟩ := composite_exists_occurrence hρ ha hf hfne hb hgs hgne hcs hcov
    (k := 0) (j := 1) hf₀ rfl (hθf (inrTerm unitTerm)) (hθg 1 _ rfl)
  refine ⟨o₀, o₁, v₀, w₀, v₁, w₁, hv₀, hw₀, hv₁, hw₁, fun h => ?_⟩
  subst h
  have hww : w₀ = w₁ := (compositeChain hρ ha hf hfne hb hgs hgne).vertex_eq_of_slot (hcs o₀).2
    (show oneCutSlot _ = oneCutSlot _ by rw [hw₀, hw₁, oneCutSlot_second, oneCutSlot_second])
  subst hww
  rw [hw₀] at hw₁
  omega

end EtaTwo

/-! ## The fixtures -/

section Fixtures

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **`id_2` followed by `η_2`: one first star, two solvable pairs** (calibration; ledger G1.comp;
VDT report l. 215, "id_2's output x meets both guards of η_2"; the review of #496, "id_2 followed
by the two-guard eta_2 (two solvable star pairs despite one first star)"): at `2 → 2`, `id_2` has
one star; with principal unifiers its composite with `η_2` has an execution; and every execution has
exactly two stars, one for each solvable pair: `id_2`'s star with each star of `η_2`
(`calEtaTwo_two_occurrences`), and no other (`composite_execution_stars`: an occurrence is fixed by
its two stars). So the classes of a composite are not keyed by the first factor's star. -/
theorem calIdEtaTwo_two_pairs (ha : κ a = some Fixtures.two) :
    (∀ k, (Fixtures.idArrow k).isSome = true ↔ k = 0) ∧
      (HMGU → ∃ E, CompositeExecution a Fixtures.idArrow calEtaTwo E) ∧
      ∀ E, CompositeExecution a Fixtures.idArrow calEtaTwo E →
        ∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁ := by
  have hfs : RcShaped κ (arrowPlacement a a) Fixtures.idArrow := (caseArrow_idArrow ha).1.toRcShaped
  have hgs := calEtaTwo_rcShaped ha ha (κ := κ)
  have hfne : ∃ k, (Fixtures.idArrow k).isSome = true := ⟨0, rfl⟩
  have hgne : ∃ j, (calEtaTwo j).isSome = true := ⟨0, rfl⟩
  refine ⟨fun k => ⟨fun hk => ?_, fun hk => by rw [hk]; rfl⟩, fun hMGU => ?_,
    fun E ⟨σ₀, σ₁, hσ, hE⟩ => ?_⟩
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    exact (idArrow_apply hs).1
  · obtain ⟨E, hE⟩ := composite_exists_execution hMGU compositeRelocations_root ha hfs hfne ha hgs
      hgne
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨o₀, o₁, v₀, w₀, v₁, w₁, hv₀, hw₀, hv₁, hw₁, hne⟩ :=
    calEtaTwo_two_occurrences hσ ha ha hfs rfl (fun q t h => by
      rcases (rayRef_idArrow h).2 with ⟨-, he⟩ | ⟨-, he⟩
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · exact ⟨0, (LocalisedStellar.siteRay_inj he).2.2⟩) hcs hcov
  obtain ⟨per, uniq⟩ := composite_execution_stars hσ ha hfs hfne ha hgs hgne ha hcs hiso hvar
  refine ⟨o₀, o₁, hne, fun o => ?_⟩
  obtain ⟨k, j, sf, sg, v, w, hsf, hsg, hv, hw, -, -⟩ := per o
  obtain ⟨rfl, -⟩ := idArrow_apply hsf
  rcases calEtaTwo_isSome (j := j) (by rw [hsg]; rfl) with rfl | rfl
  · exact .inl (uniq o o₀ 0 0 v w v₀ w₀ hv hw hv₀ hw₀)
  · exact .inr (uniq o o₁ 0 1 v w v₁ w₁ hv hw hv₁ hw₁)

/-- **A composite of `[+i(x), −o(y)]` with `id_1` keeps `y` fresh, so it is no case-defined arrow**
(calibration; ledger G1.comp): in the class of an occurrence, through the one star of each factor,
the output star's input payload is the principal solution's image of `x`, and its output payload
that of `id_1`'s `x`, which the wire equates with `y`. The solution sending `x` to one variable and
`y` to another factors through the principal one (`LinkDiagram.exists_eq_subst_solutionAt`), whose
two images are therefore two distinct variables (`exists_var_of_subst_eq_var`). A variant keeps them
apart, so the star's output variable, sorted by its context, does not occur in its input. -/
theorem not_caseArrow_calFreshUnit_composite (ha : κ a = some .one)
    {E : RawConstellation signature}
    (hE : CompositeExecution a calFreshOutput Fixtures.idArrow E)
    (hEs : RcShaped κ (arrowPlacement a a) E) : ¬ CaseArrow κ a a E := by
  obtain ⟨σ₀, σ₁, hσ, hE⟩ := hE
  rintro ⟨hadm, -⟩
  have hfs := calFreshOutput_rcShaped (κ := κ) ha ha
  have hgs : RcShaped κ (arrowPlacement a a) Fixtures.idArrow := (caseArrow_idArrow ha).1.toRcShaped
  have hfne : ∃ k, (calFreshOutput k).isSome = true := ⟨0, rfl⟩
  have hgne : ∃ j, (Fixtures.idArrow j).isSome = true := ⟨0, rfl⟩
  have hcut₀ : ¬ cutSites (.negAtom a) (2, []) (3, []) (rootSite 0) :=
    not_cutSites_composite (by decide) (by decide)
  have hcut₁ : ¬ cutSites (.negAtom a) (2, []) (3, []) (rootSite 1) :=
    not_cutSites_composite (by decide) (by decide)
  obtain ⟨k₀, hk₀⟩ := exists_occurs_of_rcShaped hEs
  obtain ⟨rep, hcs, -, -, hvar⟩ := id hE
  let o : E.Occurrence := ⟨k₀, hk₀⟩
  obtain ⟨u, π, ρ, hρ⟩ := hvar o
  -- the class: the star of `[+i(x), −o(y)]`, the wire and the star of `id_1`
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line hσ ha hfs hfne ha hgs hgne (hcs o).2
  obtain rfl : k = 0 := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, hc, -⟩ := (groundSplit_eq_some (dom := [X]) (u := fun _ => Fixtures.varY)).mp hs
    match k, hc with
    | 0, _ => rfl
    | k + 1, hc => simp at hc
  obtain rfl : j = 0 := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hj
    exact (idArrow_apply hs).1
  have h10 : v₁ ≠ v₀ := fun h => by
    have := congrArg (rep o).map.vertex h
    rw [hv₀, hv₁] at this
    omega
  have h20 : v₂ ≠ v₀ := fun h => by
    have := congrArg (rep o).map.vertex h
    rw [hv₀, hv₂] at this
    omega
  -- the output star's payloads, under the principal solution
  have hq₁ : Fixtures.idArrow.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) X) := by
    rw [idArrow_eq_listStar, rayRef_ofList_listStar]
    rfl
  obtain ⟨hOin, hOout⟩ := composite_outputStar_payloads hσ ha hfs hfne ha hgs hgne (hcs o) u hcut₀
    hcut₁ hv₀ hv₁ hv₂ hcases
    ((rayRef_groundSplit (dom := [X]) (u := fun _ => Fixtures.varY)).mpr ⟨X, rfl, .inl ⟨rfl, rfl⟩⟩)
    hq₁
  -- a solution sending `x` to the variable `0` and `y` to the variable `1`
  let ξ : Fin (rep o).graph.vertexCount → Nat → Term signature := fun w =>
    if w = v₀ then fun z => if z = 0 then .var 0 else .var 1 else fun _ => .var 1
  have hξ0 : ξ v₀ = fun z => if z = 0 then .var 0 else .var 1 := ite_eq_left rfl
  have hξ1 : ξ v₁ = fun _ => .var 1 := ite_eq_right h10
  have hξ2 : ξ v₂ = fun _ => .var 1 := ite_eq_right h20
  have hξ : (rep o).Solves ξ := by
    refine (composite_solves_iff hσ ha hfs hfne ha hgs hgne (hcs o).2 hv₀ hv₁ hv₂ hcases).mpr
      ⟨fun q t hq => ?_, fun q w hq => ?_⟩
    · rcases (calFreshOutput_rayRef hq).2 with ⟨-, he⟩ | ⟨-, he⟩
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        rw [hξ0, hξ1]
        rfl
    · rcases (rayRef_idArrow hq).2 with ⟨-, he⟩ | ⟨-, he⟩
      · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
        rw [hξ1, hξ2]
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  obtain ⟨μ, hμ⟩ := (rep o).exists_eq_subst_solutionAt u hξ
  have hμ0 := hμ v₀ 0
  have hμ2 := hμ v₂ 0
  rw [hξ0] at hμ0
  rw [hξ2] at hμ2
  obtain ⟨z₀, hz₀, hμz₀⟩ := exists_var_of_subst_eq_var hμ0.symm
  obtain ⟨z₂, hz₂, hμz₂⟩ := exists_var_of_subst_eq_var hμ2.symm
  have hz : z₀ ≠ z₂ := fun h => by
    rw [h, hμz₂] at hμz₀
    cases hμz₀
  -- the execution's star, a variant of the output star
  have hs : E o.val = some (E.starAt o) := (Option.some_get o.property).symm
  obtain ⟨Γ, hΓ⟩ := hEs.typed o.val _ hs
  obtain ⟨po, t, hpo⟩ := (arrowShape_of_rcShaped ha ha hEs).output o.val o.property
  rw [rayRef_eq_rayAt hs] at hpo
  obtain ⟨i, hi, -⟩ := exists_of_starRayAt hpo
  have hOi : ((rep o).outputStar u (cutSites (.negAtom a) (2, []) (3, []))).2 (π.forward i) =
      LocalisedStellar.siteRay false (rootSite 1) (Term.rename ρ.forward t) := by
    rw [← hρ i, hi]
    rfl
  have ht : Term.rename ρ.forward t = .var z₂ := (hOout _ _ hOi).trans hz₂
  have htv : t = .var (ρ.backward z₂) := by
    rw [← Term.rename_backward_forward ρ t, ht]
    rfl
  -- its output variable is sorted, so determinacy puts it in the input payload
  have hΓx : Γ (ρ.backward z₂) = some .one := by
    have hT := hΓ i
    rw [hi, htv] at hT
    exact (InTWith.inv_var (inT_of_rayTyped (arrowLocation_sortAt_output.trans ha) hT)).1
  obtain ⟨p, ℓ, t', hℓ, hp, ht'⟩ := hadm.determinate o.val _ hs Γ hΓ (ρ.backward z₂) .one i hΓx
    (by rw [hi, htv]; exact hasVar_siteRay rfl)
  obtain rfl := inputSite_arrow_iff.mp hℓ
  have hOp : ((rep o).outputStar u (cutSites (.negAtom a) (2, []) (3, []))).2 (π.forward p) =
      LocalisedStellar.siteRay true (rootSite 0) (Term.rename ρ.forward t') := by
    rw [← hρ p, hp]
    rfl
  have ht'' : Term.rename ρ.forward t' = .var z₀ := (hOin _ _ hOp).trans hz₀
  have ht'v : t' = .var (ρ.backward z₀) := by
    rw [← Term.rename_backward_forward ρ t', ht'']
    rfl
  rw [ht'v] at ht'
  have h' : ρ.backward z₀ = ρ.backward z₂ := ht'
  exact hz (by rw [← ρ.rightInv z₀, h', ρ.rightInv])

/-- **A functional, literally non-determinate first factor** (calibration; ledger G1.comp; the
review of #496, "a functional but literally nondeterminate singleton-sort fresh output"; TFa record
7230024791 (corrected) §2): at `1 → 1`, `[+i(x), −o(y)]`, `y` fresh of the one-value type `1`, is a
member with a functional relation and no case-defined arrow. Composed with `id_1`, it has, with
principal unifiers, a composite; and every composite is an R_c-shaped member of `⊢ 1^⊥, 1` with a
functional relation (`composite_functionalMembers`, with D1-a), and no case-defined arrow
(`not_caseArrow_calFreshUnit_composite`): composition stays within the functional members, not
within `M_c^gen`'s literal arrows. -/
theorem calFreshUnit_composite (ha : κ a = some .one) :
    (arrowSequent κ a a calFreshOutput ∧
      (∀ x y y', ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1)
          calFreshOutput x y →
        ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1) calFreshOutput x y' →
          y = y') ∧
      ¬ CaseArrow κ a a calFreshOutput) ∧
    (HMGU → ∃ E, CompositeExecution a calFreshOutput Fixtures.idArrow E) ∧
    ∀ E, CompositeExecution a calFreshOutput Fixtures.idArrow E →
      RcShaped κ (arrowPlacement a a) E ∧ arrowSequent κ a a E ∧
        (∀ x z z', ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1) E x z →
          ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1) E x z' →
            z = z') ∧
        ¬ CaseArrow κ a a E := by
  have hfm := calFreshOutput_arrowSequent (κ := κ) ha ha
  have hffun : ∀ x y y', ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1)
      calFreshOutput x y →
      ArrowRel genSignature (arrowLocation κ a a) (rootSite 0) (rootSite 1) calFreshOutput x y' →
        y = y' := fun x y y' h h' =>
    (eq_unitTerm_of_isValue_one ((calFreshOutput_arrowRel ha ha).mp h).2).trans
      (eq_unitTerm_of_isValue_one ((calFreshOutput_arrowRel ha ha).mp h').2).symm
  have hid := caseArrow_idArrow ha (κ := κ)
  obtain ⟨hex, hmem, -⟩ := composite_functionalMembers ha ha ha hfm hffun hid.2
    (caseArrow_functional ha ha hid).2.2
  refine ⟨⟨hfm, hffun, not_caseArrow_calFreshOutput ha ha⟩, fun hMGU => ?_, fun E hE => ?_⟩
  · obtain ⟨E, hE⟩ := hex hMGU _ _ compositeRelocations_root
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  · obtain ⟨hEm, -, hEfun⟩ := hmem E hE
    have hEs := rcShaped_of_arrowSequent ha ha hEm
    exact ⟨hEs, hEm, hEfun, not_caseArrow_calFreshUnit_composite ha hE hEs⟩

/-- **A non-functional first factor: the composite's guards overlap** (calibration; ledger G1.comp;
the review of #496, "a nonfunctional first-factor failure of shaped closure"; DT report l. 25; TFb
report l. 379): at `1 → 2`, `[+i(x), −o(y)]` relates `⋆` to both values of `2`, so its relation is
not functional, and it is a member, as `η_2` is. With principal unifiers their composite has an
execution; and every composite has two distinct stars, through the two stars of `η_2`
(`calEtaTwo_two_occurrences`), whose guards, terms of `T_1`, unify, each having `⋆` among its
instances. The statement asks for at least two such stars; there are exactly two
(`calFreshTwo_two_pairs`). So no composite is R_c-shaped (`arrow_guards_apart`), and none is a
member (D1-a): `composite_execution_shaped`'s hypothesis that `R_f` be functional cannot be
dropped. -/
theorem calFreshTwo_composite (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    (arrowSequent κ a b calFreshOutput ∧ arrowSequent κ b b calEtaTwo ∧
      ¬ ∀ x y y', ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1)
          calFreshOutput x y →
        ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) calFreshOutput x y' →
          y = y') ∧
    (HMGU → ∃ E, CompositeExecution b calFreshOutput calEtaTwo E) ∧
    ∀ E, CompositeExecution b calFreshOutput calEtaTwo E →
      (∃ k k' p p' π π', k ≠ k' ∧
        E.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        E.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π') ∧
        LocalisedStellar.Unifiable π π') ∧
      ¬ RcShaped κ (arrowPlacement a b) E ∧ ¬ arrowSequent κ a b E := by
  have hfs := calFreshOutput_rcShaped (κ := κ) ha hb
  have hgs := calEtaTwo_rcShaped (κ := κ) hb hb
  have hfne : ∃ k, (calFreshOutput k).isSome = true := ⟨0, rfl⟩
  have hgne : ∃ j, (calEtaTwo j).isSome = true := ⟨0, rfl⟩
  have hl : IsValue genSignature Fixtures.two (inlTerm unitTerm) := .inl .unit
  have hr : IsValue genSignature Fixtures.two (inrTerm unitTerm) := .inr .unit
  have hlr : inlTerm unitTerm ≠ inrTerm unitTerm :=
    ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)
  -- the overlap, in every composite
  have hover : ∀ E, CompositeExecution b calFreshOutput calEtaTwo E →
      ∃ k k' p p' π π', k ≠ k' ∧
        E.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        E.rayRef k' p' = some (LocalisedStellar.siteRay true (rootSite 0) π') ∧
        LocalisedStellar.Unifiable π π' := by
    rintro E ⟨σ₀, σ₁, hσ, hE⟩
    have hcut₀ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 0) :=
      not_cutSites_composite (by decide) (by decide)
    have hcut₁ : ¬ cutSites (.negAtom b) (2, []) (3, []) (rootSite 1) :=
      not_cutSites_composite (by decide) (by decide)
    obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
    obtain ⟨o₀, o₁, -, -, -, -, -, -, -, -, hne⟩ := calEtaTwo_two_occurrences hσ ha hb hfs rfl
      (fun q t h => by
        rcases (calFreshOutput_rayRef h).2 with ⟨-, he⟩ | ⟨-, he⟩
        · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
        · exact ⟨1, (LocalisedStellar.siteRay_inj he).2.2⟩) hcs hcov
    obtain ⟨per, -⟩ := composite_execution_stars hσ ha hfs hfne hb hgs hgne hb hcs hiso hvar
    have hET : Typed genSignature (arrowLocation κ a b) E :=
      (compositeChain hσ ha hfs hfne hb hgs hgne).typed_of_execution
        (compositeSorted hσ ha hfs hfne hb hgs hgne hb hcut₀ hcut₁) SortOracle.gen SortCode.gen
        sortInhabited_gen hE
    -- each of the two stars has a guard, a term of `T_1`, whose closed instances are `⋆`
    have hguard : ∀ o : E.Occurrence, ∃ p π, E.rayRef o.val p =
        some (LocalisedStellar.siteRay true (rootSite 0) π) ∧
        ∀ ζ : Nat → Term signature, ∃ θ, Term.subst θ π = unitTerm := fun o => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hsh, -⟩ := per o
      obtain ⟨p, π, hp⟩ := hsh.input
      have hs : E o.val = some (E.starAt o) := (Option.some_get o.property).symm
      obtain ⟨Γ, hΓ⟩ := hET o.val _ hs
      have hπ : InT genSignature Γ .one π :=
        inT_of_rayTyped (arrowLocation_sortAt_input.trans ha) (hp ▸ hΓ p)
      refine ⟨p.val, π, by rw [rayRef_eq_rayAt hs, starRayAt_val, hp], fun ζ =>
        ⟨SortOracle.gen.sortedGrounding Γ ζ, eq_unitTerm_of_isValue_one
          (isValue_subst_of_closedSorted (SortOracle.gen.closedSorted_sortedGrounding
            (fun _ s _ => sortInhabited_gen s) ζ) hπ)⟩⟩
    obtain ⟨p₀, π₀, hp₀, hπ₀⟩ := hguard o₀
    obtain ⟨p₁, π₁, hp₁, hπ₁⟩ := hguard o₁
    obtain ⟨α, hα⟩ := hπ₀ fun z => .var z
    obtain ⟨β, hβ⟩ := hπ₁ fun z => .var z
    exact ⟨o₀.val, o₁.val, p₀, p₁, π₀, π₁, fun h => hne (Subtype.ext h), hp₀, hp₁,
      ⟨α, β, hα.trans hβ.symm⟩⟩
  refine ⟨⟨calFreshOutput_arrowSequent ha hb, calEtaTwo_arrowSequent hb hb, fun h => hlr
      (h unitTerm _ _ ((calFreshOutput_arrowRel ha hb).mpr ⟨.unit, hl⟩)
        ((calFreshOutput_arrowRel ha hb).mpr ⟨.unit, hr⟩))⟩,
    fun hMGU => ?_, fun E hE => ⟨hover E hE, fun hEs => ?_, fun hEm => ?_⟩⟩
  · obtain ⟨E, hE⟩ := composite_exists_execution hMGU compositeRelocations_root ha hfs hfne hb hgs
      hgne
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  · obtain ⟨k, k', p, p', π, π', hne, hp, hp', hu⟩ := hover E hE
    exact arrow_guards_apart ha hEs hne hp hp' hu
  · obtain ⟨k, k', p, p', π, π', hne, hp, hp', hu⟩ := hover E hE
    exact arrow_guards_apart ha (rcShaped_of_arrowSequent ha hb hEm) hne hp hp' hu

/-- **A non-functional first factor: exactly two stars** (calibration; ledger G1.comp; the review
of #497, item 3: "Either add the exact two-occurrence corollary via the per/uniq argument already
used for calIdEtaTwo_two_pairs, or narrow the wording"): every composite of `[+i(x), −o(y)]` with
`η_2`, at `1 → 2`, has exactly two stars, one for each solvable pair, as `calIdEtaTwo_two_pairs`
counts `id_2`'s: the one star of `[+i(x), −o(y)]` with each star of `η_2`
(`calEtaTwo_two_occurrences`), and no other (`composite_execution_stars`: an occurrence is fixed by
its two stars). `calFreshTwo_composite` states at least two, with unifiable guards; this is the
count. -/
theorem calFreshTwo_two_pairs (ha : κ a = some .one) (hb : κ b = some Fixtures.two) :
    ∀ E, CompositeExecution b calFreshOutput calEtaTwo E →
      ∃ o₀ o₁ : E.Occurrence, o₀ ≠ o₁ ∧ ∀ o, o = o₀ ∨ o = o₁ := by
  rintro E ⟨σ₀, σ₁, hσ, hE⟩
  have hfs := calFreshOutput_rcShaped (κ := κ) ha hb
  have hgs := calEtaTwo_rcShaped (κ := κ) hb hb
  have hfne : ∃ k, (calFreshOutput k).isSome = true := ⟨0, rfl⟩
  have hgne : ∃ j, (calEtaTwo j).isSome = true := ⟨0, rfl⟩
  obtain ⟨rep, hcs, hiso, hcov, hvar⟩ := id hE
  obtain ⟨o₀, o₁, v₀, w₀, v₁, w₁, hv₀, hw₀, hv₁, hw₁, hne⟩ :=
    calEtaTwo_two_occurrences hσ ha hb hfs rfl (fun q t h => by
      rcases (calFreshOutput_rayRef h).2 with ⟨-, he⟩ | ⟨-, he⟩
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · exact ⟨1, (LocalisedStellar.siteRay_inj he).2.2⟩) hcs hcov
  obtain ⟨per, uniq⟩ := composite_execution_stars hσ ha hfs hfne hb hgs hgne hb hcs hiso hvar
  refine ⟨o₀, o₁, hne, fun o => ?_⟩
  obtain ⟨k, j, sf, sg, v, w, hsf, hsg, hv, hw, -, -⟩ := per o
  obtain rfl : k = 0 := by
    obtain ⟨c, hc, -⟩ := groundSplit_eq_some.mp hsf
    match k, hc with
    | 0, _ => rfl
    | k + 1, hc => simp at hc
  rcases calEtaTwo_isSome (j := j) (by rw [hsg]; rfl) with rfl | rfl
  · exact .inl (uniq o o₀ 0 0 v w v₀ w₀ hv hw hv₀ hw₀)
  · exact .inr (uniq o o₁ 0 1 v w v₁ w₁ hv hw hv₁ hw₁)

end Fixtures

/-! ## The two sorting definitions after the signature generalisation

`compositeSortedPerStar` and `compositeSorted` are now instances of their general forms
(`compositeSortedPerStarAt`, `compositeSortedAt`), where they were structure literals
`where sort _ := B; ctx k hk := …`. `SiteChain.Sorted` has one data field, `sort`, and one
proposition-valued field, `ctx`, so two of its values with one `sort` are equal. The examples check
that each definition's `sort` is still `fun _ => B`, by `rfl`: so each is, by definition, the
structure literal it was (the review of #524, item 6: "Add an explicit old-body compatibility
check"). They add no declaration. -/

section SortingCompatibility

example {S : SortSignature} {X : RawConstellation signature} {C : SiteChain X} {L : Location S}
    {Lcut : StableSite → Prop} (s s' : C.Sorted L Lcut) (h : s.sort = s'.sort) : s = s' := by
  cases s; cases s'; cases h; rfl

example {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
    {A B C : CaseSort genSignature.Base} {f g : RawConstellation signature}
    {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : PerStarArrow κ a b f) (hfne : ∃ k, (f k).isSome = true) (hB : κ b = some B)
    (hg : PerStarArrow κ b c g) (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C)
    {Lcut : StableSite → Prop} (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) :
    (compositeSortedPerStar hρ hA hf hfne hB hg hgne hC hcut₀ hcut₁).sort = fun _ => B := rfl

example {κ : Nat → Option (CaseSort genSignature.Base)} {a b c : Nat}
    {A B C : CaseSort genSignature.Base} {f g : RawConstellation signature}
    {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁) (hA : κ a = some A)
    (hf : RcShaped κ (arrowPlacement a b) f) (hfne : ∃ k, (f k).isSome = true)
    (hB : κ b = some B) (hg : RcShaped κ (arrowPlacement b c) g)
    (hgne : ∃ j, (g j).isSome = true) (hC : κ c = some C) {Lcut : StableSite → Prop}
    (hcut₀ : ¬ Lcut (rootSite 0)) (hcut₁ : ¬ Lcut (rootSite 1)) :
    (compositeSorted hρ hA hf hfne hB hg hgne hC hcut₀ hcut₁).sort = fun _ => B := rfl

end SortingCompatibility

end TranscendentalSyntax.MLL.CaseTyped
