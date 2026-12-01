import Experiments.CaseTyped.ArrowRelations
import Experiments.CaseTyped.PointBiorthogonals

/-!
# R_c⁺: the realisation of the nonempty partial maps `V_A ⇀ Real⁺(B)` (D1-c, its second half)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is D1-c's second half, as the review of #488 sets
it (§3, "P2 / next-target correction"): it proves the target `partialMapsRealised` of
`CaseTyped.Targets`, that every nonempty partial map from `V_A` to DT's `Real⁺(B)` is the relation
`R_f` of a non-empty R_c-shaped candidate `f`.

**What it proves.**
- *The relation of a non-empty candidate is nonempty* (`exists_arrowRel_of_rcShaped`; the review of
  #488, §3: "Choose its typing context and the assignment of genValue at every assigned sort; its
  two payloads produce an ArrowRel pair. Therefore its relation is nonempty"): so the empty partial
  map is the relation of no non-empty R_c-shaped candidate, and the target asks a nonempty domain.
- *DT's ground split* (`groundSplit dom u`, its stars `groundStar`; DT report §1.5, l. 222,
  "realised by ground splits with t_c chosen so that ⟦t_c⟧ = φ(c)"): one star `[+i(c), −o(u c)]`
  for each `c` of the list `dom`. It has the arrow shape (`arrowShape_groundSplit`), it is typed
  when each `c` is a closed value of `A` and each `u c` a term of `T_B` (`typed_groundSplit`), and
  its guards, distinct closed values, do not unify; so it is R_c-shaped (`rcShaped_groundSplit`) by
  the shape converse `rcShaped_of_arrowShape` of `CaseTyped.ArrowPlacement`.
- *Its relation is the partial map* (`arrowRel_groundSplit_iff`): it relates `x` to `y` exactly
  when `x ∈ dom` and `y ∈ ⟦u x⟧`. Forwards, a pair of the relation is a star's closed guard `c` and
  an instance of `u c` under some context typing the star, a closed value of `B` that unifies with
  `u c`; typed unifiability (`instanceSet_of_unifiable`) supplies the context-independent transfer
  of instances, so it is an instance of `u c` under `Γ c` too. Backwards, an instance of `u x` under
  `Γ x` is one of the star of `x`. Hence `partialMapsRealised_holds`.
- *The correspondence* (`candidateClasses_correspond`; DT report §0, l. 46, and §1.5, ll. 221–222):
  with D1-b (`equivC_iff_arrowRel`) and D1-c's first half (`exists_instanceSet_fibre`,
  `exhaustiveAt_iff_arrowRel`), `f ↦ R_f` induces a bijection from the `≃_c`-classes of non-empty
  R_c-shaped candidates onto the nonempty partial maps `V_A ⇀ Real⁺(B)`, given by their graphs
  (`RealPlusPartialMap`), and from the classes of the exhaustive ones onto the total maps. Its
  parts: `R_f` is such a map (`realPlusPartialMap_arrowRel`), and every nonempty such map is some
  `R_f` (`exists_rcShaped_of_realPlusPartialMap`, which presents the graph as a list, a sublist of
  `genValues A`, and applies the ground split).
- *The calibration* (`Fixtures.fixtureAntiDiagonal_holds`, the fixture
  `Fixtures.fixtureAntiDiagonal` of `CaseTyped.Targets`; DT report §1.5, l. 225; the review of #488,
  §3, "a useful calibration"):
  the anti-diagonal `{pair(inl ⋆, inr ⋆), pair(inr ⋆, inl ⋆)}` of `2 × 2` is the instance set of
  no term of `T_{2×2}`, so `Real⁺(B)` is smaller than the nonempty sets of closed values of `B`.

**Source contract.**
- DT's final report: l. 16 (`Real⁺(B) = {⟦t⟧ : t ∈ T_B}`), ll. 14–15 (`Graph(f)`, `R_f`), §0,
  ll. 41–53 (D1; l. 46: "Member classes correspond to total maps V_A → Real⁺(B), and candidate
  classes to partial maps"), and §1.5, ll. 193–233 (D1-b), Corollary D1-c at ll. 221–225.
- VDT's final report, claim 3, ll. 152–182 (D1-b and D1-c re-derived; l. 174, the realisable sets
  at `3` and `2 × 2`: "Real⁺(2×2) has 10 of the 15 nonempty subsets").
- The DT/GC record 7236434619 §1 ("Member classes are the total maps from V_A to the realisable
  instance sets of B, which can be fewer than all nonempty subsets"), and the VDT record 7238091634
  §1.
- The review of #488, §3 ("P2 / next-target correction"), and the plan, §3, "The reviews of #488 and
  #489".

**What is not claimed.**
- That the candidates' classes are the hom-sets of `M_c^gen`, fullness, or composition (the review
  of #488, §3): which constellations are the members of `⊢ A^⊥, B` is D1-a, and IC6 is stated on
  `RcAdmissible`, Gate 0's `memberIffExhaustive`, as the review of #488 found it. #492 has since
  extended IC6 to R_c-shaped arrows (`arrowSequent_iff_exhaustiveAt`, in
  `CaseTyped.DeterminacyCriterion`, which this module does not import). So the results here are
  about candidate classes, not about the arrows. With D1-a, the classes of the members correspond
  to the total maps: `memberClasses_correspond`, in `CaseTyped.Members`, which imports this module.
- The empty partial map: it is realised by no candidate of this domain
  (`exists_arrowRel_of_rcShaped`); no empty arrow is added, and `RcShaped` is not weakened.
- Anything beyond the generated types, the target's scope: the realisation reads `genValue`.
- DT's second calibration case, `{x̂, ẑ}` at `3` (DT report l. 224), and VDT's counts of the
  realisable sets (10 of the 15 nonempty subsets at `2 × 2`, 5 of the 7 at `3`): computed evidence,
  not stated here.

**Choices made here.**
- *The ground split's stars are `binaryStar`s*, `[+i(c), −o(u c)]` with no pad, at the arrows'
  input `(0, [])` and output `(1, [])`, one for each element of `dom`, in its order
  (`RawConstellation.ofList`).
- *Its sort contexts*: the star of `c` is typed by `Γ c`, the context of the partial map's
  presentation; the guard `c`, closed, needs none.
- *A partial map is given by its graph* in the correspondence (`RealPlusPartialMap`): the inputs it
  relates are its domain, and the outputs related to one of them its value there, an instance set
  of a term of `T_B`. `Real⁺(B)` has nonempty sets only, so the graph determines the map. The
  target `partialMapsRealised` takes a presentation instead (a list of inputs, a term and a context
  at each), which a proof can read without choice.

**Choice.** `exists_rcShaped_of_realPlusPartialMap` uses `Classical.choice`: it chooses the graph's
domain and a term for each of its values. `candidateClasses_correspond` uses it too, through that
theorem and D1-b's `equivC_iff_arrowRel`. Every other declaration here rests on `propext` and
`Quot.sound` alone: the nonempty relation, the ground split with its shape and typing, its
relation, `partialMapsRealised_holds`, `realPlusPartialMap_arrowRel` and
`Fixtures.fixtureAntiDiagonal_holds`.

**Ledger** (plan §4). Scope: base. Generated here: `exists_arrowRel_of_rcShaped`,
`arrowRel_groundSplit_iff`, `partialMapsRealised_holds`, `realPlusPartialMap_arrowRel`,
`exists_rcShaped_of_realPlusPartialMap` and `candidateClasses_correspond` (G1.rel, given S0.*).
Support: the ground split and its shape (S0.sequent) and typing (S0.universe), and
`RealPlusPartialMap` (G1.rel). Calibration: `Fixtures.fixtureAntiDiagonal_holds` (G1.rel, proved).
Supplied here: nothing.

**Imports.** `CaseTyped.ArrowRelations`, for D1-b (`equivC_iff_arrowRel`), D1-c's first half
(`exists_instanceSet_fibre`, `exhaustiveAt_iff_arrowRel`), the relation's ground instances
(`exists_starGround_of_closedSorted`, `arrowRel_of_starGround`) and its values
(`isValue_of_arrowRel`); through it `CaseTyped.ArrowPlacement` (`arrowShape_of_rcShaped`, the shape
converse `rcShaped_of_arrowShape`, the arrows' location), `CaseTyped.CoPoints` (`genValue`,
`instanceSet_of_unifiable`) and F1's `CaseTyped.Grounding` (`SortOracle.gen`).
`CaseTyped.PointBiorthogonals`, for `eq_of_unifiable_values`, `pairTerm_inj` and the list of a
generated type's values (`genValues`, `mem_genValues_iff`, `genValues_nodup`). No calibration
module is imported: the fixture is stated in `CaseTyped.Targets`, and its proof reads the
constructors' encoding (`ctorTerm_ne_of_ne`, `subst_pairTerm`) and `InTWith`'s cases.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The relation of a non-empty candidate is nonempty -/

section Nonempty

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {f : RawConstellation signature}

/-- **A non-empty R_c-shaped candidate has a nonempty relation** (generated; ledger G1.rel, given
S0.*; the review of #488, §3, "P2 / next-target correction": "RcShaped at arrowPlacement forces an
occurring star (#487). Choose its typing context and the assignment of genValue at every assigned
sort; its two payloads produce an ArrowRel pair. Therefore its relation is nonempty"): a star of
`f` and the sort context that types it, with `genValue` at every sorted variable, extended to a
sorted ground instance (`exists_starGround_of_closedSorted`), send the star's input and output
payloads to a pair of `R_f` (`arrowRel_of_starGround`). So the empty partial map is the relation of
no candidate of this domain. -/
theorem exists_arrowRel_of_rcShaped (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hf₀ : ∃ k, (f k).isSome) :
    ∃ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y := by
  obtain ⟨k, hk⟩ := hf₀
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨Γ, hΓ⟩ := hf.typed k s hs
  have hsh := arrowShape_of_rcShaped ha hb hf
  obtain ⟨p, π, hp⟩ := hsh.input k hk
  obtain ⟨q, t, hq⟩ := hsh.output k hk
  have hσ : ClosedSorted genSignature Γ fun x => match Γ x with
      | some τ => genValue τ
      | none => .var x := fun x τ hx => by
    show IsValue genSignature τ (match Γ x with | some τ => genValue τ | none => .var x)
    rw [hx]
    exact isValue_genValue τ
  obtain ⟨ζ, hζ, -⟩ := exists_starGround_of_closedSorted hΓ hσ
  exact ⟨_, _, arrowRel_of_starGround hs hζ hp hq⟩

end Nonempty

/-! ## DT's ground split

DT's realisation (DT report §1.5, l. 222): for a partial map `φ`, the split
`{[+i(c), −o(t_c)] : c ∈ dom φ}` with `⟦t_c⟧ = φ(c)`. Here the domain is a list `dom`, and `t_c` is
`u c`. -/

/-- **The star `[+i(c), −o(v)]`** (support; ledger S0.sequent; DT report §1.5, l. 222): the guard
`c` at the arrows' input `(0, [])` and the payload `v` at their output `(1, [])`, with no pad. -/
def groundStar (c v : Term signature) : RawStar signature :=
  binaryStar (LocalisedStellar.siteRay true (rootSite 0) c)
    (LocalisedStellar.siteRay false (rootSite 1) v)

/-- **DT's ground split `{[+i(c), −o(u c)] : c ∈ dom}`** (support; ledger S0.sequent; DT report
§1.5, l. 222, "realised by ground splits with t_c chosen so that ⟦t_c⟧ = φ(c)"): the star
`groundStar c (u c)` at the position of `c` in `dom`. -/
def groundSplit (dom : List (Term signature)) (u : Term signature → Term signature) :
    RawConstellation signature :=
  RawConstellation.ofList (dom.map fun c => groundStar c (u c))

section GroundSplit

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {dom : List (Term signature)} {u : Term signature → Term signature}

/-- **The stars of a ground split** (support; ledger S0.sequent): the star of the `k`-th element. -/
theorem groundSplit_apply (k : Nat) :
    groundSplit dom u k = dom[k]?.map fun c => groundStar c (u c) :=
  List.getElem?_map

theorem groundSplit_eq_some {k : Nat} {s : RawStar signature} :
    groundSplit dom u k = some s ↔ ∃ c, dom[k]? = some c ∧ s = groundStar c (u c) := by
  rw [groundSplit_apply, Option.map_eq_some_iff]
  exact ⟨fun ⟨c, hc, he⟩ => ⟨c, hc, he.symm⟩, fun ⟨c, hc, he⟩ => ⟨c, hc, he.symm⟩⟩

/-- **A ground split has a star at each position of its domain** (support; ledger S0.sequent). -/
theorem occurs_groundSplit {k : Nat} : Occurs (groundSplit dom u) k ↔ k < dom.length := by
  unfold Occurs
  rw [groundSplit_apply, Option.isSome_map, Option.isSome_iff_ne_none, Ne,
    List.getElem?_eq_none_iff, Nat.not_le]

/-- **The rays of a ground split** (support; ledger S0.sequent): the star of `c` has `+i(c)` at
`0` and `−o(u c)` at `1`, and no other ray. -/
theorem rayRef_groundSplit {k p : Nat} {x : Term signature} :
    (groundSplit dom u).rayRef k p = some x ↔ ∃ c, dom[k]? = some c ∧
      ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) c) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) (u c))) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    rw [LocalisedStellar.rayRef_of_some hs] at h
    refine ⟨c, hc, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | n + 2, h =>
        rw [dite_eq_right (show ¬ n + 2 < (groundStar c (u c)).1 from
          Nat.not_lt.mpr (Nat.le_add_left 2 n))] at h
        cases h
  · rintro ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [LocalisedStellar.rayRef_of_some (groundSplit_eq_some.mpr ⟨c, hc, rfl⟩)]
      rfl
    · rw [LocalisedStellar.rayRef_of_some (groundSplit_eq_some.mpr ⟨c, hc, rfl⟩)]
      rfl

/-- **A ground split has the arrow shape** (support; ledger S0.sequent; B19): each star holds one
`+` ray at the input and one `−` ray at the output, and nothing else. -/
theorem arrowShape_groundSplit : ArrowShape (rootSite 0) (rootSite 1) (groundSplit dom u) where
  sign h := by
    obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_groundSplit.mp h
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, hc, -⟩ := groundSplit_eq_some.mp hs
    exact ⟨0, c, rayRef_groundSplit.mpr ⟨c, hc, .inl ⟨rfl, rfl⟩⟩⟩
  output k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, hc, -⟩ := groundSplit_eq_some.mp hs
    exact ⟨1, u c, rayRef_groundSplit.mpr ⟨c, hc, .inr ⟨rfl, rfl⟩⟩⟩
  uniq h h' := by
    obtain ⟨c, -, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := rayRef_groundSplit.mp h <;>
      obtain ⟨c', -, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := rayRef_groundSplit.mp h'
    · rfl
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · rfl

/-- **The rays of `[+i(c), −o(v)]` are typed** (support; ledger S0.universe), at the arrows'
location, under any context that puts `v` in `T_B`, when `c` is a closed value of `A`. -/
theorem rayTyped_groundStar (ha : κ a = some A) (hb : κ b = some B) {Γ : SortCtx S}
    {c v : Term signature} (hc : IsValue S A c) (hv : InT S Γ B v) (j : Fin (groundStar c v).1) :
    RayTyped S (arrowLocation κ a b) Γ ((groundStar c v).2 j) := by
  show RayTyped S _ Γ (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, c, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans ha, InTWith.mono (fun _ _ h => h.elim) hc⟩⟩
  · exact .inl ⟨false, rootSite 1, v, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans hb, hv⟩⟩

/-- **A ground split is typed** (support; ledger S0.universe): the star of `c` under `Γ c`. -/
theorem typed_groundSplit (ha : κ a = some A) (hb : κ b = some B)
    {Γ : Term signature → SortCtx S}
    (hdom : ∀ c ∈ dom, IsValue S A c ∧ InT S (Γ c) B (u c)) :
    Typed S (arrowLocation κ a b) (groundSplit dom u) := by
  intro k s hs
  obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
  have hcd := List.mem_of_getElem? hc
  exact ⟨Γ c, rayTyped_groundStar ha hb (hdom c hcd).1 (hdom c hcd).2⟩

/-- **A ground split has finite support** (support; ledger S0.sequent): below the length of its
domain. -/
theorem supportBelow_groundSplit : (groundSplit dom u).SupportBelow dom.length :=
  fun _ hk => occurs_groundSplit.mp hk

/-- **A ground split is R_c-shaped** (support; ledger S0.sequent; B19), for a nonempty list of
distinct closed values of `A` with terms of `T_B`: arrow-shaped, typed, finite, with a star, and
with disjoint guards, two closed values that unify being equal (`eq_of_unifiable_values`), so the
shape converse `rcShaped_of_arrowShape` applies. -/
theorem rcShaped_groundSplit (ha : κ a = some A) (hb : κ b = some B)
    {Γ : Term signature → SortCtx S} (hne : dom ≠ []) (hnd : dom.Nodup)
    (hdom : ∀ c ∈ dom, IsValue S A c ∧ InT S (Γ c) B (u c)) :
    RcShaped κ (arrowPlacement a b) (groundSplit dom u) := by
  refine rcShaped_of_arrowShape ha hb arrowShape_groundSplit (typed_groundSplit ha hb hdom)
    ⟨_, supportBelow_groundSplit⟩ ⟨0, occurs_groundSplit.mpr (List.length_pos_iff.mpr hne)⟩ ?_
  intro k k' p p' π π' hne' h h' hu
  obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_groundSplit.mp h
  · obtain ⟨c', hc', ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_groundSplit.mp h'
    · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
      obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he'
      have hcc := eq_of_unifiable_values (hdom _ (List.mem_of_getElem? hc)).1
        (hdom _ (List.mem_of_getElem? hc')).1 hu
      subst hcc
      exact hne' ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc).1 hnd).mp
        (hc.trans hc'.symm))
    · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

end GroundSplit

/-! ## The relation of a ground split: the partial map it realises -/

section Realised

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {dom : List (Term signature)}
  {u : Term signature → Term signature}

/-- **The relation of a ground split is the partial map it is built from** (generated; ledger
G1.rel, given S0.*; DT report §1.5, l. 222, "realised by ground splits with t_c chosen so that ⟦t_c⟧
= φ(c)"; l. 15, "R_f(c) = ⟦t_kρ⟧"): it relates `x` to `y` exactly when `x ∈ dom` and `y ∈ ⟦u x⟧`
under `Γ x`. A pair of the relation is a star's guard `c`, closed, and an instance of `u c` under
some context that types the star, a closed value of `B` (`isValue_of_arrowRel`) that unifies with
`u c`. Typed unifiability (`instanceSet_of_unifiable`) supplies the context-independent transfer of
instances: a closed value of `B` that unifies with `u c`, a term of `T_B` under `Γ c`, is an
instance of `u c` under `Γ c`, whichever context gave it, the sorted variables that `u c` does not
hold taking `genValue`. Distinct values are not needed here, only for the shape. -/
theorem arrowRel_groundSplit_iff (ha : κ a = some A) (hb : κ b = some B)
    {Γ : Term signature → SortCtx genSignature}
    (hdom : ∀ c ∈ dom, IsValue genSignature A c ∧ InT genSignature (Γ c) B (u c))
    {x y : Term signature} :
    ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) (groundSplit dom u) x y ↔
      x ∈ dom ∧ InstanceSet genSignature (Γ x) (u x) y := by
  constructor
  · intro h
    have hy := (isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) h).2
    obtain ⟨k, s, Γ', hs, -, p, q, π, t, hp, hq, σ, -, rfl, rfl⟩ := h
    obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
    have hcd := List.mem_of_getElem? hc
    -- the input payload is the guard `c`, and the output payload `u c`
    have hpi : π = c := by
      revert hp
      show (if p.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact ((LocalisedStellar.siteRay_inj e).2.2).symm
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    have hqt : t = u c := by
      revert hq
      show (if q.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
      · intro e
        exact ((LocalisedStellar.siteRay_inj e).2.2).symm
    subst hpi hqt
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue (hdom π hcd).1)]
    exact ⟨hcd, instanceSet_of_unifiable isValue_genValue (hdom π hcd).2 hy
      ⟨fun z => .var z, σ, Term.subst_var _⟩⟩
  · rintro ⟨hx, θ, hθ, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    exact ⟨k, groundStar x (u x), Γ x, groundSplit_eq_some.mpr ⟨x, hk, rfl⟩,
      rayTyped_groundStar ha hb (hdom x hx).1 (hdom x hx).2, ⟨0, Nat.zero_lt_two⟩,
      ⟨1, Nat.one_lt_two⟩, x, u x, rfl, rfl, θ, hθ,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue (hdom x hx).1) θ, rfl⟩

end Realised

/-- **`partialMapsRealised`, proved** (generated; ledger G1.rel, given S0.*; DT report §1.5,
ll. 221–222, Corollary D1-c; the review of #488, §3): the ground split of the presentation
(`groundSplit dom u`) is a non-empty R_c-shaped candidate (`rcShaped_groundSplit`) whose relation
is the partial map (`arrowRel_groundSplit_iff`). No choice. -/
theorem partialMapsRealised_holds : partialMapsRealised :=
  fun _ _ _ _ _ ha hb _ _ _ hne hnd hdom =>
    ⟨_, rcShaped_groundSplit ha hb hne hnd hdom,
      ⟨0, occurs_groundSplit.mpr (List.length_pos_iff.mpr hne)⟩,
      fun _ _ => arrowRel_groundSplit_iff ha hb hdom⟩

/-! ## The correspondence of candidate classes with the nonempty partial maps

D1-c in full (DT report §1.5, ll. 221–222), with D1-b: the `≃_c`-classes of non-empty R_c-shaped
candidates correspond one to one to the nonempty partial maps `V_A ⇀ Real⁺(B)`, and the
exhaustive ones to the total maps. A partial map is given by its graph (`RealPlusPartialMap`). -/

/-- **A partial map from `V_A` to `Real⁺(B)`, given by its graph** (support; ledger G1.rel; DT
report l. 16, "Real⁺(B) = {⟦t⟧ : t ∈ T_B}", and l. 15, "R_f(c) = ⟦t_kρ⟧ for the unique k with
c = π_kρ, and ∅ if there is none"): every input that `R` relates is a closed value of `A`, and the
outputs `R` relates to it are the instance set of one term of `T_B`. The map's domain is the inputs
`R` relates, and its value at one of them the outputs related to it, an element of `Real⁺(B)`;
`Real⁺(B)` has nonempty sets only, so the graph determines the map, and each partial map
`V_A ⇀ Real⁺(B)` has one graph. -/
def RealPlusPartialMap (S : SortSignature) (A B : CaseSort S.Base)
    (R : Term signature → Term signature → Prop) : Prop :=
  ∀ x y₀, R x y₀ → IsValue S A x ∧
    ∃ (Γ : SortCtx S) (u : Term signature), InT S Γ B u ∧ ∀ y, R x y ↔ InstanceSet S Γ u y

section Correspondence

/-- **The relation of an R_c-shaped candidate is a partial map from `V_A` to `Real⁺(B)`**
(generated; ledger G1.rel, given S0.*; DT report l. 15 and §1.5, l. 222): its inputs are closed
values of `A` (`isValue_of_arrowRel`), and its fibre at a related input is the instance set of one
term of `T_B` (D1-c's first half, `exists_instanceSet_fibre`). -/
theorem realPlusPartialMap_arrowRel {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {A B : CaseSort S.Base} {f : RawConstellation signature} (ha : κ a = some A)
    (hb : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f) :
    RealPlusPartialMap S A B (ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) :=
  fun _ _ h => ⟨(isValue_of_arrowRel (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb) h).1,
    exists_instanceSet_fibre (arrowLocation_isCaseTyped ha hb).1 (arrowShape_of_rcShaped ha hb hf)
      hf.splits (arrowLocation_sortAt_output.trans hb) h⟩

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base}

/-- **Every nonempty partial map from `V_A` to `Real⁺(B)`, given by its graph, is the relation of a
candidate** (generated; ledger G1.rel, given S0.*; DT report §1.5, l. 222): the target
`partialMapsRealised` for the graph's presentation. Its domain, a set of closed values of `A`, is a
sublist of `genValues A`, which lists `V_A` with no repetition (`mem_genValues_iff`,
`genValues_nodup`), and a term of `T_B` presents each of its values. Choosing the domain and the
terms uses `Classical.choice`. -/
theorem exists_rcShaped_of_realPlusPartialMap (ha : κ a = some A) (hb : κ b = some B)
    {R : Term signature → Term signature → Prop} (hR : RealPlusPartialMap genSignature A B R)
    (hR₀ : ∃ x y, R x y) :
    ∃ f, RcShaped κ (arrowPlacement a b) f ∧ (∃ k, (f k).isSome) ∧
      ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
        R x y := by
  classical
  -- a presentation of the value at each input, chosen
  have hpres : ∀ x, ∃ p : SortCtx genSignature × Term signature, (∃ y, R x y) →
      InT genSignature p.1 B p.2 ∧ ∀ y, R x y ↔ InstanceSet genSignature p.1 p.2 y := by
    intro x
    by_cases hx : ∃ y, R x y
    · obtain ⟨y₀, hy₀⟩ := hx
      obtain ⟨-, Γ, t, ht, hiff⟩ := hR x y₀ hy₀
      exact ⟨(Γ, t), fun _ => ⟨ht, hiff⟩⟩
    · exact ⟨(fun _ => none, .var 0), fun h => absurd h hx⟩
  let P : Term signature → SortCtx genSignature × Term signature := fun x =>
    Classical.choose (hpres x)
  have hP : ∀ x, (∃ y, R x y) → InT genSignature (P x).1 B (P x).2 ∧
      ∀ y, R x y ↔ InstanceSet genSignature (P x).1 (P x).2 y := fun x =>
    Classical.choose_spec (hpres x)
  -- the domain, as a sublist of `genValues A`
  let dom := (genValues A).filter fun c => decide (∃ y, R c y)
  have hmem : ∀ c, c ∈ dom ↔ IsValue genSignature A c ∧ ∃ y, R c y := fun c => by
    rw [List.mem_filter, mem_genValues_iff, decide_eq_true_iff]
  have hdom : ∀ c ∈ dom, IsValue genSignature A c ∧ InT genSignature (P c).1 B (P c).2 :=
    fun c hc => ⟨((hmem c).mp hc).1, (hP c ((hmem c).mp hc).2).1⟩
  obtain ⟨x₀, y₀, h₀⟩ := hR₀
  have hne : dom ≠ [] := List.ne_nil_of_mem ((hmem x₀).mpr ⟨(hR x₀ y₀ h₀).1, y₀, h₀⟩)
  have hnd : dom.Nodup := List.Nodup.sublist List.filter_sublist (genValues_nodup A)
  refine ⟨groundSplit dom fun c => (P c).2, rcShaped_groundSplit ha hb hne hnd hdom,
    ⟨0, occurs_groundSplit.mpr (List.length_pos_iff.mpr hne)⟩, fun x y => ?_⟩
  rw [arrowRel_groundSplit_iff ha hb hdom, hmem]
  constructor
  · rintro ⟨⟨-, hx⟩, hy⟩
    exact ((hP x hx).2 y).mpr hy
  · intro h
    exact ⟨⟨(hR x y h).1, y, h⟩, ((hP x ⟨y, h⟩).2 y).mp h⟩

/-- **D1-c with D1-b: the candidate classes correspond one to one to the nonempty partial maps
`V_A ⇀ Real⁺(B)`, and the exhaustive ones to the total maps** (generated; ledger G1.rel, given S0.*;
DT report §0, l. 46, "Member classes correspond to total maps V_A → Real⁺(B), and candidate classes
to partial maps", and §1.5, ll. 221–222, Corollary D1-c; DT/GC record 7236434619 §1; the review of
#488, §3, "P2 / next-target correction"), between generated types, at `{i : A, o : B}`. The map
`f ↦ R_f`, on non-empty R_c-shaped candidates:
1. sends each to a nonempty partial map `V_A ⇀ Real⁺(B)`, given by its graph
   (`realPlusPartialMap_arrowRel`, `exists_arrowRel_of_rcShaped`);
2. reaches every nonempty partial map (`exists_rcShaped_of_realPlusPartialMap`, by the ground split
   of `partialMapsRealised`);
3. identifies two candidates exactly when they are `≃_c` (D1-b, `equivC_iff_arrowRel`);
4. sends exactly the exhaustive candidates to total maps (`exhaustiveAt_iff_arrowRel`);
5. reaches every total map with an exhaustive candidate, the nonempty domain being automatic, since
   `V_A` is inhabited (`genValue`).

By 1–3 it induces a bijection from the `≃_c`-classes of non-empty R_c-shaped candidates onto the
nonempty partial maps `V_A ⇀ Real⁺(B)`; by 3–5 this restricts to one from the classes of the
exhaustive candidates onto the total maps (exhaustiveness is `≃_c`-invariant, by 3 and 4). The
empty partial map is no candidate's relation (1). These are candidate classes, not the arrows of
`M_c^gen`: which constellations are the members of `⊢ A^⊥, B` is D1-a, and no hom-set, fullness or
composition is claimed (the review of #488, §3). -/
theorem candidateClasses_correspond (ha : κ a = some A) (hb : κ b = some B) :
    (∀ f, RcShaped κ (arrowPlacement a b) f → (∃ k, (f k).isSome) →
      RealPlusPartialMap genSignature A B
          (ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f) ∧
        ∃ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y) ∧
    (∀ R, RealPlusPartialMap genSignature A B R → (∃ x y, R x y) →
      ∃ f, RcShaped κ (arrowPlacement a b) f ∧ (∃ k, (f k).isSome) ∧
        ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          R x y) ∧
    (∀ f g, RcShaped κ (arrowPlacement a b) f → RcShaped κ (arrowPlacement a b) g →
      (∃ k, (f k).isSome) → (∃ k, (g k).isSome) →
      (EquivC (arrowLocation κ a b) f g ↔
        ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) g x y)) ∧
    (∀ f, RcShaped κ (arrowPlacement a b) f →
      (ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f ↔
        ∀ c, IsValue genSignature A c →
          ∃ d, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f c d)) ∧
    (∀ R, RealPlusPartialMap genSignature A B R → (∀ c, IsValue genSignature A c → ∃ d, R c d) →
      ∃ f, RcShaped κ (arrowPlacement a b) f ∧ (∃ k, (f k).isSome) ∧
        ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) A f ∧
        ∀ x y, ArrowRel genSignature (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
          R x y) := by
  refine ⟨fun f hf hf₀ => ⟨realPlusPartialMap_arrowRel ha hb hf, exists_arrowRel_of_rcShaped ha hb
      hf hf₀⟩, fun R hR hR₀ => exists_rcShaped_of_realPlusPartialMap ha hb hR hR₀,
    fun f g hf hg hf₀ hg₀ => equivC_iff_arrowRel SortOracle.gen ha hb hf hg hf₀ hg₀,
    fun f hf => exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hf), fun R hR htot => ?_⟩
  obtain ⟨d₀, hd₀⟩ := htot _ (isValue_genValue A)
  obtain ⟨f, hf, hf₀, hfR⟩ := exists_rcShaped_of_realPlusPartialMap ha hb hR ⟨_, d₀, hd₀⟩
  refine ⟨f, hf, hf₀, (exhaustiveAt_iff_arrowRel (arrowShape_of_rcShaped ha hb hf)).mpr
    fun c hc => ?_, hfR⟩
  obtain ⟨d, hd⟩ := htot c hc
  exact ⟨d, (hfR c d).mpr hd⟩

end Correspondence

/-! ## The calibration: the anti-diagonal of `2 × 2` is not in `Real⁺(2 × 2)`

`Real⁺(B)` is smaller than the nonempty sets of closed values of `B` (DT report §1.5, ll. 223–225).
So the partial maps that `partialMapsRealised` realises, valued in `Real⁺(B)`, are not every partial
map to nonempty sets. -/

namespace Fixtures

/-- **`Fixtures.fixtureAntiDiagonal`, proved** (calibration; ledger G1.rel; DT report §1.5, l. 225,
"at 2×2, the anti-diagonal is not realisable"): a term of `T_{2×2}` is a variable or a pair. A
variable has every closed value of `2 × 2` as an instance, `pair(inl ⋆, inl ⋆)` among them, which
is not in the anti-diagonal. A pair `pair(u₁, u₂)` with both `pair(inl ⋆, inr ⋆)` and
`pair(inr ⋆, inl ⋆)` among its instances has variables for `u₁` and `u₂`, since an `inl` or an `inr`
keeps its head under substitution; one variable twice would send `inl ⋆` and `inr ⋆` to one value,
and two distinct ones have `pair(inl ⋆, inl ⋆)` among their instances. -/
theorem fixtureAntiDiagonal_holds : fixtureAntiDiagonal := by
  rintro ⟨Γ, u, hu, h⟩
  have hl : IsValue genSignature two (inlTerm unitTerm) := .inl .unit
  have hlr : inlTerm unitTerm ≠ inrTerm unitTerm :=
    ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide)
  -- `pair(inl ⋆, inl ⋆)` is not an instance of `u`
  have hll : ∀ θ, ClosedSorted genSignature Γ θ →
      Term.subst θ u ≠ pairTerm (inlTerm unitTerm) (inlTerm unitTerm) := fun θ hθ e => by
    rcases (h _).mp ⟨θ, hθ, e⟩ with e' | e'
    · exact hlr (pairTerm_inj e').2
    · exact hlr (pairTerm_inj e').1
  -- a closed sorted substitution, with one sorted variable sent to another value of its sort
  have hupd : ∀ {θ : Nat → Term signature} {z : Nat} {s : CaseSort genSignature.Base}
      {v : Term signature}, ClosedSorted genSignature Γ θ → Γ z = some s →
      IsValue genSignature s v → ClosedSorted genSignature Γ fun y => if y = z then v else θ y := by
    intro θ z s v hθ hz hv y s' hy
    by_cases hyz : y = z
    · subst hyz
      rw [hz] at hy
      cases hy
      show IsValue genSignature s (if y = y then v else θ y)
      rw [ite_eq_left rfl]
      exact hv
    · show IsValue genSignature s' (if y = z then v else θ y)
      rw [ite_eq_right hyz]
      exact hθ y s' hy
  -- a term of `T_2` with `inl ⋆` and `inr ⋆` among its instances is a variable
  have hvar : ∀ {w : Term signature}, InT genSignature Γ two w →
      ∀ {θ θ' : Nat → Term signature}, Term.subst θ w = inlTerm unitTerm →
        Term.subst θ' w = inrTerm unitTerm → ∃ x, w = .var x ∧ Γ x = some two := by
    intro w hw θ θ' e e'
    change InTWith genSignature (Z2Var genSignature Γ) (.sum .one .one) w at hw
    cases hw with
    | @var x s hx => exact ⟨x, rfl, hx.1⟩
    | @inl a b w hw =>
        have e'' : inlTerm (Term.subst θ' w) = inrTerm unitTerm := e'
        exact absurd e'' (ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inr) (by decide))
    | @inr a b w hw =>
        have e'' : inrTerm (Term.subst θ w) = inlTerm unitTerm := e
        exact absurd e'' (ctorTerm_ne_of_ne (GenCtor.six_le_symbol .inl) (by decide))
  obtain ⟨θ₁, hθ₁, e₁⟩ := (h _).mpr (.inl rfl)
  obtain ⟨θ₂, hθ₂, e₂⟩ := (h _).mpr (.inr rfl)
  cases hu with
  | @var z s hz =>
      refine hll _ (hupd hθ₁ hz.1 (.pair hl hl)) ?_
      show (if z = z then _ else _) = _
      rw [ite_eq_left rfl]
  | @pair a b u₁ u₂ hu₁ hu₂ =>
      rw [subst_pairTerm] at e₁ e₂
      obtain ⟨e₁₁, e₁₂⟩ := pairTerm_inj e₁
      obtain ⟨e₂₁, e₂₂⟩ := pairTerm_inj e₂
      obtain ⟨x, rfl, -⟩ := hvar hu₁ e₁₁ e₂₁
      obtain ⟨y, rfl, hy⟩ := hvar hu₂ e₂₂ e₁₂
      have hxy : x ≠ y := by
        rintro rfl
        exact hlr (e₁₁.symm.trans e₁₂)
      refine hll _ (hupd hθ₁ hy hl) ?_
      rw [subst_pairTerm]
      show pairTerm (if x = y then _ else θ₁ x) (if y = y then _ else θ₁ y) = _
      rw [ite_eq_right hxy, ite_eq_left rfl]
      exact congrArg (fun t => pairTerm t (inlTerm unitTerm)) e₁₁

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
