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
  an instance of `u c` under some context typing the star, so under `Γ c` too
  (`instanceSet_of_unifiable`, with `genValue` at the variables `u c` does not hold); backwards, an
  instance of `u x` under `Γ x` is one of the star of `x`. Hence `partialMapsRealised_holds`.

**Source contract.**
- DT's final report: l. 16 (`Real⁺(B) = {⟦t⟧ : t ∈ T_B}`), ll. 14–15 (`Graph(f)`, `R_f`), §0,
  ll. 41–53 (D1; l. 46: "Member classes correspond to total maps V_A → Real⁺(B), and candidate
  classes to partial maps"), and §1.5, ll. 193–233 (D1-b), Corollary D1-c at ll. 221–225.
- VDT's final report, claim 3, ll. 152–182 (D1-b and D1-c re-derived; l. 174, the realisable sets
  at `3` and `2 × 2`).
- The DT/GC record 7236434619 §1 ("Member classes are the total maps from V_A to the realisable
  instance sets of B, which can be fewer than all nonempty subsets"), and the VDT record 7238091634
  §1.
- The review of #488, §3 ("P2 / next-target correction"), and the plan, §3, "The reviews of #488 and
  #489".

**What is not claimed.**
- That the candidates' classes are the hom-sets of `M_c^gen`, fullness, or composition (the review
  of #488, §3): which constellations are the members of `⊢ A^⊥, B` is D1-a, and IC6 is stated on
  `RcAdmissible`. So the results here are about candidate classes, not about the arrows.
- The empty partial map: it is realised by no candidate of this domain
  (`exists_arrowRel_of_rcShaped`); no empty arrow is added, and `RcShaped` is not weakened.
- Anything beyond the generated types, the target's scope: the realisation reads `genValue`.

**Choices made here.**
- *The ground split's stars are `binaryStar`s*, `[+i(c), −o(u c)]` with no pad, at the arrows'
  input `(0, [])` and output `(1, [])`, one for each element of `dom`, in its order
  (`RawConstellation.ofList`).
- *Its sort contexts*: the star of `c` is typed by `Γ c`, the context of the partial map's
  presentation; the guard `c`, closed, needs none.

**Choice.** None: every declaration here rests on `propext` and `Quot.sound` alone.

**Ledger** (plan §4). Scope: base. Generated here: `exists_arrowRel_of_rcShaped`,
`arrowRel_groundSplit_iff` and `partialMapsRealised_holds` (G1.rel, given S0.*). Support: the ground
split and its shape (S0.sequent) and typing (S0.universe). Supplied here: nothing.

**Imports.** `CaseTyped.ArrowRelations`, for the relation's ground instances
(`exists_starGround_of_closedSorted`, `arrowRel_of_starGround`) and its values
(`isValue_of_arrowRel`); through it `CaseTyped.ArrowPlacement` (`arrowShape_of_rcShaped`, the shape
converse `rcShaped_of_arrowShape`, the arrows' location) and `CaseTyped.CoPoints` (`genValue`,
`instanceSet_of_unifiable`). `CaseTyped.PointBiorthogonals`, for `eq_of_unifiable_values`.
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
under `Γ x`. A pair of the relation is a star's guard `c`, closed, and an instance of `u c` under a
context that types the star; that context and `Γ c` give the variables of `u c` one sort, so the
instance is one under `Γ c` (`instanceSet_of_unifiable`, with `genValue` at the variables `u c`
does not hold). Distinct values are not needed here, only for the shape. -/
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

end TranscendentalSyntax.MLL.CaseTyped
