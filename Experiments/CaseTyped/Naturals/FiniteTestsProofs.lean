import Experiments.CaseTyped.Naturals.FiniteTests
import Experiments.CaseTyped.Naturals.Members
import Experiments.CaseTyped.Naturals.SplitLemma

/-!
# R_c⁺ with N: no finite family of sequent tests certifies membership at `N`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.Naturals.FiniteTests`, agent FC's conjecture FG at `⊢ N^⊥, 1` and its contrast at the
generated types, in the brief's order. Every name is in the namespace `Naturals.FiniteTests`.

**What it proves.**
- *Item 1, the hole arrow* (`holeArrowNonMember_holds`): `holeArrow m` is R_c-shaped
  (`rcShaped_holeArrow`), by the shape converse `rcShaped_of_arrowShape`: DT's split is
  arrow-shaped (`arrowShape_groundSplit`), typed under `tailCtx` (`typed_holeArrow`), and its
  guards are pairwise apart (`not_unifiable_holeGuards`: two numerals unify iff equal, a numeral
  `j < m` and `s^{m+1}(x₀)` never). It is not exhaustive (`not_exhaustiveAt_holeArrow`): no guard
  unifies with `sᵐ(z)` (`not_unifiable_numeral_holeGuard`). And it is no member
  (`not_arrowSequent_holeArrow`): a member passes the point/empty test `[−i(sᵐz)] ⊎ ∅`
  (`pSh_pointEmpty_of_arrowSequent_at`), against which it has no class
  (`not_shadowClassCount_one_arrowPair`), with no choice.

**Source contract.** FC's study (#58 record 7411803118), §5, ll. 221–246, read from the copy in the
porter's notes, as `CaseTyped.Naturals.FiniteTests` cites it; and the Lean lemmas it names there.

**What is not claimed.** As in `CaseTyped.Naturals.FiniteTests`: nothing under RJ's convention (a),
nothing about P4's extension, nothing beyond `⊢ N^⊥, 1` and the finite generated types, no
minimality, and no closure of any gate.

**Choices made here.** None beyond the specification's.

**Choice.** No declaration here uses `Classical.choice`.

**Ledger** (plan §4). Scope: naturals. Generated here: `holeArrowNonMember_holds` (G3.PM, given
S0.* and S3.N). Support, proved: the hole arrow's guards (`holeGuards_getElem?_eq_some`,
`length_holeGuards`, `inT_holeGuard`, `not_unifiable_numeral_holeGuard`,
`not_unifiable_holeGuards`, `exists_holeGuard_of_ne`; S3.N), its rays (`holeGuard_of_rayRef`,
`output_of_rayRef_holeArrow`; S0.sequent), its typing (`typed_holeArrow`; S0.universe), its shape
(`rcShaped_holeArrow`; S0.sequent), its coverage (`not_exhaustiveAt_holeArrow`; S3.N) and its
verdict at `m` against `∅` (`not_arrowSequent_holeArrow`; S0.psh). The target
`holeArrowNonMember` (G3.PM) is proved here.

**Imports.** `CaseTyped.Naturals.FiniteTests`, the specification; `CaseTyped.Naturals.Members`, for
N's values (`natValue`, `isValue_natValue`) and, through it, `CaseTyped.Members`' point/empty tests
(`pSh_pointEmpty_of_arrowSequent_at`) and `CaseTyped.InternalCompleteness`' verdicts of an arrow
against a point with consumers; `CaseTyped.Naturals.SplitLemma`, for unification at N
(`unifiable_numeral_numeral_iff`, `unifiable_numeral_succIter_var_iff`), the numerals under
substitution (`subst_numeral`, `succIter_numeral`) and `tailCtx` with `inT_tail`. No calibration
module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace FiniteTests

/-! ## The hole arrow's guards -/

/-- **The guards of the hole arrow, position by position** (support; ledger S3.N): the numeral `k`
at `k < m`, and the tail `s^{m+1}(x₀)` at `m`. No choice. -/
theorem holeGuards_getElem?_eq_some {m k : Nat} {c : Term signature} :
    (holeGuards m)[k]? = some c ↔
      (k < m ∧ c = numeral k) ∨ (k = m ∧ c = succIter (m + 1) (.var 0)) := by
  have hlen : ((List.range m).map numeral).length = m := by
    rw [List.length_map, List.length_range]
  unfold holeGuards
  by_cases hk : k < m
  · rw [List.getElem?_append_left (by rw [hlen]; exact hk), List.getElem?_map,
      List.getElem?_range hk]
    constructor
    · intro h
      exact .inl ⟨hk, (Option.some.inj h).symm⟩
    · rintro (⟨-, rfl⟩ | ⟨rfl, -⟩)
      · rfl
      · exact absurd hk (Nat.lt_irrefl _)
  · rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_of_not_lt hk), hlen,
      List.getElem?_singleton]
    constructor
    · intro h
      split at h
      · exact .inr ⟨by omega, (Option.some.inj h).symm⟩
      · cases h
    · rintro (⟨hk', -⟩ | ⟨rfl, rfl⟩)
      · exact absurd hk' hk
      · rw [ite_eq_left (Nat.sub_self _)]

/-- **The hole arrow has `m + 1` guards** (support; ledger S3.N). No choice. -/
theorem length_holeGuards (m : Nat) : (holeGuards m).length = m + 1 := by
  rw [holeGuards, List.length_append, List.length_map, List.length_range]
  rfl

/-- **A guard of the hole arrow is a term of `T_N`** under `tailCtx` (support; ledger S3.N). No
choice. -/
theorem inT_holeGuard {m k : Nat} {c : Term signature} (h : (holeGuards m)[k]? = some c) :
    InT natSignature tailCtx sortNat c := by
  rcases holeGuards_getElem?_eq_some.mp h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact inT_nat_iff.mpr (.inl ⟨k, rfl⟩)
  · exact inT_tail (m + 1)

/-- **No guard of the hole arrow unifies with the numeral `m`** (support; ledger S3.N; FC §5,
l. 231: "misses exactly m"): a numeral `j < m` unifies with `sᵐ(z)` only if `j = m`, and the tail
`s^{m+1}(x₀)` only if `m + 1 ≤ m`. No choice. -/
theorem not_unifiable_numeral_holeGuard {m k : Nat} {c : Term signature}
    (h : (holeGuards m)[k]? = some c) : ¬ LocalisedStellar.Unifiable (numeral m) c := by
  intro hu
  rcases holeGuards_getElem?_eq_some.mp h with ⟨hk, rfl⟩ | ⟨-, rfl⟩
  · have := unifiable_numeral_numeral_iff.mp hu
    omega
  · have := unifiable_numeral_succIter_var_iff.mp hu
    omega

/-- **The guards of the hole arrow are pairwise apart** (support; ledger S3.N): two numerals unify
iff they are equal, and a numeral `j < m` does not unify with `s^{m+1}(x₀)`. No choice. -/
theorem not_unifiable_holeGuards {m k k' : Nat} {c c' : Term signature} (hne : k ≠ k')
    (h : (holeGuards m)[k]? = some c) (h' : (holeGuards m)[k']? = some c') :
    ¬ LocalisedStellar.Unifiable c c' := by
  intro hu
  rcases holeGuards_getElem?_eq_some.mp h with ⟨hk, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases holeGuards_getElem?_eq_some.mp h' with ⟨hk', rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (unifiable_numeral_numeral_iff.mp hu)
  · have := unifiable_numeral_succIter_var_iff.mp hu
    omega
  · have := unifiable_numeral_succIter_var_iff.mp hu.symm
    omega
  · exact hne rfl

/-- **The hole arrow covers every closed value of `N` but `m`** (support; ledger S3.N; FC §5,
l. 231): the numeral `n ≠ m` is the guard at `n` when `n < m`, and the instance of the tail at
`x₀ ↦ n − (m + 1)` when `n > m`. No choice. -/
theorem exists_holeGuard_of_ne {m n : Nat} (h : n ≠ m) :
    ∃ (k : Nat) (c : Term signature), (holeGuards m)[k]? = some c ∧
      ∃ β : Nat → Term signature, Term.subst β c = numeral n := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact ⟨n, numeral n, holeGuards_getElem?_eq_some.mpr (.inl ⟨hlt, rfl⟩), fun x => .var x,
      subst_numeral _ n⟩
  · refine ⟨m, succIter (m + 1) (.var 0), holeGuards_getElem?_eq_some.mpr (.inr ⟨rfl, rfl⟩),
      fun _ => numeral (n - (m + 1)), ?_⟩
    rw [subst_succIter]
    show succIter (m + 1) (numeral (n - (m + 1))) = numeral n
    rw [succIter_numeral]
    congr 1
    omega

/-! ## The hole arrow's rays, typing and shape -/

/-- **An input ray of the hole arrow carries its guard** (support; ledger S0.sequent). No choice. -/
theorem holeGuard_of_rayRef {m k p : Nat} {π : Term signature}
    (h : (holeArrow m).rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) :
    (holeGuards m)[k]? = some π := by
  obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_groundSplit.mp h
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact hc
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **An output ray of the hole arrow carries `⋆`** (support; ledger S0.sequent). No choice. -/
theorem output_of_rayRef_holeArrow {m k p : Nat} {t : Term signature}
    (h : (holeArrow m).rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t)) :
    t = unitTerm := by
  obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_groundSplit.mp h
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  · exact (LocalisedStellar.siteRay_inj he).2.2

variable {κ : Nat → Option (CaseSort natSignature.Base)} {a b : Nat}

/-- **The hole arrow is typed at `⊢ N^⊥, 1`** (support; ledger S0.universe): each star under
`tailCtx`, its guard in `T_N` and its output `⋆` in `T_1`. No choice. -/
theorem typed_holeArrow (ha : κ a = some sortNat) (hb : κ b = some .one) (m : Nat) :
    Typed natSignature (arrowLocation κ a b) (holeArrow m) := by
  intro k s hs
  obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
  refine ⟨tailCtx, fun j => ?_⟩
  show RayTyped natSignature _ tailCtx (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, c, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨sortNat, arrowLocation_sortAt_input.trans ha, inT_holeGuard hc⟩⟩
  · exact .inl ⟨false, rootSite 1, unitTerm, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨.one, arrowLocation_sortAt_output.trans hb, .unit⟩⟩

/-- **The hole arrow is R_c-shaped** (support; ledger S0.sequent; FC §5, l. 231, step 1): DT's split
is arrow-shaped, typed, finite and has a star, and its guards are pairwise apart, so the shape
converse `rcShaped_of_arrowShape` applies. No choice. -/
theorem rcShaped_holeArrow (ha : κ a = some sortNat) (hb : κ b = some .one) (m : Nat) :
    RcShaped κ (arrowPlacement a b) (holeArrow m) := by
  refine rcShaped_of_arrowShape ha hb arrowShape_groundSplit (typed_holeArrow ha hb m)
    ⟨_, supportBelow_groundSplit⟩
    ⟨m, occurs_groundSplit.mpr (by rw [length_holeGuards]; exact Nat.lt_succ_self m)⟩ ?_
  intro k k' p p' π π' hne h h'
  exact not_unifiable_holeGuards hne (holeGuard_of_rayRef h) (holeGuard_of_rayRef h')

/-- **The hole arrow misses the value `m`** (support; ledger S3.N; FC §5, l. 231, step 1): no star's
guard has `sᵐ(z)` among its instances, since none unifies with it. No choice. -/
theorem not_exhaustiveAt_holeArrow (m : Nat) :
    ¬ ExhaustiveAt natSignature (arrowLocation κ a b) (rootSite 0) sortNat (holeArrow m) := by
  intro h
  obtain ⟨k, s, Γ, p, π, hs, -, hp, hπ⟩ := h (numeral m) (isValue_numeral m)
  obtain ⟨c, hc, rfl⟩ := groundSplit_eq_some.mp hs
  have hp' : (if p.val = 0 then LocalisedStellar.siteRay true (rootSite 0) c
      else LocalisedStellar.siteRay false (rootSite 1) unitTerm) =
      LocalisedStellar.siteRay true (rootSite 0) π := hp
  have hπc : c = π := by
    split at hp'
    · exact (LocalisedStellar.siteRay_inj hp').2.2
    · exact absurd (LocalisedStellar.siteRay_inj hp').1 (by decide)
  subst hπc
  exact not_unifiable_numeral_holeGuard hc (unifiable_of_instanceSet hπ)

/-- **The hole arrow is no member of `⊢ N^⊥, 1`** (support; ledger S0.psh; FC §5, l. 231, step 1,
"so it is no member"): a member passes the point/empty test `[−i(sᵐz)] ⊎ ∅`
(`pSh_pointEmpty_of_arrowSequent_at`), against which the hole arrow, none of whose guards unifies
with `sᵐ(z)`, has no shadow class (`not_shadowClassCount_one_arrowPair`). Read from one test, with
no choice, not through D1-a. -/
theorem not_arrowSequent_holeArrow (ha : κ a = some sortNat) (hb : κ b = some .one) (m : Nat) :
    ¬ arrowSequent κ a b (holeArrow m) := by
  intro hmem
  have hP := pSh_pointEmpty_of_arrowSequent_at isValue_natValue ha hb hmem (isValue_numeral m)
  obtain ⟨hcti, -⟩ := arrowLocation_isCaseTyped ha hb
  refine not_shadowClassCount_one_arrowPair rootSite_zero_ne_one hcti arrowShape_groundSplit
    (isValue_iff_inT_none.mp (isValue_numeral m)).plainTerm
    (fun k p π h => (inT_holeGuard (holeGuard_of_rayRef h)).plainTerm)
    (k₀ := m) (occurs_groundSplit.mpr (by rw [length_holeGuards]; exact Nat.lt_succ_self m))
    (fun k p π h => not_unifiable_numeral_holeGuard (holeGuard_of_rayRef h)) hP.2

/-- **`holeArrowNonMember`, proved** (generated; ledger G3.PM, given S0.* and S3.N; FC §5, l. 231,
step 1): the hole arrow is R_c-shaped (`rcShaped_holeArrow`), not exhaustive
(`not_exhaustiveAt_holeArrow`) and no member (`not_arrowSequent_holeArrow`). No choice. -/
theorem holeArrowNonMember_holds : holeArrowNonMember := fun _ _ _ ha hb m =>
  ⟨rcShaped_holeArrow ha hb m, not_exhaustiveAt_holeArrow m, not_arrowSequent_holeArrow ha hb m⟩

end FiniteTests

end TranscendentalSyntax.MLL.CaseTyped.Naturals
