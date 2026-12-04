import Experiments.CaseTyped.Naturals.FiniteTests
import Experiments.CaseTyped.Naturals.InternalCompletenessAt
import Experiments.CaseTyped.Members
import Experiments.CaseTyped.Naturals.SplitLemma

/-!
# R_c⁺ with N: no finite family of placed sequent tests certifies membership at `⊢ N^⊥, 1`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the six targets of
`CaseTyped.Naturals.FiniteTests`, agent FC's conjecture FG at `⊢ N^⊥, 1` and its contrast at the
generated types, in the brief's order, under R_c⁺'s pole `P_sh` with the sequent's tests as
`arrowSequentTests` gives them. FC's hand argument (FC §5, steps 1–4) is confirmed: no test whose
point has a closed instance other than `m` is failed, so it finds no hole-detecting test. Every name
is in the namespace `Naturals.FiniteTests`.

**What it proves.**
- *Item 1, the hole arrow* (`holeArrowNonMember_holds`): `holeArrow m` is R_c-shaped
  (`rcShaped_holeArrow`), by the shape converse `rcShaped_of_arrowShape`: DT's split is
  arrow-shaped (`arrowShape_groundSplit`), typed under `tailCtx` (`typed_holeArrow`), and its
  guards are pairwise apart (`not_unifiable_holeGuards`: two numerals unify iff equal, a numeral
  `j < m` and `s^{m+1}(x₀)` never). It is not exhaustive (`not_exhaustiveAt_holeArrow`): no guard
  unifies with `sᵐ(z)` (`not_unifiable_numeral_holeGuard`). And it is no member
  (`not_arrowSequent_holeArrow`): a member passes the point/empty test `[−i(sᵐz)] ⊎ ∅`
  (`pSh_pointEmpty_of_arrowSequent_at`), against which it has no class
  (`not_shadowClassCount_one_arrowPair`).
- *The sequent tests, read at their points*: a test with a point is a sequent test
  (`placedTestsC_of_sequentTestPoint`), every sequent test has a point
  (`exists_sequentTestPoint`, by `arrowSequentTests_holds` and IC3 at N), and its verdicts are
  those of IC6's normal form `[−i(t)] ⊎ G`, `G` empty or an exhaustive disjoint family of consumers
  (`exists_pointConsumers`, by IC2 at N and F2's `psh_iff_of_erasedEquivalent`), as in IC6's proof.
- *Item 2* (`holeArrowPasses_holds`): against `[−i(t)] ⊎ G` the skeleton is the path point –
  `f_m` – consumers, so one trace shadow (`pSh_arrowPair`), and the closed instance `n ≠ m` of `t`
  is an instance of a guard of `f_m` (`exists_holeGuard_of_ne`), whose output `⋆` an exhaustive `G`
  covers: a correct saturated diagram (`exists_correctSaturated_arrowPair`).
- *Item 3* (`holeArrowFailsAt_holds`): against `[−i(sᵐz)] ⊎ G` there is no correct saturated
  diagram at all, whatever `G` (`not_correctSaturated_arrowPair_of_uncovered`), the obstruction of
  `not_shadowClassCount_one_arrowPair` with consumers: an edge from the point to an input ray would
  unify `sᵐ(z)` with a guard, so every edge joins an output to a consumer, and saturation then
  leaves no vertex anywhere.
- *Items 2 and 3 together* (`holeArrowVerdict_holds`): every sequent test is at `m` or has a point
  with a closed instance other than `m` (`pointAt_or_avoidsAt`: a numeral, or a tail `sⁿ(y)` with
  the instance `n + m + 1`); so a sequent test is passed iff it is not at `m`.
- *Item 4* (`noFiniteGabaritNat_holds`): the points of finitely many sequent tests have closed
  instances below one bound `B` (`exists_bound_of_placedTestsC`), and `f_B` passes them all.
- *Item 5, the contrast* (`finiteGabaritGen_holds`): at the generated types, the point/empty and
  point/discard tests at the values `genValues A` are `2 * (genValues A).length` sequent tests
  passed exactly by the members (`arrowSequent_iff_pointTests`).

**Source contract.** FC's study (#58 record 7411803118), §5, ll. 221–246, read from the copy in the
porter's notes, as `CaseTyped.Naturals.FiniteTests` cites it; and the Lean lemmas it names there:
`exists_correctSaturated_arrowPair`, `pSh_arrowPair` and `not_shadowClassCount_one_arrowPair`
(`CaseTyped.InternalCompleteness`, ll. 1489, 1580, 1599), `psh_iff_of_erasedEquivalent`
(`CaseTyped.ErasureInvariance`, l. 1302), `arrowSequentTests_holds` (`CaseTyped.Roles`, l. 707),
`arrowSequent_iff_pointTests` (`CaseTyped.Members`, l. 1353).

**What is not claimed.** As in `CaseTyped.Naturals.FiniteTests`: nothing under RJ's convention (a),
nothing about P4's extension, nothing beyond `⊢ N^⊥, 1` and the finite generated types (in
particular not FG's direction (⇐) at N's finite types), no minimality, and no closure of any gate.

**Choices made here.**
- *Item 3 is proved for every co-point*, not only for `∅`, the case FC cites: with consumers the
  argument of `not_shadowClassCount_one_arrowPair`, which takes any edge of a saturated diagram,
  does not carry over, so `not_correctSaturated_arrowPair_of_uncovered` reads the diagram vertex by
  vertex.
- *Non-membership is read from one test* (`not_arrowSequent_holeArrow`), with no choice, rather
  than through D1-a at N (`arrowSequent_iff_rcShaped_exhaustiveAt_nat`), which uses choice.
- *The bound of item 4* is `B + n + 1` along the list, by induction, with no maximum taken.
- *The contrast's list* is the point/empty tests followed by the point/discard tests, in the order
  of `genValues A`.

**Choice.** `~E` (`LocalisedStellar.ErasedEquivalent`) is defined through R00's classical erasure,
so every declaration whose statement mentions `SequentTestPoint`, `AvoidsAt` or `PointAt` depends on
`Classical.choice` through its statement: `placedTestsC_of_sequentTestPoint`,
`exists_sequentTestPoint`, `exists_pointConsumers`, `pointAt_or_avoidsAt`,
`exists_bound_of_placedTestsC`, `holeArrowPasses_holds`, `holeArrowFailsAt_holds` and
`holeArrowVerdict_holds`; `exists_pointConsumers` also uses it through F2's transfer and IC2.
`noFiniteGabaritNat_holds` uses it through item 2 and the bound, and `finiteGabaritGen_holds`
through `arrowSequent_iff_pointTests`. By the axiom probe, everything else rests on `propext` and
`Quot.sound` alone: item 1 and its lemmas, `occurs_holeArrow`, `plainTerm_of_rayRef_holeArrow` and
`not_correctSaturated_arrowPair_of_uncovered`.

**Ledger** (plan §4). Scope: naturals. Generated here: `holeArrowNonMember_holds`,
`holeArrowPasses_holds`, `holeArrowFailsAt_holds`, `holeArrowVerdict_holds` and
`noFiniteGabaritNat_holds` (G3.PM, given S0.* and S3.N), `finiteGabaritGen_holds` (G1.rel, given
S0.*). Support, proved: the hole arrow's guards (`holeGuards_getElem?_eq_some`,
`length_holeGuards`, `inT_holeGuard`, `not_unifiable_numeral_holeGuard`,
`not_unifiable_holeGuards`, `exists_holeGuard_of_ne`; S3.N), its rays (`holeGuard_of_rayRef`,
`output_of_rayRef_holeArrow`, `occurs_holeArrow`, `plainTerm_of_rayRef_holeArrow`; S0.sequent), its
typing (`typed_holeArrow`; S0.universe), its shape (`rcShaped_holeArrow`; S0.sequent), its coverage
(`not_exhaustiveAt_holeArrow`; S3.N) and its verdict at `m` against `∅`
(`not_arrowSequent_holeArrow`; S0.psh); the sequent tests with their points
(`placedTestsC_of_sequentTestPoint`, `exists_sequentTestPoint`; S0.sequent), their normal form
(`exists_pointConsumers`; S0.psh), the uncovered point with consumers
(`not_correctSaturated_arrowPair_of_uncovered`; S0.psh), the dichotomy (`pointAt_or_avoidsAt`;
S3.N) and the bound (`exists_bound_of_placedTestsC`; S3.N). The six targets of
`CaseTyped.Naturals.FiniteTests` are proved here.

**Imports.** `CaseTyped.Naturals.FiniteTests`, the specification;
`CaseTyped.Naturals.InternalCompletenessAt`, for N's values (`natValue`, `isValue_natValue`) and IC2
and IC3 at N (`copointsNat_holds`, `typeMembersNat_holds`), and through it
`CaseTyped.InternalCompleteness`' verdicts of an arrow against a point with consumers, F2's
transfer (`psh_iff_of_erasedEquivalent`) and `CaseTyped.Roles`' sequent tests; `CaseTyped.Members`,
for the point tests (`pSh_pointEmpty_of_arrowSequent_at`, `placedTestsC_of_pointEmptyTests`,
`placedTestsC_of_pointDiscardTests`, `arrowSequent_iff_pointTests`);
`CaseTyped.Naturals.SplitLemma`, for unification at N (`unifiable_numeral_numeral_iff`,
`unifiable_numeral_succIter_var_iff`), the
numerals under substitution (`subst_numeral`, `succIter_numeral`) and `tailCtx` with `inT_tail`. No
proof module of D1-a at N (`CaseTyped.Naturals.Members`) is needed, and no calibration module.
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

/-! ## The sequent tests of `⊢ N^⊥, 1`, read at their points

`arrowSequentTests` decomposes a sequent test as `P ⊎ (Q ⊎ ∅)`; IC3 at N reads `P` as a point
`[−i(t)]` up to `~E`, and IC2 at N reads `Q` as `∅` or an exhaustive disjoint family of consumers
`G` up to `~E`; F2's transfer (`psh_iff_of_erasedEquivalent`) moves every verdict to IC6's normal
form `[−i(t)] ⊎ G` (`pointConsumers`), as IC6's proof does. -/

/-- **The sequent tests with a point are sequent tests** (support; ledger S0.sequent;
`arrowSequentTests`): `SequentTestPoint` is `arrowSequentTests`' form, with a point read off `P`.
-/
theorem placedTestsC_of_sequentTestPoint (ha : κ a = some sortNat) (hb : κ b = some .one)
    {T : RawConstellation signature} {Γ : SortCtx natSignature} {t : Term signature}
    (hT : SequentTestPoint T Γ t) : placedTestsC κ (arrowPlacement a b) T := by
  obtain ⟨P, Q, hP, hQ, rfl, -, -⟩ := hT
  exact (arrowSequentTests_holds natSignature κ a b sortNat .one basesInhabited_nat ha hb _).mpr
    ⟨P, Q, hP, hQ, rfl⟩

/-- **Every sequent test of `⊢ N^⊥, 1` has a point** (support; ledger S0.sequent;
`arrowSequentTests`, IC3 at N): its `P` is, up to `~E`, a point `[−i(t)]`, `t ∈ T_N`
(`typeMembersNat_holds`). -/
theorem exists_sequentTestPoint (ha : κ a = some sortNat) (hb : κ b = some .one)
    {T : RawConstellation signature} (hT : placedTestsC κ (arrowPlacement a b) T) :
    ∃ Γ t, SequentTestPoint T Γ t := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ :=
    (arrowSequentTests_holds natSignature κ a b sortNat .one basesInhabited_nat ha hb T).mp hT
  obtain ⟨-, Γ, t, ht, hPE⟩ := (typeMembersNat_holds sortNat (rootSite 0) P).mp hP
  exact ⟨Γ, t, P, Q, hP, hQ, rfl, ht, hPE⟩

/-- **A sequent test with its point, in IC6's normal form** (support; ledger S0.psh; IC6's
reading of the sequent's tests): the co-point `Q` is `~E` to `∅` or to an exhaustive disjoint family
of consumers `G` (`copointsNat_holds`), so the test is `~E` to `[−i(t)] ⊎ G`, typed at `⊢ N^⊥, 1`,
and every typed constellation gets the same verdict against both (`psh_iff_of_erasedEquivalent`).
-/
theorem exists_pointConsumers (ha : κ a = some sortNat) (hb : κ b = some .one)
    {f : RawConstellation signature} (hfT : Typed natSignature (arrowLocation κ a b) f)
    {T : RawConstellation signature} {Γ : SortCtx natSignature} {t : Term signature}
    (hT : SequentTestPoint T Γ t) :
    ∃ G : GuardFamily natSignature, WellSortedFamily natSignature .one G ∧
      DisjointFamily natSignature G ∧ (G = [] ∨ ExhaustiveFamily natSignature .one G) ∧
      Typed natSignature (arrowLocation κ a b) (pointConsumers (rootSite 0) (rootSite 1) t G) ∧
      (PSh (arrowLocation κ a b) f T ↔
        PSh (arrowLocation κ a b) f (pointConsumers (rootSite 0) (rootSite 1) t G)) := by
  obtain ⟨P, Q, hP, hQ, rfl, ht, hPE⟩ := hT
  obtain ⟨hPU, -⟩ := (typeMembersNat_holds sortNat (rootSite 0) P).mp hP
  obtain ⟨hQT, hQ'⟩ := (copointsNat_holds .one (rootSite 1) Q).1.mp hQ
  obtain ⟨G, hGws, hGdisj, hGexh, hQE⟩ : ∃ G : GuardFamily natSignature,
      WellSortedFamily natSignature .one G ∧ DisjointFamily natSignature G ∧
        (G = [] ∨ ExhaustiveFamily natSignature .one G) ∧
        LocalisedStellar.ErasedEquivalent Q (familyConsumers (rootSite 1) G) := by
    rcases hQ' with hE | ⟨G, -, hws, hdisj, hexh, hE⟩
    · refine ⟨[], fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, .inl rfl, ?_⟩
      rw [familyConsumers_nil]
      exact hE
    · exact ⟨G, hws, hdisj, .inr hexh, hE⟩
  have hTE : LocalisedStellar.ErasedEquivalent
      (P.disjointUnion (Q.disjointUnion (emptyConstellation signature)))
      (pointConsumers (rootSite 0) (rootSite 1) t G) :=
    LocalisedStellar.erasedEquivalent_disjointUnion hPE
      ((LocalisedStellar.ErasedEquivalent.of_equivalent
        ⟨RawConstellation.disjointUnion_empty_right Q⟩).trans hQE)
  have hTty : Typed natSignature (arrowLocation κ a b)
      (P.disjointUnion (Q.disjointUnion (emptyConstellation signature))) :=
    typed_pairUnion (hPU.1.arrow_input ha hb)
      (typed_pairUnion (hQT.1.1.arrow_output ha hb) typed_empty)
  have hT'ty : Typed natSignature (arrowLocation κ a b)
      (pointConsumers (rootSite 0) (rootSite 1) t G) :=
    typed_pairUnion ((typed_point ht).arrow_input ha hb)
      ((typed_familyConsumers hGws).arrow_output ha hb)
  exact ⟨G, hGws, hGdisj, hGexh, hT'ty, psh_iff_of_erasedEquivalent hfT hTty hfT hT'ty
    (LocalisedStellar.ErasedEquivalent.refl f) hTE⟩

/-- **The hole arrow has a star at `m`** (support; ledger S0.sequent). No choice. -/
theorem occurs_holeArrow (m : Nat) : Occurs (holeArrow m) m :=
  occurs_groundSplit.mpr (by rw [length_holeGuards]; exact Nat.lt_succ_self m)

/-- **The hole arrow's payloads are plain** (support; ledger S0.sequent): its guards are terms of
`T_N`, and its outputs `⋆`. No choice. -/
theorem plainTerm_of_rayRef_holeArrow {m k p : Nat} {c : Bool} {ℓ : StableSite}
    {u : Term signature} (h : (holeArrow m).rayRef k p = some (LocalisedStellar.siteRay c ℓ u)) :
    PlainTerm u := by
  obtain ⟨g, hg, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_groundSplit.mp h
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact (inT_holeGuard hg).plainTerm
  · obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj he
    exact (InTWith.unit (S := natSignature) (V := fun _ _ => False)).plainTerm

/-! ## Item 2: the tests whose point has a closed instance other than `m` -/

/-- **`holeArrowPasses`, proved** (generated; ledger G3.PM, given S0.* and S3.N; FC §5, l. 232,
step 2: "Some guard covers that instance and gives a correct saturated diagram, so f_m passes"):
read in IC6's normal form `[−i(t)] ⊎ G` (`exists_pointConsumers`), the skeleton is the path point –
`f_m` – consumers, a tree, so every correct saturated diagram has one trace shadow
(`pSh_arrowPair`); and a correct one exists (`exists_correctSaturated_arrowPair`): the closed
instance `n ≠ m` of `t` is an instance of a guard of `f_m` (`exists_holeGuard_of_ne`), and that
star's output `⋆` is an instance of a guard of `G` when `G` is exhaustive. -/
theorem holeArrowPasses_holds : holeArrowPasses := by
  intro κ a b ha hb m T ⟨Γ, t, v, hT, ⟨θ, hθ, hv⟩, hvm⟩
  obtain ⟨hcti, hcto⟩ := arrowLocation_isCaseTyped ha hb
  have hfT := typed_holeArrow ha hb m
  have ht : InT natSignature Γ sortNat t := by
    obtain ⟨-, -, -, -, -, ht, -⟩ := hT
    exact ht
  obtain ⟨G, hGws, hGdisj, hGexh, hT'ty, hiff⟩ := exists_pointConsumers ha hb hfT hT
  refine hiff.mpr (pSh_arrowPair rootSite_zero_ne_one hcti hcto arrowShape_groundSplit
    ⟨hfT, _, supportBelow_groundSplit⟩ (rcShaped_holeArrow ha hb m).splits
    ⟨hT'ty, _, supportBelow_pointConsumers⟩ hGdisj (fun g hg => (hGws g hg).plainTerm)
    ht.plainTerm (fun _ _ _ h => plainTerm_of_rayRef_holeArrow h)
    (fun _ _ _ h => plainTerm_of_rayRef_holeArrow h) (occurs_holeArrow m) ?_)
  -- The closed instance `v` of the point is a numeral `n ≠ m`, covered by a guard of `f_m`.
  have hval : IsValue natSignature sortNat v := hv ▸ InTWith.subst ht fun y s hy => hθ y s hy.1
  obtain ⟨n, rfl⟩ := isValue_nat_iff.mp hval
  obtain ⟨k, c, hc, β, hβ⟩ := exists_holeGuard_of_ne fun h : n = m => hvm (congrArg numeral h)
  have h₀ : (holeArrow m).rayRef k 0 = some (LocalisedStellar.siteRay true (rootSite 0) c) :=
    rayRef_groundSplit.mpr ⟨c, hc, .inl ⟨rfl, rfl⟩⟩
  have h₁ :
      (holeArrow m).rayRef k 1 = some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) :=
    rayRef_groundSplit.mpr ⟨c, hc, .inr ⟨rfl, rfl⟩⟩
  refine exists_correctSaturated_arrowPair rootSite_zero_ne_one hcti hcto arrowShape_groundSplit
    ht.plainTerm (fun g hg => (hGws g hg).plainTerm) h₀ h₁ (plainTerm_of_rayRef_holeArrow h₀)
    (plainTerm_of_rayRef_holeArrow h₁) (α := θ) (β := β) (hv.trans hβ.symm) ?_
  -- Against consumers, `⋆` is covered by a guard of the exhaustive family.
  rcases hGexh with hG0 | hGexh
  · exact .inl hG0
  · obtain ⟨g, hg, γ, -, hγ⟩ := hGexh unitTerm InTWith.unit
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    exact .inr ⟨j, hj, γ, (Term.subst_of_ground
      (ground_of_isValue (InTWith.unit (S := natSignature) (V := fun _ _ => False))) β).trans
      hγ.symm⟩

/-! ## Item 3: the tests at the closed point `m`

`not_shadowClassCount_one_arrowPair` reads the co-point `∅`. With consumers, an edge may join an
output ray of the arrow to a consumer, so its argument, which takes any edge, does not carry over; a
saturated diagram is read vertex by vertex instead. -/

section Uncovered

variable {S : SortSignature} {L : Location S} {i o : StableSite} {f : RawConstellation signature}
  {x : Term signature} {G : GuardFamily S}

/-- **Against a point with consumers, an arrow none of whose input guards unifies with the point
has no correct saturated diagram** (support; ledger S0.psh; FC §5, l. 233, step 3), whatever the
consumers: `not_shadowClassCount_one_arrowPair`'s obstruction, with consumers. In a correct
diagram, no edge joins an input ray of `f` to the point's ray, since its equation would unify the
point with a guard; so every edge joins an output ray of `f` to a consumer. In a saturated diagram,
a vertex at a star of `f` uses its input ray, whose partner is the point's; a vertex at the point
uses its ray, whose partners are `f`'s input rays, `f` having a star; and a vertex at a consumer
uses its ray, at an edge whose other end is at a star of `f`. A diagram has a vertex. No choice. -/
theorem not_correctSaturated_arrowPair_of_uncovered (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hf : ArrowShape i o f) (hx : PlainTerm x)
    (hπ : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π) → PlainTerm π)
    (ht : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false o t) → PlainTerm t)
    (hG : ∀ g ∈ G, PlainTerm g.2) {k₀ : Nat} (hk₀ : Occurs f k₀)
    (hno : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π) →
      ¬ LocalisedStellar.Unifiable x π)
    (δ : PairDiagram L f (pointConsumers i o x G)) : ¬ δ.CorrectSaturated := by
  rintro ⟨hcor, hsat⟩
  obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hcor
  -- Every edge joins an output ray of `f` to a consumer's ray, one way round or the other.
  have hedge : ∀ e : Fin δ.graph.edgeCount,
      (δ.map.vertex (δ.map.endPort e false).vertex % 2 = 0 ∧
        (∃ t, f.rayRef (δ.map.vertex (δ.map.endPort e false).vertex / 2)
          (δ.map.endPort e false).position = some (LocalisedStellar.siteRay false o t)) ∧
        ∃ j, δ.map.vertex (δ.map.endPort e true).vertex = 4 * j + 3) ∨
      ((∃ j, δ.map.vertex (δ.map.endPort e false).vertex = 4 * j + 3) ∧
        δ.map.vertex (δ.map.endPort e true).vertex % 2 = 0 ∧
        ∃ t, f.rayRef (δ.map.vertex (δ.map.endPort e true).vertex / 2)
          (δ.map.endPort e true).position = some (LocalisedStellar.siteRay false o t)) := by
    intro e
    have hl := δ.rayRef_endPort e false
    have hr := δ.rayRef_endPort e true
    have hP : PartnerC L (pairUnion f (pointConsumers i o x G))
        (δ.map.vertex (δ.map.endPort e false).vertex) (δ.map.endPort e false).position
        (δ.map.vertex (δ.map.endPort e true).vertex) (δ.map.endPort e true).position :=
      ⟨_, _, hl, hr, (δ.map.edge e).link⟩
    rcases partnerC_arrowPair hio hf hP with ⟨hev, ⟨π, hπ'⟩, h1, h0⟩ | ⟨h1, h0, hev, π, hπ'⟩ |
        ⟨hev, hout, j, hj, -, -⟩ | ⟨⟨j, hj, -, -⟩, hev, hout⟩
    · exfalso
      rw [rayRef_arrowPair_of_even hev, hπ'] at hl
      rw [h1, h0, rayRef_arrowPair_point] at hr
      have heq := (δ.edgeHolds_iff_payloads (e := e) (Option.some.inj hl).symm
        (Option.some.inj hr).symm (hπ _ _ _ hπ') hx).mp (hξ e)
      exact hno _ _ _ hπ' ⟨_, _, heq.symm⟩
    · exfalso
      rw [h1, h0, rayRef_arrowPair_point] at hl
      rw [rayRef_arrowPair_of_even hev, hπ'] at hr
      have heq := (δ.edgeHolds_iff_payloads (e := e) (Option.some.inj hl).symm
        (Option.some.inj hr).symm hx (hπ _ _ _ hπ')).mp (hξ e)
      exact hno _ _ _ hπ' ⟨_, _, heq⟩
    · exact .inl ⟨hev, hout, j, hj⟩
    · exact .inr ⟨⟨j, hj⟩, hev, hout⟩
  -- No vertex is at a star of `f`: its input ray would end an edge.
  have hA : ∀ w : Fin δ.graph.vertexCount, δ.map.vertex w % 2 = 0 → False := by
    intro w hw
    have hocc : Occurs f (δ.map.vertex w / 2) := by
      rcases occurs_arrowPair (δ.map.vertexDefined w) with ⟨-, h⟩ | h1 | ⟨j, hj, -⟩
      · exact h
      · exfalso
        omega
      · exfalso
        omega
    obtain ⟨p, π, hp⟩ := hf.input _ hocc
    have hpart : HasPartner L (pairUnion f (pointConsumers i o x G)) (δ.map.vertex w) p := by
      have h := partnerC_arrowPair_input (G := G) (o := o) hcti hx hp (hπ _ _ _ hp)
      rw [show 2 * (δ.map.vertex w / 2) = δ.map.vertex w by omega] at h
      exact ⟨1, 0, h⟩
    obtain ⟨e, b, he⟩ := hsat ⟨w, p⟩ (LinkDiagram.linkable_of_hasPartner hpart)
    have hv : (δ.map.endPort e b).vertex = w := by rw [he]
    have hpos : (δ.map.endPort e b).position = p := by rw [he]
    cases b
    · rcases hedge e with ⟨-, ⟨t, hout⟩, -⟩ | ⟨⟨j, hj⟩, -, -⟩
      · rw [hv, hpos, hp] at hout
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hout)).1 (by decide)
      · rw [hv] at hj
        omega
    · rcases hedge e with ⟨-, -, j, hj⟩ | ⟨-, -, t, hout⟩
      · rw [hv] at hj
        omega
      · rw [hv, hpos, hp] at hout
        exact absurd (LocalisedStellar.siteRay_inj (Option.some.inj hout)).1 (by decide)
  -- No vertex is at the point: its ray would end an edge.
  have hB : ∀ w : Fin δ.graph.vertexCount, δ.map.vertex w = 1 → False := by
    intro w hw
    obtain ⟨p, π, hp⟩ := hf.input k₀ hk₀
    have hpart : HasPartner L (pairUnion f (pointConsumers i o x G)) (δ.map.vertex w) 0 := by
      rw [hw]
      exact ⟨2 * k₀, p, (partnerC_arrowPair_input (G := G) (o := o) hcti hx hp (hπ _ _ _ hp)).symm⟩
    obtain ⟨e, b, he⟩ := hsat ⟨w, 0⟩ (LinkDiagram.linkable_of_hasPartner hpart)
    have hv : (δ.map.endPort e b).vertex = w := by rw [he]
    cases b
    · rcases hedge e with ⟨hev, -, -⟩ | ⟨⟨j, hj⟩, -, -⟩
      · rw [hv, hw] at hev
        omega
      · rw [hv, hw] at hj
        omega
    · rcases hedge e with ⟨-, -, j, hj⟩ | ⟨-, hev, -⟩
      · rw [hv, hw] at hj
        omega
      · rw [hv, hw] at hev
        omega
  -- No vertex is at a consumer: the other end of its edge would be at a star of `f`.
  have hC : ∀ (w : Fin δ.graph.vertexCount) (j : Nat), δ.map.vertex w = 4 * j + 3 →
      j < G.length → False := by
    intro w j hw hj
    obtain ⟨q, t, hq⟩ := hf.output k₀ hk₀
    have hpart : HasPartner L (pairUnion f (pointConsumers i o x G)) (δ.map.vertex w) 0 := by
      rw [hw]
      exact ⟨2 * k₀, q, (partnerC_arrowPair_output (i := i) (x := x) hcto hq (ht _ _ _ hq) hj
        (hG _ (List.getElem_mem hj))).symm⟩
    obtain ⟨e, b, he⟩ := hsat ⟨w, 0⟩ (LinkDiagram.linkable_of_hasPartner hpart)
    have hv : (δ.map.endPort e b).vertex = w := by rw [he]
    cases b
    · rcases hedge e with ⟨hev, -, -⟩ | ⟨-, hev, -⟩
      · rw [hv, hw] at hev
        omega
      · exact hA _ hev
    · rcases hedge e with ⟨hev, -, -⟩ | ⟨-, hev, -⟩
      · exact hA _ hev
      · rw [hv, hw] at hev
        omega
  -- A diagram has a vertex.
  let v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
  rcases occurs_arrowPair (δ.map.vertexDefined v₀) with ⟨hev, -⟩ | h1 | ⟨j, hj, hjl⟩
  · exact hA v₀ hev
  · exact hB v₀ h1
  · exact hC v₀ j hj hjl

end Uncovered

/-- **`holeArrowFailsAt`, proved** (generated; ledger G3.PM, given S0.* and S3.N; FC §5, l. 233,
step 3: "Only [−i(s^m 0)] ⊎ Q is failed"): read in IC6's normal form `[−i(sᵐz)] ⊎ G`
(`exists_pointConsumers`), the pair has no correct saturated diagram, whatever `G`, since no guard
of `f_m` unifies with `sᵐ(z)` (`not_correctSaturated_arrowPair_of_uncovered`), so no shadow
class. -/
theorem holeArrowFailsAt_holds : holeArrowFailsAt := by
  intro κ a b ha hb m T ⟨Γ, hT⟩ hP
  obtain ⟨hcti, hcto⟩ := arrowLocation_isCaseTyped ha hb
  obtain ⟨G, hGws, -, -, -, hiff⟩ := exists_pointConsumers ha hb (typed_holeArrow ha hb m) hT
  obtain ⟨rep, hrep, -, -⟩ := (hiff.mp hP).2
  exact not_correctSaturated_arrowPair_of_uncovered rootSite_zero_ne_one hcti hcto
    arrowShape_groundSplit (isValue_iff_inT_none.mp (isValue_numeral m)).plainTerm
    (fun _ _ _ h => plainTerm_of_rayRef_holeArrow h)
    (fun _ _ _ h => plainTerm_of_rayRef_holeArrow h)
    (fun g hg => (hGws g hg).plainTerm) (occurs_holeArrow m)
    (fun _ _ _ h => not_unifiable_numeral_holeGuard (holeGuard_of_rayRef h)) _
    (hrep ⟨0, Nat.one_pos⟩)

/-! ## Item 2 and item 3 together: the verdict on every sequent test -/

/-- **A sequent test is at the closed point `m`, or its point has a closed instance other than `m`**
(support; ledger S3.N): its point is a numeral `n`, the test being at `m` when `n = m`, or a tail
`sⁿ(y)`, whose instance `n + m + 1` is not `m` (`inT_nat_iff`). Its proof uses no choice; its
statement reads `~E`, which does. -/
theorem pointAt_or_avoidsAt {T : RawConstellation signature} {Γ : SortCtx natSignature}
    {t : Term signature} (hT : SequentTestPoint T Γ t) (m : Nat) : PointAt m T ∨ AvoidsAt m T := by
  have ht : InT natSignature Γ sortNat t := by
    obtain ⟨-, -, -, -, -, ht, -⟩ := hT
    exact ht
  rcases inT_nat_iff.mp ht with ⟨n, rfl⟩ | ⟨n, y, hy, rfl⟩
  · rcases Nat.lt_trichotomy n m with hnm | rfl | hnm
    · exact .inr ⟨Γ, numeral n, numeral n, hT, instanceSet_numeral_iff.mpr rfl, fun h => by
        have := numeral_injective h
        omega⟩
    · exact .inl ⟨Γ, hT⟩
    · exact .inr ⟨Γ, numeral n, numeral n, hT, instanceSet_numeral_iff.mpr rfl, fun h => by
        have := numeral_injective h
        omega⟩
  · exact .inr ⟨Γ, _, numeral (n + (m + 1)), hT,
      (instanceSet_succIter_var_iff hy).mpr ⟨m + 1, rfl⟩, fun h => by
        have := numeral_injective h
        omega⟩

/-- **`holeArrowVerdict`, proved** (generated; ledger G3.PM, given S0.* and S3.N; FC §5, l. 233,
"Only [−i(s^m 0)] ⊎ Q is failed"): every sequent test has a point (`exists_sequentTestPoint`), and
is at `m` or has a point with a closed instance other than `m` (`pointAt_or_avoidsAt`); the first
are failed (`holeArrowFailsAt_holds`), the second passed (`holeArrowPasses_holds`). -/
theorem holeArrowVerdict_holds : holeArrowVerdict := by
  intro κ a b ha hb m T hT
  obtain ⟨Γ, t, hTP⟩ := exists_sequentTestPoint ha hb hT
  refine ⟨fun hP hAt => holeArrowFailsAt_holds κ a b ha hb m T hAt hP, fun hAt => ?_⟩
  rcases pointAt_or_avoidsAt hTP m with h | h
  · exact absurd h hAt
  · exact holeArrowPasses_holds κ a b ha hb m T h

/-! ## Item 4: no finite family of sequent tests certifies membership at `⊢ N^⊥, 1` -/

/-- **The points of finitely many sequent tests have closed instances below one bound** (support;
ledger S3.N; FC §5, l. 234: "A finite 𝒯₀ names finitely many closed numerals"): each test's point
has a closed instance (`CaseTyped.exists_value_of_inT_at`, with N's values), a numeral, and the list
is finite. By induction on the list. -/
theorem exists_bound_of_placedTestsC (ha : κ a = some sortNat) (hb : κ b = some .one) :
    ∀ l : List (RawConstellation signature), (∀ T ∈ l, placedTestsC κ (arrowPlacement a b) T) →
      ∃ B : Nat, ∀ T ∈ l, ∃ (Γ : SortCtx natSignature) (t : Term signature) (n : Nat), n < B ∧
        SequentTestPoint T Γ t ∧ InstanceSet natSignature Γ t (numeral n)
  | [], _ => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | T :: l, hl => by
    obtain ⟨B, hB⟩ := exists_bound_of_placedTestsC ha hb l fun T' h =>
      hl T' (List.mem_cons_of_mem _ h)
    obtain ⟨Γ, t, hTP⟩ := exists_sequentTestPoint ha hb (hl T List.mem_cons_self)
    have ht : InT natSignature Γ sortNat t := by
      obtain ⟨-, -, -, -, -, ht, -⟩ := hTP
      exact ht
    obtain ⟨v, hv, hu⟩ := CaseTyped.exists_value_of_inT_at isValue_natValue ht
    obtain ⟨n, rfl⟩ := isValue_nat_iff.mp hv
    refine ⟨B + n + 1, fun T' h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨Γ, t, n, by omega, hTP, instanceSet_of_unifiable isValue_natValue ht hv hu⟩
    · obtain ⟨Γ', t', n', hn', h1, h2⟩ := hB T' h'
      exact ⟨Γ', t', n', by omega, h1, h2⟩

/-- **`noFiniteGabaritNat`, proved** (generated; ledger G3.PM, given S0.* and S3.N; FC §5, l. 234,
step 4: "A finite 𝒯₀ names finitely many closed numerals, so some f_m passes it"): the points of the
list's tests have closed instances below a bound `B` (`exists_bound_of_placedTestsC`), so each
avoids `B`, and `f_B`, an R_c-shaped non-member (item 1), passes them all (item 2). -/
theorem noFiniteGabaritNat_holds : noFiniteGabaritNat := by
  intro κ a b ha hb l hl
  obtain ⟨B, hB⟩ := exists_bound_of_placedTestsC ha hb l hl
  refine ⟨holeArrow B, rcShaped_holeArrow ha hb B, not_arrowSequent_holeArrow ha hb B,
    fun T hT => ?_⟩
  obtain ⟨Γ, t, n, hn, hTP, hinst⟩ := hB T hT
  refine holeArrowPasses_holds κ a b ha hb B T ⟨Γ, t, numeral n, hTP, hinst, fun h => ?_⟩
  have := numeral_injective h
  omega

/-! ## Item 5: the contrast at the finite generated types -/

/-- **`finiteGabaritGen`, proved** (generated; ledger G1.rel, given S0.*; FC §5, l. 226; FC §2, R2,
l. 105): the list of the point/empty tests `[−i(c)] ⊎ ∅` and the point/discard tests
`[−i(c)] ⊎ ε`, `c` running over `genValues A`, has `2 * (genValues A).length` tests, all of the
sequent (`placedTestsC_of_pointEmptyTests`, `placedTestsC_of_pointDiscardTests`), and is passed
exactly by the members (`arrowSequent_iff_pointTests`), `genValues A` listing the closed values of
`A` (`mem_genValues_iff`). -/
theorem finiteGabaritGen_holds : finiteGabaritGen := by
  intro κ a b A B ha hb
  refine ⟨(genValues A).map (fun c => pointConsumers (rootSite 0) (rootSite 1) c
      ([] : GuardFamily genSignature)) ++
    (genValues A).map (fun c => pointConsumers (rootSite 0) (rootSite 1) c
      [((fun _ => none : SortCtx genSignature), X)]), ?_, ?_, fun f => ?_⟩
  · rw [List.length_append, List.length_map, List.length_map]
    omega
  · intro T hT
    rcases List.mem_append.mp hT with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact placedTestsC_of_pointEmptyTests ha hb ⟨c, mem_genValues_iff.mp hc, rfl⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact placedTestsC_of_pointDiscardTests ha hb ⟨c, mem_genValues_iff.mp hc, rfl⟩
  · rw [arrowSequent_iff_pointTests ha hb]
    constructor
    · rintro ⟨hemp, hdis⟩ T hT
      rcases List.mem_append.mp hT with h | h
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        exact hemp _ ⟨c, mem_genValues_iff.mp hc, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        exact hdis _ ⟨c, mem_genValues_iff.mp hc, rfl⟩
    · intro h
      refine ⟨fun T ⟨c, hc, hT⟩ => h T ?_, fun T ⟨c, hc, hT⟩ => h T ?_⟩
      · subst hT
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c, mem_genValues_iff.mpr hc, rfl⟩)
      · subst hT
        exact List.mem_append_right _ (List.mem_map.mpr ⟨c, mem_genValues_iff.mpr hc, rfl⟩)

end FiniteTests

end TranscendentalSyntax.MLL.CaseTyped.Naturals
