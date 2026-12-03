import Experiments.CaseTyped.CentralFixtures

/-!
# R_c⁺: the central fixtures' statement about every modulus, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the one statement of
`CaseTyped.CentralFixtures` that is about every modulus and about no table,
`centralFixtures_doubleZeros`, by its `_holds` theorem. The fixtures are proved in
`CaseTyped.CentralFixtureCalibration`, which reads this count at #544's tables `torsion m`. No
existing module or statement changes.

**What it proves.** `centralFixtures_doubleZeros_holds`: for every positive modulus `m`, the
numbers below `m` that `2x = 0` holds of in `Z/m` are `0`, and `m / 2` when `m` is even; listed
without repetition, there are `gcd(2, m)` of them. *An equality of counts.* It rests on
`CentralFixtures.doubleZero_iff`: below `m`, `2x = 0` holds in `Z/m` iff `x = 0` or `2x = m`, read
on the remainder of `2x` by `m`, which is `2x` when `2x < m` and `2x − m` otherwise.

**Source contract.** The review of #544 (review 6172458328), item 5, l. 13: "The torsion fixture
satisfies both validation predicates and its laws reduce to 2z=0 over any modulus; the general
positive-modulus count gcd(2,m) is a useful short follow-up." #540's `CentralLaws.EqMod`, the
congruence of two integers modulo `m`.

**What is not claimed.**
- That `Z/m` is a field, or a rank or nullity argument: the count is read on remainders.
- Anything at `m = 0`, which the statement excludes: there no number is below `m`.
- Anything about tables; the reading as the elements of order dividing 2 in the group `Z/m` is
  [hand].

**Choices made here.** The list is written out, `[0, m / 2]` or `[0]`, rather than filtered from
the numbers below `m`, so that its length is read off; `gcd(2, m)` is read through `Nat.gcd_rec`
on the remainder of `m` by 2.

**Choice.** No declaration of this module uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Generated: `centralFixtures_doubleZeros_holds`, with its
statement's row, which is now proved (G1.rel, given L.encoding). Support:
`CentralFixtures.doubleZero_iff` (L.encoding; proved).

**Imports.** `CaseTyped.CentralFixtures`, for the statement and, through it, #540's `EqMod`. No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

namespace CentralFixtures

/-- **`2x = 0` in `Z/m`, below `m`** (support; ledger L.encoding): for `x < m`, the congruence
`2x = 0` modulo `m` holds iff `x = 0` or `2x = m`. The remainder of `2x` is `2x` when `2x < m`,
and `2x − m` otherwise. No axiom of choice. -/
theorem doubleZero_iff {m x : Nat} (hx : x < m) :
    CentralLaws.EqMod m (2 * (x : Int)) 0 ↔ x = 0 ∨ 2 * x = m := by
  have hcast : 2 * (x : Int) = ((2 * x : Nat) : Int) := by omega
  show 2 * (x : Int) % (m : Int) = 0 % (m : Int) ↔ _
  rw [Int.zero_emod, hcast, ← Int.natCast_emod]
  constructor
  · intro h
    have h' : (2 * x) % m = 0 := by omega
    by_cases hlt : 2 * x < m
    · rw [Nat.mod_eq_of_lt hlt] at h'
      omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)] at h'
      omega
  · rintro (h | h)
    · subst h
      rfl
    · rw [h, Nat.mod_self]
      rfl

end CentralFixtures

/-- **(d) The numbers below `m` that `2x = 0` holds of in `Z/m` are `gcd(2, m)`, proved**
(generated; ledger G1.rel, given L.encoding; the review of #544, item 5):
`centralFixtures_doubleZeros`. The list is `[0, m / 2]` when `m` is even and `[0]` when it is
odd, by `CentralFixtures.doubleZero_iff`; and `gcd(2, m)` is `gcd(m mod 2, 2)`, which is `2` or
`1`. No axiom of choice. -/
theorem centralFixtures_doubleZeros_holds : centralFixtures_doubleZeros := by
  intro m hm
  by_cases he : m % 2 = 0
  · refine ⟨[0, m / 2], ?_, ?_, fun x => ?_⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_,
        List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
      have := List.mem_singleton.mp h
      omega
    · rw [Nat.gcd_rec, he, Nat.gcd_zero_left]
      rfl
    · constructor
      · intro h
        rcases List.mem_cons.mp h with h | h
        · exact ⟨by omega, (CentralFixtures.doubleZero_iff (by omega)).mpr (.inl h)⟩
        · have h := List.mem_singleton.mp h
          exact ⟨by omega, (CentralFixtures.doubleZero_iff (by omega)).mpr (.inr (by omega))⟩
      · rintro ⟨hx, h⟩
        rcases (CentralFixtures.doubleZero_iff hx).mp h with h | h
        · exact List.mem_cons.mpr (.inl h)
        · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by omega)))
  · refine ⟨[0], List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_, fun x => ?_⟩
    · have h1 : m % 2 = 1 := by omega
      rw [Nat.gcd_rec, h1, Nat.gcd_one_left]
      rfl
    · constructor
      · intro h
        have h := List.mem_singleton.mp h
        exact ⟨by omega, (CentralFixtures.doubleZero_iff (by omega)).mpr (.inl h)⟩
      · rintro ⟨hx, h⟩
        rcases (CentralFixtures.doubleZero_iff hx).mp h with h | h
        · exact List.mem_singleton.mpr h
        · omega

end TranscendentalSyntax.MLL.CaseTyped
