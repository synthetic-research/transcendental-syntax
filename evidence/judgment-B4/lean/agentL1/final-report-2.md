# Agent L1 report, phase 2: D4 steps 6–8 and D4Statement (#58 C3, review 29)

The branch is `research/c3-r00-separation` in the worktree `/root/research-worktrees/transcendental-syntax/c3-r00-separation`. It is 3 commits ahead of your push at ff46274, committed locally and not pushed.

## 0. Answers in brief

- **`D4Statement` is proved in full: `theorem d4 : D4Statement`** [Lean research]. Its axioms are `[propext, Classical.choice, Quot.sound]`.
- **Each step is proved as it was stated, and none is weakened.**
  - Step 6 is `copy_payloads : D4PayloadStatement`.
  - Step 7 is `copy_signs : D4SignStatement`.
  - Step 8 is `counitCocomm_unique` and `commParComonoid_unique`, which are the last two clauses of `D4Statement` exactly.
- **The statements are the ones you verified.** `Probe/R00Statements.lean` (`D4Statement`, `CounitCocomm`, `CommParComonoid`) and the step statements in `Probe/ReusableShape.lean` are unchanged since ff46274. The only change to ReusableShape is a header comment.
- **No step was false and none had a gap.** All eight of D's steps are now formalised.
- **Two route differences in step 8** (§2):
  - ε's stars each hold one leaf. This comes from the counit law's partition, not from D's count.
  - Uniqueness up to ~E under (i) is made explicit through Fact 0. D's text gives only the ~ps part.

## 1. Results

Every `#print axioms` below gives `[propext, Classical.choice, Quot.sound]`. That covers:
- this phase: `d4`, `copy_payloads`, `copy_signs`, `counitCocomm_unique`, `commParComonoid_unique`, `commParComonoid_noPlain`, `counit_discrete`, `starPartition_copy_iff`, `erasePlain_eq_self`;
- phase 1, re-checked: `d4_proved`, `d4_forward`, `d2a`, `d2b`, `d2bStrong`, `d2_admissible`, `fact0`, `shapedOfAdmissible`, `copy_noTensor`, `copy_triples`.

These elaborate: `example : D4Statement := d4`, `example : D4PayloadStatement := copy_payloads`, `example : D4SignStatement := copy_signs`.

**Step 6, `copy_payloads : D4PayloadStatement`** (`Probe/ReusablePayloads.lean`):
```lean
∀ hMGU A (δ ε : RawConstellation signature), CounitCocomm hMGU A δ ε → ∀ π, π ∈ A.leafRoutes →
  (∃ x, ∀ i, i < 3 → payloadAt δ (placedSign (copyPlacement A)) (.address (i, π)) = .var x) ∧
    ∃ w, payloadAt ε (placedSign (discardPlacement A)) (.address (0, π)) = .var w
```
General lemmas used:
- `exists_origin_payload_frozen`: a site ray of a frozen contraction has an origin ray in its component, with payload `t` under `principalSubst hMGU H a.1`.
- `principalSubst_ne_of_free`:
  ```lean
  (H : SolvableForest R B N) (hi : (R i).isSome) (hzx : z₀ ≠ x₀)
  (hfree : ∀ p x c y, R.rayRef i p = some x → R.rayRef c.1 c.2 = some y →
    (Dual B x y ∨ Dual B y x) → ¬ x.HasVar z₀) :
  principalSubst hMGU H i z₀ ≠ principalSubst hMGU H i x₀
  ```
- `counit_composite_payload`, `counit_cocomm_payloads`, `counit_chain`.

**Step 7, `copy_signs : D4SignStatement`**, which is `∀ hMGU A δ ε, CounitCocomm hMGU A δ ε → IsNegPar A`. The core lemma is `not_two_positive_var`:
```lean
(hΘ : PlacedApart Θ) (hne : Θ ≠ []) (ha : IsAdmissibleArrow Θ Ψ) (hℓ : ℓ' ≠ ℓ)
(hr : Ψ.rayRef k p = some (siteRay true ℓ (.var z)))
(hr' : Ψ.rayRef k p' = some (siteRay true ℓ' (.var z))) : False
```
Two supporting lemmas:
- `value_of_patterned_adm`: main's `value_of_patterned`, for admissible members.
- `isNegPar_of`: `tensorCount A = 0 → (∀ π ∈ A.leafRoutes, isNegativeRoute A π = true) → IsNegPar A`.

**Step 8** (`Probe/ReusableUniqueness.lean`):
```lean
theorem counitCocomm_unique (h : CounitCocomm hMGU A δ ε) :
    ErasedEquivalent δ (copyArrow A) ∧ ErasedEquivalent ε (discardArrow A)
theorem commParComonoid_unique (h : CommParComonoid hMGU A δ ε) :
    PlainSiteEquivalent δ (copyArrow A) ∧ PlainSiteEquivalent ε (discardArrow A)
```
Lemmas, each under `CounitCocomm` unless marked otherwise:
- `starPartition_copy_iff`: `starPartition δ (placedSign (copyPlacement A)) x y ↔ ∃ π ∈ A.leafRoutes, InTriple π x ∧ InTriple π y`.
- `starPartition_discard_iff`: `starPartition ε (placedSign (discardPlacement A)) x y ↔ x = y ∧ placedSites (discardPlacement A) x`.
- `counit_reach`: in the counit law's cut union, star `4k₀` (the triple of π) reaches star `2m+1` (a star of ε holding π@0) through the wire of π.
- `counit_discrete`.
- `commParComonoid_noPlain`, under `CommParComonoid`: `(∀ k p x, δ.rayRef k p = some x → ¬ PlainTerm x) ∧ (same for ε)`.
- `counit_composite_noPlain`: `PlainSiteEquivalent C (rootIdent A) → ∀ k p y, C.rayRef k p = some y → ¬ PlainTerm y`.
- `counit_plain_composite`.
- `erasePlain_eq_self`: `(∀ k p x, Φ.rayRef k p = some x → ¬ PlainTerm x) → erasePlain Φ = Φ`.

**D4, `d4 : D4Statement`**:
```lean
∀ hMGU A, ((∃ δ ε, CounitCocomm hMGU A δ ε) ↔ IsNegPar A) ∧
  ((∃ δ ε, CommParComonoid hMGU A δ ε) ↔ IsNegPar A) ∧
  (∀ δ ε, CounitCocomm hMGU A δ ε → ErasedEquivalent δ (copyArrow A) ∧ ErasedEquivalent ε (discardArrow A)) ∧
  (∀ δ ε, CommParComonoid hMGU A δ ε → PlainSiteEquivalent δ (copyArrow A) ∧ PlainSiteEquivalent ε (discardArrow A))
```
It is assembled from `copy_signs`, `d4_proved`, `d4_forward`, `counitCocomm_of_commParComonoid` and the two uniqueness theorems.

## 2. Divergences

**Statements.** Nothing new this phase. D writes "unique up to ~ps". The frozen `D4Statement` reads this as ~E under (i) and ~ps under (ii), and that is what is proved. I did not examine whether (i) alone forces ~ps [to do, optional].

**Proof routes**
1. **Step 6 follows D's route**, in my letters: z at in = π@0, x at a = π@1, y at b = π@2.
   - The composite's block {π@0, π@1} is a variant of the identity's (X, X), so zθ = xθ is one variable, and z and x are variables.
   - Cocommutativity gives ν with ν z = z, y = ν x and x = ν y.
   - If z ≠ x, then z is in no linked ray of the triple's star, and θ separates z from x (`principalSubst_ne_of_free`, through main's `exists_factor_principalSubst`). So z = x, and then y = z.
   - Along the wire, ε's payload goes to θ y, a variable.
2. **Step 7 uses D's test, built by main's `exists_patternedTest`** rather than `oneRay_test`.
   - The ground pattern is l·r at π@1 and r elsewhere, so the test has −a(i·(l·r)) and −b(i·r), with variable payloads where the member's leaves are negative.
   - Instead of "the tree is unsolvable", the proof goes through admissibility. The union is a one-class tree (`placed_test_oneClassTree`), so a family solves every link, and the shared variable would have to take both values.
3. **Step 8, ε's stars hold one leaf each** (`counit_discrete`). This is not D's count of p + 1 stars. A star of ε holding π@0 and π'@0 would join the triples of π and π' through the wires. That puts π@0 and π'@0 in one block of the composite, but the identity's blocks are {π@0, π@1}, so π' = π.
4. **Step 8, uniqueness up to ~E** goes through Fact 0 (`erasedEquivalent_iff_blocks`):
   - the partitions are the triples and the single leaves, for the pair and for the canonical pair, which satisfies (i) by step 7 and `d4_proved`;
   - the blocks are variants, with one variable per block by step 6 (`exists_perm_var`).
5. **Step 8, up to ~ps**, is D's "id has no plain rays, so δ and ε have none".
   - A plain ray of δ or ε is a free ray of its component of the cut (main's `contracted_star_rays`), and stays unfrozen.
   - So it is a ray of the composite up to renaming, and the composite is ~ps `rootIdent`, which has only site rays.
   - The canonical pair has no plain rays by the same lemma applied to `d4_forward`. Then `erasePlain_eq_self` turns ~E into ~ps.

## 3. Remainder

Nothing in `D4Statement` remains, and both D2 and D4 are proved in full. Not formalised, and outside the task:
- D's consequence that the class is closed under isomorphism;
- whether ~ps uniqueness holds under (i) alone.

## 4. Supporting definitions

- **ReusablePayloads:**
  - `discardRel`, an abbrev for the relocation to root 3;
  - lemmas `mem_cutWirePairs_iff`, `counit_wire`, `discardRel_moves`, `discardRel_map`, `leafSign_discard`, `payloadAt_ofPairs`, `rename_eq_var`, `eq_var_of_subst_eq_var`, `rootIdent_isAdmissibleArrow`, `counit_composite_isAdmissibleArrow`, `leaf_ident`, `leaf_copy`, `relocate_holds_payload`, `cutSites_high`.
- **ReusableUniqueness:**
  - `InTriple π x`, the disjunction x = π@0, π@1 or π@2;
  - `inTriple_address`, `copy_star_triple`, `discard_leaf`;
  - `decide_true_of`, so that `decide` works whatever its instance;
  - `exists_perm_var`.
- No new definition enters a statement.
- I updated the stale "not proved" notes in the headers of ReusableAssembly, ReusableShape and ReusableObjects. They now point to where steps 6–8 are proved.

## 5. Branch state

HEAD is 7d5beff: 14 commits from c00059e, and 3 ahead of origin's ff46274.
- 33446d4 D4 step 6, the payloads
- 86f8b23 D4 step 7, the signs
- 7d5beff D4 step 8, the uniqueness, and D4 in full (with the header updates)

**Final build** at 7d5beff: `lake build TranscendentalSyntax Calibration Experiments Probe` gives `Build completed successfully (592 jobs)`, with no warnings or errors. `lake build Probe` gives 376 jobs. There is no `sorry`, `admit`, `native_decide` or new `axiom`. The worktree is clean, and `.scratch/` is deleted.

Files under `/root/research-worktrees/transcendental-syntax/c3-r00-separation/Probe/`:

| File | Lines |
|---|---|
| R00Statements.lean | 207 |
| SeparationTerms.lean | 340 |
| AdmissibleShape.lean | 419 |
| PayloadTrees.lean | 546 |
| AdmissibleSeparation.lean | 949 |
| ReusableShape.lean | 806 |
| ReusableObjects.lean | 2148 |
| ReusableAssembly.lean | 51 |
| ReusablePayloads.lean (new) | 694 |
| ReusableUniqueness.lean (new) | 402 |
| **Total** | **6562** |

## 6. Slips

1. **One `sed -i`** on my own `Probe/ReusablePayloads.lean`, to fix a proof term in step 6.
2. **Scratch files** in my worktree's `.scratch/`, both deleted at the end:
   - `Axioms.lean`, written with the Write tool;
   - `d-record.md`, the output of a read-only `gh api` call for #58 comment 7224838632, saved with a shell `>` redirect.
3. **Read-only reads outside my worktree:**
   - In your scratchpad: the brief, `agentL1/final-report-1.md`, and the copy of D's report at `agentH/ref/agentD/final-report.md`, read for D's step 8.
   - A grep of the Lean toolchain's `Init/SimpLemmas.lean` and an `ls` of `~/.elan/toolchains`.
4. **Builds:** `lake build` of `Probe.ReusablePayloads`, `Probe.ReusableAssembly` and `Probe`, then the whole branch. Each was the only build running.
5. **Nothing else.**
   - No Python and no heredocs.
   - No forks, and no Agent or SendMessage calls.
   - Nothing ran in `/root/synthetic/transcendental-syntax`, and every Bash command began with the `cd … || exit 1` line.
   - No push, amend or rebase, and no GitHub writes.
