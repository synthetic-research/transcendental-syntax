import Experiments.CaseTyped.Naturals.UnaryArrows
import Experiments.CaseTyped.ArrowQuotient

/-!
# R_c⁺ with N: doubling is computed by no case-defined arrow and no member, stated

The case-typed regime R_c⁺ (#58, question I, P3's recursion boundary) is an experimental alternative
in the blueprint's sense (role X): semantics that the sources do not define, not ES2022 as printed;
(c) stays the established reconstruction in the main library. This module states, for review before
any proof, the doubling obstruction at `N`, at P3's recursion boundary: the review of #560 asks for
it (7404343201, item 6: "For recursion, test closure under iteration of successor as an independent
NNO obstruction/target; the mere presence of N is not a recursion theorem"), and so does a review
that the user shared on 2026-12-04, not posted on GitHub ("Prove the doubling obstruction").
Doubling, `n ↦ 2n = sⁿ(n)`, iterates the successor `n` times from `n`; it is the fold of the algebra
`[z, s ∘ s]` (IK report ll. 414 and 418). Statement first: this module holds every target as a `def
… : Prop`, **with no proof**. The statements were committed before any proof; the three targets are
now proved, each in full, in `CaseTyped.Naturals.DoublingObstructionProofs`.

**What it states.** Each is a target, proved as `X_holds`, at N's signature `natSignature`, every
sort of which has a closed value (`basesInhabited_nat`), for the object `N`.
1. `doublingNotUnaryNormalForm`: doubling's graph, `sⁿ(z) ↦ s²ⁿ(z)` on the closed values
   (`Fixtures.doublingGraph`), has not A2's shape (`IsUnaryNormalForm`): from some `k` on, A2's
   shape into `N` is a constant or a translation (`IsUnaryNormalForm.tail_nat`), and `2(k + n)` is
   neither.
2. `doublingNoCaseArrow`: no case-defined arrow `N → N`, at any assignment of `N` to its two atoms,
   has doubling's graph as its relation; so no class `N → N` of the owner's category at `N` has it
   as its relation, where Result S holds.
3. `doublingNoMember`: no member of `⊢ N^⊥, N`, R_c-admissible or not, at any assignment of `N` to
   its two atoms, has doubling's graph as its relation.

**Which category and which equality.** The owner's category at `natSignature`: its hom-type
`ArrowQuotientHom` at `N` (#531's `NatHom`, by `rfl`), and the relation of a class
(`ArrowQuotientHom.rel`), where Result S holds (`arrowQuotientSeparationAt`); the case-defined
arrows and the members of `⊢ N^⊥, N` at every assignment `κ` with `κ n = some N` and
`κ t = some N`, read by their relations (`ArrowRel`). Equalities of relations between closed terms.

**Which hypothesis each statement takes.** None beyond the typing of the two atoms, and Result S
for the classes: N's signature is fixed, and its sorts have closed values. No `HMGU`, no sort
oracle and no code: no composite enters.

**Source contract.**
- The review of #560 (7404343201), item 6, quoted above; the review that the user shared on
  2026-12-04, not posted on GitHub: "Prove the doubling obstruction and investigate parity and
  doubling through actual recursive executions", of which this module is the obstruction only.
- IK report §1.2, ll. 192–199, Theorem A2: "(a) Every arrow is ~ps [sⁱ(0) ↦ b_i (i < k)] ⊎
  [s^k(x) ↦ t(x)], with b_i ∈ V_B and vars(t) ⊆ {x}"; l. 198, "M(N, N): the finitely patterned
  maps, constant or n ↦ n + d (d ∈ ℤ) from some k on"; l. 82, "Parity, 2n, ⌊n/2⌋ and m + n are not
  in it"; l. 107, "non-finitely-patterned maps such as doubling, halving and the triangular root,
  for carriers with N components"; l. 414, "the folds fold_α(n) = α_sⁿ(α_z), for algebras
  α : 1 + X → X in M_c^N"; l. 418, "The folds include doubling … None is finitely patterned".
  Read-only in the Gate 0 notes (reports/IK-final-report.md).
- `CaseTyped.Naturals.Parity`'s route for parity (`parity_no_caseArrow`, `parityNoMember_holds`,
  through `isUnaryNormalForm_of_functionalMember`), which the proofs follow; A2
  (`CaseTyped.Naturals.UnaryArrows`: `arrowsOutOfNat_holds`, `IsUnaryNormalForm`,
  `IsUnaryNormalForm.tail_nat`).

**What is not claimed.**
- No closure of D1, P3 or C3; no recursion principle, natural numbers object or initial algebra,
  nor their failure in general: only that doubling is the relation of no case-defined arrow and of
  no member. The algebra equation `h ∘ [z, s] ≃_c [z, s ∘ s] ∘ (1 + h)` is not stated.
- Nothing about P4's extension E-rec, whose members may compute doubling: the statements are about
  the members of `⊢ N^⊥, N` in R_c⁺ with N.
- That doubling is no function of PM: that is `not_isPMFunction_doublingGraph`'s, a calibration
  (`CaseTyped.Naturals.PMCalibration`), which no module imports.
- Anything about halving, addition or the actual executions of a recursion.

**Reading choices.**
- *Doubling's graph is `Fixtures.doublingGraph`* (`CaseTyped.Naturals.Targets`),
  `∃ n, x = numeral n ∧ y = numeral (2 * n)`, written like `parityGraph`: the relation that the
  brief names `doublingGraph` exists on main with this content, as the data of `fixtureNotPM`, so it
  is read, not defined again.
- *Stated on the relation*, as `parityNoMember` is: what a member computes is its relation.
- *At every typing*: the atoms `n` and `t` at any assignment `κ` of `N`, as `parityNoMember`; the
  classes at the owner's fixed typing.

**Choice.** By the axiom probe, the three statements use no `Classical.choice`:
`doublingNotUnaryNormalForm` rests on `propext` alone, `doublingNoCaseArrow` and `doublingNoMember`
on `propext` and `Quot.sound`. Their proofs say what they use.

**Ledger** (plan §4). Scope: naturals. Targets (generated, lean proved, each by its `X_holds`):
`doublingNotUnaryNormalForm`, `doublingNoCaseArrow` and `doublingNoMember` (G3.noinit, its second
result, the initial algebra, given S0.* and S3.N).

**Imports.** `CaseTyped.Naturals.UnaryArrows`, for A2's shape (`IsUnaryNormalForm`), and through it
the naturals' targets (`Fixtures.doublingGraph`, `sortNat`, `numeral`); `CaseTyped.ArrowQuotient`,
for the owner's hom-type and Result S (`ArrowQuotientHom`, `ArrowQuotientHom.rel`,
`arrowQuotientSeparationAt`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace DoublingObstruction

/-- **The statement: doubling's graph has not A2's shape** (target, proved in
`CaseTyped.Naturals.DoublingObstructionProofs`: `doublingNotUnaryNormalForm_holds`; ledger
G3.noinit, given S0.* and S3.N; IK report l. 198, "M(N, N): the finitely patterned maps, constant
or n ↦ n + d (d ∈ ℤ) from some k on"; l. 82, "2n … not in it"): `Fixtures.doublingGraph`,
`sⁿ(z) ↦ s²ⁿ(z)` on the closed values, is not `IsUnaryNormalForm sortNat`. From some `k` on, A2's
shape into `N` sends `k + n` to a constant `c` or to `c + n` (`IsUnaryNormalForm.tail_nat`). A
constant would give `2k = c = 2k + 2`, at `n = 0` and `n = 1`; a translation, `2k = c` at `n = 0`
and `2k + 2 = c + 1` at `n = 1`. -/
def doublingNotUnaryNormalForm : Prop :=
  ¬ IsUnaryNormalForm sortNat Fixtures.doublingGraph

/-- **The statement: no case-defined arrow `N → N` computes doubling** (target, proved in
`CaseTyped.Naturals.DoublingObstructionProofs`: `doublingNoCaseArrow_holds`; ledger G3.noinit,
given S0.* and S3.N; the review of #560, 7404343201, item 6), at N's signature:
1. *on representatives*: at every assignment `κ` of `N` to the atoms `n` and `t`, the relation of
   no case-defined arrow from `n` to `t` is doubling's graph;
2. *on the classes*: in the owner's category at `N`, where Result S holds, no class `N → N` has
   doubling's graph as its relation.
By A2 alone (`arrowsOutOfNat`), as `parity_no_caseArrow` for parity; `doublingNoMember` is the
obstruction on every member. -/
def doublingNoCaseArrow : Prop :=
  (∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat), κ n = some sortNat →
    κ t = some sortNat → ∀ g, CaseArrow κ n t g →
      ¬ ∀ x y, ArrowRel natSignature (arrowLocation κ n t) (rootSite 0) (rootSite 1) g x y ↔
        Fixtures.doublingGraph x y) ∧
    ∀ (hs : arrowQuotientSeparationAt natSignature) (p : ArrowQuotientHom sortNat sortNat),
      ¬ ∀ x y, ArrowQuotientHom.rel hs p x y ↔ Fixtures.doublingGraph x y

/-- **The statement: no member computes doubling** (target, proved in
`CaseTyped.Naturals.DoublingObstructionProofs`: `doublingNoMember_holds`; ledger G3.noinit, its
second result, the initial algebra, given S0.* and S3.N; the review of #560, 7404343201, item 6;
the review that the user shared on 2026-12-04, "Prove the doubling obstruction"), at N's
signature: at every assignment `κ` of `N` to the atoms `n` and `t`, the relation of a member of
`⊢ N^⊥, N`, R_c-admissible or not, is never doubling's graph. Its route is parity's
(`parityNoMember`): a member with doubling's graph would have a functional relation, so A2's shape,
through D1-a and semantic determinacy at N (`isUnaryNormalForm_of_functionalMember`), which
doubling's graph has not. -/
def doublingNoMember : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (n t : Nat), κ n = some sortNat →
    κ t = some sortNat → ∀ h, arrowSequent κ n t h →
      ¬ ∀ x y, ArrowRel natSignature (arrowLocation κ n t) (rootSite 0) (rootSite 1) h x y ↔
        Fixtures.doublingGraph x y

end DoublingObstruction

end TranscendentalSyntax.MLL.CaseTyped.Naturals
