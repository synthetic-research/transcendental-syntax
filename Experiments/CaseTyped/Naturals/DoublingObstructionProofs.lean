import Experiments.CaseTyped.Naturals.DoublingObstruction
import Experiments.CaseTyped.Naturals.Parity
import Experiments.CaseTyped.ArrowQuotientProofs

/-!
# R_c⁺ with N: doubling is computed by no case-defined arrow and no member, proved

The case-typed regime R_c⁺ (#58, question I, P3's recursion boundary) is an experimental alternative
in the blueprint's sense (role X): semantics that the sources do not define, not ES2022 as printed;
(c) stays the established reconstruction in the main library. This module proves the targets of
`CaseTyped.Naturals.DoublingObstruction` at N's signature, by A2 and by parity's route.

**What it proves.**
- *Doubling's graph has not A2's shape* (`doublingNotUnaryNormalForm_holds`): from some `k` on, a
  relation of A2's shape into `N` sends `k + n` to a constant `c` or to `c + n`
  (`IsUnaryNormalForm.tail_nat`); at `n = 0` and `n = 1` doubling gives `2k = c = 2k + 2`, or
  `2k = c` and `2k + 2 = c + 1`, both false. The numerals are injective (`numeral_injective`).
- *No case-defined arrow `N → N` computes doubling* (`doublingNoCaseArrow_holds`): its relation
  has A2's shape (`isUnaryNormalForm_of_caseArrow`), at any typing; so no class `N → N` of the
  owner's category at N does, its relation being a representative's (`ArrowQuotientHom.exists_rep`).
- *No member computes doubling* (`doublingNoMember_holds`): doubling's graph is functional
  (`doublingGraph_functional`), so a member with it as its relation, R_c-admissible or not, would
  have A2's shape, through D1-a at N and semantic determinacy at N
  (`isUnaryNormalForm_of_functionalMember`).

**Source contract.** `CaseTyped.Naturals.DoublingObstruction`'s, whose targets these prove: the
review of #560 (7404343201), item 6; the review that the user shared on 2026-12-04; IK report
§1.2, ll. 192–199 (A2), l. 198, and l. 82. The route is `CaseTyped.Naturals.Parity`'s for parity
(`parity_no_caseArrow`, `parityNoMember_holds`), with A2 into `N` (`IsUnaryNormalForm.tail_nat`) in
place of A2 into `2`; the computation at `n = 0` and `n = 1` is the one that
`CaseTyped.Naturals.PMCalibration`'s `not_isPMFunction_doublingGraph` makes on PM's functions, here
on A2's shape directly, that calibration module not being imported.

**What is not claimed.** What `CaseTyped.Naturals.DoublingObstruction` does not state: no closure of
D1, P3 or C3; no recursion principle, natural numbers object or initial algebra, nor their failure,
beyond this map; nothing about P4's extension E-rec, whose members may compute doubling; nothing
about halving, addition or the actual executions of a recursion.

**Choices made here.**
- *The route is semantic*, as `parityNoMember_holds`'s: no presentation of a member is read, only
  its relation.
- *The classes are read through a representative*: the relation of a class is a representative's,
  by definition, and every representative is a case-defined arrow at the owner's fixed typing.
- *Names*: every declaration is in the namespace `Naturals.DoublingObstruction`.

**Choice.** By the axiom probe, no `Classical.choice` in `doublingGraph_functional` and
`doublingNotUnaryNormalForm_holds`. `doublingNoCaseArrow_holds` and `doublingNoMember_holds` use it,
through A2, D1-a at N and semantic determinacy at N, each of which uses IC6.

**Ledger** (plan §4). Scope: naturals. Generated here: `doublingNotUnaryNormalForm_holds`,
`doublingNoCaseArrow_holds` and `doublingNoMember_holds` (G3.noinit, its second result, the initial
algebra, given S0.* and S3.N). Support, proved: `doublingGraph_functional` (G3.noinit, as
`parityGraph_functional`). The three targets of `CaseTyped.Naturals.DoublingObstruction` are proved
here.

**Imports.** `CaseTyped.Naturals.DoublingObstruction`, for the statements, and through it A2
(`IsUnaryNormalForm.tail_nat`, `isUnaryNormalForm_of_caseArrow`) and the numerals
(`numeral_injective`); `CaseTyped.Naturals.Parity`, for A2 on the functional members
(`isUnaryNormalForm_of_functionalMember`); `CaseTyped.ArrowQuotientProofs`, for a class's
representative (`ArrowQuotientHom.exists_rep`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace DoublingObstruction

/-- **Doubling's graph is functional** (support; ledger G3.noinit): the numerals are pairwise
distinct (`numeral_injective`). No choice. -/
theorem doublingGraph_functional {x y y' : Term signature} (h : Fixtures.doublingGraph x y)
    (h' : Fixtures.doublingGraph x y') : y = y' := by
  obtain ⟨n, rfl, rfl⟩ := h
  obtain ⟨n', e, rfl⟩ := h'
  rw [numeral_injective e]

/-- **`doublingNotUnaryNormalForm`, proved** (generated; ledger G3.noinit, given S0.* and S3.N; IK
report l. 198 and l. 82): from some `k` on, A2's shape into `N` is a constant `c` or the
translation `n ↦ c + n` (`IsUnaryNormalForm.tail_nat`). Doubling would give `2k = c` and
`2(k + 1) = c`, or `2k = c` and `2(k + 1) = c + 1`: both false. No choice. -/
theorem doublingNotUnaryNormalForm_holds : doublingNotUnaryNormalForm := by
  intro h
  obtain ⟨k, c, hc | hc⟩ := h.tail_nat
  · have h₀ := numeral_injective ((hc 0 _).mp ⟨k + 0, rfl, rfl⟩)
    have h₁ := numeral_injective ((hc 1 _).mp ⟨k + 1, rfl, rfl⟩)
    omega
  · have h₀ := numeral_injective ((hc 0 _).mp ⟨k + 0, rfl, rfl⟩)
    have h₁ := numeral_injective ((hc 1 _).mp ⟨k + 1, rfl, rfl⟩)
    omega

/-- **`doublingNoCaseArrow`, proved** (generated; ledger G3.noinit, given S0.* and S3.N; the review
of #560, 7404343201, item 6): the relation of a case-defined arrow `N → N`, at any typing, has A2's
shape (`isUnaryNormalForm_of_caseArrow`), which doubling's graph has not
(`doublingNotUnaryNormalForm_holds`); the relation of a class is that of a representative
(`ArrowQuotientHom.exists_rep`), a case-defined arrow at the owner's fixed typing. -/
theorem doublingNoCaseArrow_holds : doublingNoCaseArrow :=
  ⟨fun _ _ _ hn ht _ hg hdbl =>
      doublingNotUnaryNormalForm_holds ((isUnaryNormalForm_of_caseArrow hn ht hg).congr hdbl),
    fun _ p hdbl => by
      obtain ⟨f, rfl⟩ := ArrowQuotientHom.exists_rep p
      exact doublingNotUnaryNormalForm_holds
        ((isUnaryNormalForm_of_caseArrow rfl rfl f.2).congr hdbl)⟩

/-- **`doublingNoMember`, proved** (generated; ledger G3.noinit, its second result, the initial
algebra, given S0.* and S3.N; the review of #560, 7404343201, item 6; the review that the user
shared on 2026-12-04): the relation of a member of `⊢ N^⊥, N`, R_c-admissible or not, is never
doubling's graph. Were it, the member's relation would be functional (`doublingGraph_functional`),
so it would have A2's shape, by D1-a at N, semantic determinacy at N and A2
(`isUnaryNormalForm_of_functionalMember`); and doubling's graph has not
(`doublingNotUnaryNormalForm_holds`). Parity's route (`parityNoMember_holds`): no presentation of
the member is read, only its relation. -/
theorem doublingNoMember_holds : doublingNoMember := by
  intro κ n t hn ht h hmem hdbl
  refine doublingNotUnaryNormalForm_holds
    ((isUnaryNormalForm_of_functionalMember hn ht hmem fun x y y' hxy hxy' => ?_).congr hdbl)
  exact doublingGraph_functional ((hdbl x y).mp hxy) ((hdbl x y').mp hxy')

end DoublingObstruction

end TranscendentalSyntax.MLL.CaseTyped.Naturals
