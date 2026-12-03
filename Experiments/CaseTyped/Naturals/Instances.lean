import Experiments.CaseTyped.Naturals.Constructors
import Experiments.CaseTyped.CopyLaw

/-!
# R_c⁺ with N: the base's signature-generic results, at N

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves, at N, the targets of P3's item 1 ("the base
at N, by instance") whose base proofs are already stated for every sort signature, with a sort
oracle, a code of the sorts and inhabited sorts as their only hypotheses (the review of #506,
issuecomment-7339544419: "generalized grounding/IC"; P3's first proof wave).

**What it proves.**
- *N's constructive data* for the base's generic results, without choice: the sort oracle
  `natOracle` (`SortOracle.ofData`, from `z` and the two constructors), the code of the sorts
  `natSortCode` (the generated types' code, with `r` for `N`), and the inhabitedness of every type
  of `M_c^N` (`natSortInhabited`).
- *D1-b at N* (`equivCIffRelNat_holds`): on non-empty R_c-shaped candidates between types of
  `M_c^N`, `≃_c` is equality of the relations, by D-1's probes and D-2's correspondence
  (`equivC_iff_arrowRel`, for every signature with a sort oracle).
- *Result S, separation at N* (`separationNat_holds`): on R_c-admissible arrows between types of
  `M_c^N`, exhaustive or not, `≃_c` is equality of the relations. It is D1-b at N on the admissible
  arrows, which are R_c-shaped with a star: the base's route, not IK's by η-refinement and the term
  lemma.
- *The copy and discard laws at N* (`copyLawNat_holds`, `copyLawExecutionsNat_holds`): by
  `copy_law`, `discard_law`, `oneCut_executions` and `copyCut_executions`, for every signature
  with a sort oracle, a code of the sorts and inhabited sorts.

**Source contract.** IK report §1.3, ll. 216–229 (A3: "DT's D4 equivalences hold up to ≃_c";
"Where finiteness does not enter: … D1-b and D1-d. DT's normal form holds as stated"; "D2 and D3:
fibre sizes are ∏|V|, now possibly ℵ₀"), VIK report l. 27 and l. 138 ("D1-a, D1-b and D1-d, D2 and
D3, D4, the K3 analogue [verified: you]. None uses the size of a sort"), read-only in the Gate 0
notes (reports/IK-final-report.md, reports/VIK-final-report.md).

**Where finiteness entered the base, and where it does not.** None of these proofs reads the
finiteness of a sort: the base proved them for every signature, and instantiated them at the
generated types only through `SortOracle.gen` and `SortCode.gen`. N's infinite sort enters through
the oracle's value (`z`) and the code (`r`) alone.

**What is not claimed.** The other targets of item 1. IC2, IC3 and IC6 are in
`CaseTyped.Naturals.InternalCompletenessAt`, and IF's IC5 in `CaseTyped.Naturals.ClosedPoints`.
D1-a (`arrowMembersRcShapedNat`) is proved in `CaseTyped.Naturals.Members`, and the five
composition targets in `CaseTyped.Naturals.Composition`. Their base proofs read the generated types
only through `genValue`, `sortInhabited_gen`, `SortOracle.gen` and `SortCode.gen`, never through
their finiteness. Since the signature generalisations (the reviews of #509, item 6 (ii), and of
#518, item 5 (ii)), D1-a's is stated over any sort signature with a value of each sort
(`CaseTyped.Members`' `arrowMembersRcShaped_at`, with IC6 on R_c-shaped arrows over any signature,
`arrowSequent_iff_exhaustiveAt_at`), and `CaseTyped.Composition`'s over a signature with a sort
oracle, a code of its sorts and a value of each sort; so those targets are instances at N's data.
The term lemma (`termLemma`), on which IK's own proof of Result S rests, is proved in
`CaseTyped.Naturals.Linearisation`; the proof of Result S here does not use it.

**Choices made here.** *The code of `N`* is `r = h_3`, R00's `branchTerm .right`, the one nullary
plain symbol the generated types' code does not use; any term that decodes back would do.

**Choice.** No declaration here uses `Classical.choice` but the four target proofs, which inherit
it from the base: `equivC_iff_arrowRel` (D1-b), with `exists_occurs_of_rcShaped` in Result S, and
the copy law's executions (`WiredCutExecution`, `parTwice`).

**Ledger** (plan §4). Scope: naturals. Generated here: `equivCIffRelNat_holds` and
`separationNat_holds` (G3.PM, given S0.*, S3.N), `copyLawNat_holds` and
`copyLawExecutionsNat_holds` (G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU, S3.N). Support, proved:
`natOracle`, `natSortCode`, `natSortDecode`, `natSortPairDecode`, `natSortDecode_code` and
`natSortInhabited` (S3.N, S0.sorts). The target `separationNat` (G3.PM) is proved here, beside
`equivCIffRelNat`, `copyLawNat` and `copyLawExecutionsNat`.

**Imports.** `CaseTyped.Naturals.Constructors`, for `isValue_zeroTerm`, and through it the naturals'
targets; `CaseTyped.CopyLaw`, for `copy_law` and `discard_law`, and through it
`CaseTyped.CopyLawExecutions` (`oneCut_executions`, `copyCut_executions`, `discardStar_eq_hub`),
`CaseTyped.ArrowRelations` (`equivC_iff_arrowRel`), `CaseTyped.InternalCompleteness`
(`exists_occurs_of_rcShaped`), `CaseTyped.ChainExecutions` (`SortCode`) and `CaseTyped.Grounding`
(`SortOracle.ofData`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## N's constructive data -/

/-- **N's sort oracle** (support; ledger S3.N), without choice: `z` the value of `N`, and the
constructors listed. -/
def natOracle : SortOracle natSignature :=
  @SortOracle.ofData natSignature (inferInstanceAs (DecidableEq NatBase)) (fun _ => zeroTerm)
    (fun b => by cases b; exact isValue_zeroTerm) [NatCtor.zero, NatCtor.succ] fun
      | .zero => .head _
      | .succ => .tail _ (.head _)

/-- **Every type of `M_c^N` is inhabited** (support; ledger S3.N; IK report l. 120). -/
theorem natSortInhabited (τ : CaseSort natSignature.Base) : SortInhabited natSignature τ :=
  sortInhabited_of_bases basesInhabited_nat τ

/-- **The code of a type of `M_c^N`** (support; ledger S0.sorts): the generated types' code
(`genSortCode`), with `r` for `N`. -/
def natSortCode : CaseSort natSignature.Base → Term signature
  | .one => branchTerm .left
  | .sum a b => ctorTerm 8 (dot (natSortCode a) (natSortCode b))
  | .prod a b => ctorTerm 10 (dot (natSortCode a) (natSortCode b))
  | .base _ => branchTerm .right

mutual

/-- **The reading of a type's code** (support; ledger S0.sorts). -/
def natSortDecode : Term signature → Option (CaseSort natSignature.Base)
  | .app (.plain 2) _ => some .one
  | .app (.plain 3) _ => some (.base .nat)
  | .app (.plain 8) args => (natSortPairDecode (args ⟨0, by decide⟩)).map fun p => .sum p.1 p.2
  | .app (.plain 10) args => (natSortPairDecode (args ⟨0, by decide⟩)).map fun p => .prod p.1 p.2
  | _ => none

/-- **The reading of the code of two types** `a·b` (support; ledger S0.sorts). -/
def natSortPairDecode :
    Term signature → Option (CaseSort natSignature.Base × CaseSort natSignature.Base)
  | .app (.plain 1) args =>
      (natSortDecode (args ⟨0, by decide⟩)).bind fun a =>
        (natSortDecode (args ⟨1, by decide⟩)).map fun b => (a, b)
  | _ => none

end

/-- (support; ledger S0.sorts) -/
theorem natSortDecode_code : ∀ s, natSortDecode (natSortCode s) = some s
  | .one => rfl
  | .sum a b => by
      have key : natSortDecode (natSortCode (.sum a b)) =
          ((natSortDecode (natSortCode a)).bind fun a' =>
            (natSortDecode (natSortCode b)).map fun b' => (a', b')).map
              fun p => CaseSort.sum p.1 p.2 := rfl
      rw [key, natSortDecode_code a, natSortDecode_code b]
      rfl
  | .prod a b => by
      have key : natSortDecode (natSortCode (.prod a b)) =
          ((natSortDecode (natSortCode a)).bind fun a' =>
            (natSortDecode (natSortCode b)).map fun b' => (a', b')).map
              fun p => CaseSort.prod p.1 p.2 := rfl
      rw [key, natSortDecode_code a, natSortDecode_code b]
      rfl
  | .base .nat => rfl

/-- **The code of the types of `M_c^N`** (support; ledger S0.sorts), without choice. -/
def SortCode.nat : SortCode natSignature where
  code := natSortCode
  decode := natSortDecode
  decode_code := natSortDecode_code
  decode_var _ := rfl

/-! ## The targets whose base proofs hold for every signature -/

/-- **`equivCIffRelNat`, proved** (generated; ledger G3.PM, given S0.* and S3.N; IK report §1.3,
ll. 223–227; VIK report l. 27): D1-b at N, the base's `equivC_iff_arrowRel` through N's oracle. -/
theorem equivCIffRelNat_holds : equivCIffRelNat :=
  fun _ _ _ _ _ ha hb _ _ hf hg hf₀ hg₀ => equivC_iff_arrowRel natOracle ha hb hf hg hf₀ hg₀

/-- **`separationNat`, proved** (generated; ledger G3.PM, given S0.* and S3.N; IK report §1.2,
ll. 179–190, Result S: "For determinate admissible f and g, possibly partial: f ≃_c g iff f̄ = ḡ as
partial functions"; VIK report l. 21 and §1.2, ll. 97–116): on R_c-admissible arrows between types
of `M_c^N`, exhaustive or not, `≃_c` is equality of the relations. It is D1-b at N
(`equivC_iff_arrowRel` through N's oracle) on the admissible arrows, each R_c-shaped
(`RcAdmissible.toRcShaped`) with a star (`exists_occurs_of_rcShaped`). This is the base's route, by
D-1's probes and D-2's correspondence; IK's, by η-refinement to common guards and the term lemma,
is not followed (`termLemma` is proved in `CaseTyped.Naturals.Linearisation`, for its own sake). -/
theorem separationNat_holds : separationNat :=
  fun _ _ _ _ _ ha hb _ _ hf hg => equivC_iff_arrowRel natOracle ha hb hf.toRcShaped hg.toRcShaped
    (exists_occurs_of_rcShaped hf.toRcShaped) (exists_occurs_of_rcShaped hg.toRcShaped)

/-- **`copyLawNat`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire, L.hMGU and
S3.N; IK report §1.3, ll. 217–229; VIK report ll. 142–146): the base's `copy_law` and `discard_law`
through N's oracle, the code of its sorts and their inhabitedness. -/
theorem copyLawNat_holds : copyLawNat := by
  intro hMGU κ a b A B hA hB f hf hne ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  exact ⟨copy_law hMGU natOracle SortCode.nat natSortInhabited hA hB hf hne hρ₀i hρ₀o hρ₁i
    hρ₁o, discard_law hMGU natOracle SortCode.nat natSortInhabited hA hB hf hne⟩

/-- **`copyLawExecutionsNat`, proved** (generated; ledger G3.PM, given S0.*, S1.syntax, S1.wire,
L.hMGU and S3.N; the review of #474's non-vacuity rule): the base's `oneCut_executions` and
`copyCut_executions` through N's oracle, as `copyLawExecutions_holds` takes them at the generated
types. -/
theorem copyLawExecutionsNat_holds : copyLawExecutionsNat := by
  intro hMGU κ a b A B hA hB f hf hne ρ₀ ρ₁ hρ₀i hρ₀o hρ₁i hρ₁o
  have houts : ∀ ℓ ∈ [leafSite 3 .left, leafSite 3 .right],
      ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 := by decide
  have houts₀ : ∀ ℓ ∈ ([] : List StableSite), ℓ ≠ rootSite 0 ∧ ℓ ≠ rootSite 1 ∧ ℓ ≠ rootSite 2 :=
    fun _ h => nomatch h
  have hLi : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sites (rootSite 0) := .inl rfl
  have hLA : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sortAt (rootSite 0) = some A := by
    simp [Location.union, Location.single]
  have hLl : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sites (leafSite 3 .left) := .inr (.inl rfl)
  have hLlB : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sortAt (leafSite 3 .left) = some B := by
    simp [Location.union, Location.single, leafSite, rootSite]
  have hLr : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sites (leafSite 3 .right) := .inr (.inr rfl)
  have hLrB : ((Location.single (rootSite 0) A).union ((Location.single (leafSite 3 .left) B).union
      (Location.single (leafSite 3 .right) B))).sortAt (leafSite 3 .right) = some B := by
    simp [Location.union, Location.single, leafSite, rootSite]
  refine ⟨?_, ?_, ?_⟩
  · exact oneCut_executions hMGU natOracle SortCode.nat natSortInhabited hA hB hf hne houts
      hLi hLA fun ℓ hℓ => by
        rcases List.mem_cons.mp hℓ with rfl | hℓ
        · exact ⟨hLl, hLlB⟩
        · rcases List.mem_singleton.mp hℓ with rfl
          exact ⟨hLr, hLrB⟩
  · exact copyCut_executions hMGU natOracle SortCode.nat natSortInhabited hρ₀i hρ₀o hρ₁i
      hρ₁o hA hB hf hne hLi hLA hLl hLlB hLr hLrB
  · rw [discardStar_eq_hub]
    exact oneCut_executions hMGU natOracle SortCode.nat natSortInhabited hA hB hf hne houts₀
      (L := Location.single (rootSite 0) A) rfl (by simp [Location.single]) fun _ h => nomatch h

end TranscendentalSyntax.MLL.CaseTyped.Naturals
