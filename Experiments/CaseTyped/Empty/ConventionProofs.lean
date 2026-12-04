import Experiments.CaseTyped.Empty.Targets

/-!
# R_c⁰: the empty-sort convention, normalised contexts, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the two targets of the empty-sort
convention in `CaseTyped.Empty.Targets`, `contextComparison` and `normalisedInstances`: the first
step of the review of #577's proof order (§4, item 1: "Close the normalised-context comparison and
grounding obligations; keep the unused-empty-variable counterexample"). It is a proofs module,
apart from the specification, which was committed before it. The counterexample is kept, as a
regression, in `CaseTyped.Empty.ContextCalibration`, which nothing imports.

**What it proves.**
- *Values for the sorted names of a list* (`exists_values_of_list`): when every name of a list
  that a sort context sorts has an inhabited sort, one substitution gives each of them a value of
  its sort, by induction on the list, with no choice.
- *The comparison under inhabited contexts* (`contextComparison_holds`): when every sort of `Γ` is
  inhabited and the variables of `t` are those of a star `s`, `⟦t⟧` under `Γ` is `⟦t⟧` under
  `restrictCtx Γ s`. A closed sorted substitution for `Γ` is one for its restriction; conversely
  one for the restriction, extended outside the star's variables by a value of each sort of `Γ`,
  is one for `Γ` with the same instance of `t`, whose variables it keeps.
- *What the convention gives* (`normalisedInstances_holds`): for a star typed at `L` by `Γ`, at
  every signature, `restrictCtx Γ s` has a closed sorted substitution, since its sorted names are
  the star's variables, finitely many, each of an inhabited sort by Z2
  (`sortInhabited_of_restrictCtx`); and the payload of each ray of `s` at a case-typed site of
  sort `τ` has a closed instance under it, a value of `τ`: the payload is in `T_τ` under the
  normalised context (`RayTyped.restrictCtx`, `inT_of_rayTyped`), and a closed sorted substitution
  sends `T_τ` into `V_τ` (`InTWith.subst`). This is ET's Lemma 0's "Lemma A (i)" at an uninhabited
  sort, with no `BasesInhabited`.

**Source contract.** The targets', in `CaseTyped.Empty.Targets`: the plan, issuecomment-7284732686,
l. 277, "a normalised context convention with a proved comparison under inhabited contexts"; ET's
report (evidence/judgment-P1/ET), §1.1, Lemma 0, ll. 98–102; the review of #577 (§1, "Normalised
contexts: accept … Prove `contextComparison` and `normalisedInstances` before using the convention
as a general grounding lemma"). The base's normalisation, unchanged: `starVars`, `restrictCtx`,
`RayTyped.restrictCtx` and `sortInhabited_of_restrictCtx` (`CaseTyped.Grounding`, ll. 961, 976,
979 and 986); `SortOracle.classical` (l. 195) with its `dflt_value` and `isSome_value_iff`;
`restrictCtx_eq_some` (`CaseTyped.ArrowRelations`, l. 1115); `InstanceSet` and `ClosedSorted`
(`CaseTyped.Sorts`, ll. 387 and 392).

**What is not claimed.** That the premise of `contextComparison`, every sort of `Γ` inhabited, can
be dropped: it cannot (`CaseTyped.Empty.ContextCalibration`, the regression the review asks to
keep). Nothing about the context of a family or of a joint equation, which the review forbids
normalising component by component ("Do not apply this convention to the context of a family or a
joint equation by deleting variables independently from its components"): every statement here is
about one star and its own variables. No Gate 0 definition changes: `ClosedSorted`, `InstanceSet`
and `restrictCtx` are used as they are.

**Choices made here.** The extension of a substitution outside the star's variables in
`contextComparison_holds` takes the classical sort oracle's value of each sort
(`SortOracle.classical`): `Γ` may sort infinitely many names, so no finite construction gives the
values. Inside a star the names are finitely many, and `exists_values_of_list` builds the values
by induction instead.

**Choice.** `exists_values_of_list` and `normalisedInstances_holds` use no `Classical.choice`.
`contextComparison_holds` uses it, through `SortOracle.classical`.

**Ledger** (plan §4). Scope: empty. Generated, proved: `contextComparison_holds` and
`normalisedInstances_holds` (G2.T0, given S0.* and S2.zero), so the targets `contextComparison` and
`normalisedInstances` are proved. Support, proved: `exists_values_of_list` (S0.pres). Supplied here:
nothing.

**Imports.** `CaseTyped.Empty.Targets`, for the two targets, and through it `CaseTyped.Grounding`
(`restrictCtx`, `starVars`, `SortOracle.classical`, `InTWith.subst`), `CaseTyped.ArrowRelations`
(`restrictCtx_eq_some`) and `CaseTyped.Constellations` (`RayTyped`, `inT_of_rayTyped`). No
calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-- **Values for the sorted names of a list, without the axiom of choice** (support; ledger
S0.pres): when every name of `l` that `Γ` sorts has an inhabited sort, one substitution gives each
of them a value of its sort, by induction on `l`. No choice. -/
theorem exists_values_of_list {S : SortSignature} {Γ : SortCtx S} :
    ∀ {l : List Nat}, (∀ x ∈ l, ∀ τ, Γ x = some τ → SortInhabited S τ) →
      ∃ θ : Nat → Term signature, ∀ x ∈ l, ∀ τ, Γ x = some τ → IsValue S τ (θ x)
  | [], _ => ⟨fun x => .var x, fun _ hx => absurd hx List.not_mem_nil⟩
  | y :: l, h => by
      obtain ⟨θ, hθ⟩ := exists_values_of_list (l := l) fun x hx => h x (List.mem_cons_of_mem y hx)
      cases hy : Γ y with
      | none =>
          refine ⟨θ, fun x hx τ hτ => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [hy] at hτ
            cases hτ
          · exact hθ x hx' τ hτ
      | some σ =>
          obtain ⟨v, hv⟩ := h y List.mem_cons_self σ hy
          refine ⟨fun x => if x = y then v else θ x, fun x hx τ hτ => ?_⟩
          by_cases hxy : x = y
          · subst hxy
            rw [hy] at hτ
            cases hτ
            show IsValue S _ (if x = x then v else θ x)
            rw [ite_eq_left rfl]
            exact hv
          · show IsValue S τ (if x = y then v else θ x)
            rw [ite_eq_right hxy]
            exact hθ x ((List.mem_cons.mp hx).resolve_left hxy) τ hτ

/-- **The comparison under inhabited contexts, proved** (generated; ledger G2.T0, given S0.* and
S2.zero; the target `Empty.contextComparison`; the plan, l. 277; the review of #577, §1): a closed
sorted substitution for `Γ` is one for `restrictCtx Γ s`, with the same instance of `t`; conversely,
one for `restrictCtx Γ s`, extended outside the star's variables by a value of each sort of `Γ`
(the classical sort oracle's; inhabited by the premise), is one for `Γ`, and it agrees with the
first on the variables of `t`, which are the star's (`Term.subst_congr_hasVar`). The premise is
needed: `CaseTyped.Empty.ContextCalibration`. -/
theorem contextComparison_holds : contextComparison := by
  intro S Γ s t v hΓ ht
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, fun x τ hx => hθ x τ (restrictCtx_eq_some hx).2, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    let O := SortOracle.classical S
    refine ⟨fun x => if x ∈ starVars s then θ x else O.dflt ((Γ x).getD .one), fun x τ hx => ?_,
      Term.subst_congr_hasVar _ θ fun x hx => ite_eq_left (ht x hx)⟩
    by_cases hmem : x ∈ starVars s
    · show IsValue S τ (if x ∈ starVars s then θ x else _)
      rw [ite_eq_left hmem]
      refine hθ x τ ?_
      unfold restrictCtx
      rw [ite_eq_left hmem]
      exact hx
    · show IsValue S τ (if x ∈ starVars s then θ x else O.dflt ((Γ x).getD .one))
      rw [ite_eq_right hmem, hx]
      exact O.dflt_value (O.isSome_value_iff.mpr (hΓ x τ hx))

/-- **What the convention gives, proved** (generated; ledger G2.T0, given S0.* and S2.zero; the
target `Empty.normalisedInstances`; ET report §1.1, Lemma 0, ll. 98–102): at every signature, for a
star `s` typed at `L` by `Γ`, the normalised context `restrictCtx Γ s` sorts only the star's
variables, each by an inhabited sort (Z2, `sortInhabited_of_restrictCtx`), so a closed sorted
substitution exists, built name by name (`exists_values_of_list`); and the payload of a ray of `s`
at a case-typed site of sort `τ` is in `T_τ` under the normalised context (`RayTyped.restrictCtx`,
`inT_of_rayTyped`), so that substitution sends it to a value of `τ` (`InTWith.subst`), its closed
instance. No `BasesInhabited`, and no choice. -/
theorem normalisedInstances_holds : normalisedInstances := by
  intro S L Γ s h
  obtain ⟨θ, hθ⟩ := exists_values_of_list (Γ := restrictCtx Γ s) (l := starVars s)
    fun _ _ _ hx => sortInhabited_of_restrictCtx h hx
  have hcs : ClosedSorted S (restrictCtx Γ s) θ := fun x τ hx =>
    hθ x (restrictCtx_eq_some hx).1 τ hx
  refine ⟨⟨θ, hcs⟩, fun i b ℓ t τ hi hℓ => ⟨Term.subst θ t, ?_, θ, hcs, rfl⟩⟩
  have hr := RayTyped.restrictCtx h i
  rw [hi] at hr
  exact InTWith.subst (inT_of_rayTyped hℓ hr) fun x σ hx => hcs x σ hx.1

end TranscendentalSyntax.MLL.CaseTyped.Empty
