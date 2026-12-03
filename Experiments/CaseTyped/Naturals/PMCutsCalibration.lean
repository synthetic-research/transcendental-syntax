import Experiments.CaseTyped.Naturals.PMCutsProofs

/-!
# R_c⁺ with N: fixtures of cuts of linear PM representatives with no `HMGU`, and of the boundary

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is a calibration: nothing imports it. It checks
`CaseTyped.Naturals.PMCutsProofs` on two pairs of representatives at N's signature, as the reviews
ask the route to be tested and its boundary stated (the review of #538, 6169801694, item 7:
"Add direct composite calibrations: diagonal n↦(n,n) followed by a linear guard with different
successor offsets, where shared term variable specialization matters … if the latter requires a
more general unifier, state the exact boundary"; the review of #542, 6171532939, item 8 (iv)).

**What it checks.**
- *An actual cut with no `HMGU`, where the first factor's output repeats a variable*
  (`PMCuts.fixtureOffsetCut`): the diagonal `N → N × N`, `[+i(x), −o(pair(x, x))]`
  (`PMCuts.calDiag`), against the arrow `N × N → N` with the linear guards `pair(0, z)` and
  `pair(s(y), z)` and the outputs `z` and `s(z)` (`PMCuts.calOffset`), whose second guard's two
  variables meet the diagonal's one: #538's unifier sends `x` to `s(y)` and `z` to `s(y)`, the
  shared variable's specialization reaching the output. The diagonal's output is not linear, the
  offset arrow's guards are, and the wired cut of the two representatives has an execution, with
  no `HMGU`.
- *The boundary* (`PMCuts.fixtureOutsideRoute`): the diagonal `2 → 2 × 2` (`PMCuts.calDiagTwo`)
  and the equality test `2 × 2 → 2` (`PMCuts.calEqTwo`), whose guards are `pair(x, x)`,
  `pair(a, b)` and `pair(b, a)`, are case-defined representatives at N's signature, and their
  facing output and guard `pair(x, x)`, `pair(y, y)` have no linear side: the route's hypothesis
  (`PMCuts.FacingLinear`) fails at them, and the equality test has a guard that is not linear.
  Under `HMGU` their cut has an execution (`arrowQuotientExecutions_at`), as the owner's hypothesis
  says of every pair; nothing here says whether it has one with no `HMGU`.

**Source contract.** The reviews quoted above; `CaseTyped.Naturals.PMCutsTargets`' statements and
their proofs. The diagonal and the offset arrow are #538's suggested calibration; the equality
test is a guard that repeats a variable of the finite sort `2`, which IK's Lemma L allows (IK
report §1.5, l. 297, "Arrow guards repeat only finite-sort variables"; read-only in the Gate 0
notes, reports/IK-final-report.md).

**What is not claimed.** That the cut of the boundary pair has no execution with no `HMGU`: it has
one under `HMGU`, and its two guards unify by an explicit substitution; only the route's
hypothesis fails. Nothing about the composites' classes beyond existence, and nothing about a
natural-number object, recursion, an internal empty type, dependent or higher types, identity
types or univalence, or the closure of C3 or B1.5.

**Choices made here.**
- *The representatives are splits of lists of cells* (`cellSplit`), case-defined by
  `caseArrow_cellSplit` at N's closed values (`isValue_natValue`): one cell for each guard.
- *The contexts sort every variable*: `fun _ => some s`, so a closed sorted substitution is any
  substitution into the closed values of `s`; the ground cells take the empty context.
- *The diagonal is one definition at every sort* (`PMCuts.calDiagCells`), used at `N` and at `2`.

**Choice.** The cells and `PMCuts.not_linearTerm_pairTerm_self` use no `Classical.choice`; the
lemmas that the splits are case-defined arrows and the representatives use it through IC6
(`caseArrow_cellSplit`), and the fixtures through the executions as well.

**Ledger** (plan §4). Scope: naturals. Calibration: the cells and the representatives
(`PMCuts.calDiagCells`, `PMCuts.calDiag`, `PMCuts.calOffsetCells`, `PMCuts.calOffset`,
`PMCuts.calDiagTwo`, `PMCuts.calEqTwoCells`, `PMCuts.calEqTwo`; G3.PM) and their lemmas
(`PMCuts.calDiag_caseArrow`, `PMCuts.calOffset_caseArrow`, `PMCuts.calEqTwo_caseArrow`,
`PMCuts.not_linearTerm_pairTerm_self`; G3.PM, given S0.* and S3.N); the fixtures
`PMCuts.fixtureOffsetCut` (G3.PM, given S0.*, S1.wire and S3.N, with no L.hMGU) and
`PMCuts.fixtureOutsideRoute` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N: its last clause takes
`HMGU`).

**Imports.** `CaseTyped.Naturals.PMCutsProofs`, for the theorems checked, and through it N's
signature, `cellSplit`, `caseArrow_cellSplit` and the owner. No other calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace PMCuts

/-! ## The diagonal, at every sort -/

/-- **The cell of the diagonal at `s`** (calibration; ledger G3.PM): `[+i(x), −o(pair(x, x))]`,
`x` of sort `s`. No choice. -/
def calDiagCells (s : CaseSort natSignature.Base) :
    List (SortCtx natSignature × Term signature × Term signature) :=
  [(fun _ => some s, X, pairTerm X X)]

/-- **The diagonal is a case-defined arrow `s → s × s`** (calibration; ledger G3.PM, given S0.* and
S3.N): one cell, its guard a variable, so exhaustive, every sort of N's signature being inhabited
(`isValue_natValue`). -/
theorem calDiag_caseArrow (s : CaseSort natSignature.Base) :
    CaseArrow (arrowQuotientTyping s (.prod s s)) 0 1 (cellSplit (calDiagCells s)) := by
  have hv : InT natSignature (fun _ => some s) s X := .var ⟨rfl, ⟨_, isValue_natValue s⟩⟩
  refine caseArrow_cellSplit isValue_natValue rfl rfl (fun c hc => ?_) (List.pairwise_singleton _ _)
    fun v hv' => ⟨_, List.mem_singleton_self _, fun _ => v, fun _ s' h => ?_, rfl⟩
  · rw [List.mem_singleton.mp hc]
    exact ⟨hv, .pair hv hv, fun x hx => (hasVar_pairTerm.mp hx).elim id id⟩
  · cases Option.some.inj h
    exact hv'

/-- **The diagonal at `s`, as a representative** (calibration; ledger G3.PM). -/
noncomputable def calDiag (s : CaseSort natSignature.Base) : ArrowQuotientRep s (.prod s s) :=
  ⟨cellSplit (calDiagCells s), calDiag_caseArrow s⟩

/-- **`pair(x, x)` is not linear** (calibration; ledger G3.PM): its variable occurrences are
`[0, 0]`. No choice. -/
theorem not_linearTerm_pairTerm_self : ¬ LinearTerm (pairTerm X X) := fun h => by
  have h' : [0, 0].Nodup := by
    rw [show [0, 0] = varOccurrences (pairTerm X X) from rfl]
    exact h
  exact (List.nodup_cons.mp h').1 (List.mem_singleton_self 0)

/-! ## The offset arrow `N × N → N` -/

/-- **The cells of the offset arrow** (calibration; ledger G3.PM): `pair(0, z) ↦ z` and
`pair(s(y), z) ↦ s(z)`, `y` the variable `0` and `z` the variable `1`, both of sort `N`. No
choice. -/
def calOffsetCells : List (SortCtx natSignature × Term signature × Term signature) :=
  [(fun _ => some sortNat, pairTerm zeroTerm (.var 1), .var 1),
    (fun _ => some sortNat, pairTerm (succTerm (.var 0)) (.var 1), succTerm (.var 1))]

/-- **The offset arrow is a case-defined arrow `N × N → N`** (calibration; ledger G3.PM, given
S0.* and S3.N): its guards are typed, its outputs over their variables; they do not unify, `0`
against `s(y)` (`zeroTerm_ne_succTerm`); and every closed value `pair(n, m)` is an instance of
one, at `n = 0` or `n = s(k)` (`isValue_nat_iff`). -/
theorem calOffset_caseArrow :
    CaseArrow (arrowQuotientTyping (.prod sortNat sortNat) sortNat) 0 1
      (cellSplit calOffsetCells) := by
  have hN : SortInhabited natSignature sortNat := ⟨_, isValue_natValue sortNat⟩
  have hv : ∀ x, InT natSignature (fun _ => some sortNat) sortNat (.var x) :=
    fun _ => .var ⟨rfl, hN⟩
  have hz : InT natSignature (fun _ => some sortNat) sortNat zeroTerm :=
    InTWith.mono (fun _ _ h => h.elim) (isValue_numeral 0)
  refine caseArrow_cellSplit isValue_natValue rfl rfl (fun c hc => ?_) ?_ fun v hv' => ?_
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨.pair hz (hv 1), hv 1, fun x hx => hasVar_pairTerm.mpr (.inr hx)⟩
    · rw [List.mem_singleton.mp hc]
      exact ⟨.pair (inTWith_succTerm (hv 0)) (hv 1), inTWith_succTerm (hv 1),
        fun x hx => hasVar_pairTerm.mpr (.inr (hasVar_succIter_var (k := 1) hx).symm)⟩
  · refine List.Pairwise.cons (fun g hg => ?_) (List.pairwise_singleton _ _)
    rw [List.mem_singleton.mp hg]
    rintro ⟨α, β, e⟩
    rw [subst_pairTerm, subst_pairTerm] at e
    exact zeroTerm_ne_succTerm _
      ((subst_numeral α 0).symm.trans ((pairTerm_inj e).1.trans (subst_succTerm β _)))
  · rcases InTWith.prod_cases hv' with ⟨_, -, h⟩ | ⟨n, m, rfl, hn, hm⟩
    · exact h.elim
    · obtain ⟨n, rfl⟩ := isValue_nat_iff.mp hn
      obtain ⟨m', rfl⟩ := isValue_nat_iff.mp hm
      cases n with
      | zero =>
          refine ⟨_, List.mem_cons_self, fun _ => numeral m', fun _ s h => ?_, ?_⟩
          · cases Option.some.inj h
            exact isValue_numeral m'
          · rw [subst_pairTerm]
            exact congrArg (pairTerm · (numeral m')) (subst_numeral _ 0)
      | succ k =>
          refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
            fun x => if x = 0 then numeral k else numeral m', fun x s h => ?_, ?_⟩
          · cases Option.some.inj h
            show IsValue natSignature sortNat (if x = 0 then numeral k else numeral m')
            split
            · exact isValue_numeral k
            · exact isValue_numeral m'
          · rw [subst_pairTerm]
            rfl

/-- **The offset arrow, as a representative** (calibration; ledger G3.PM). -/
noncomputable def calOffset : ArrowQuotientRep (.prod sortNat sortNat) sortNat :=
  ⟨cellSplit calOffsetCells, calOffset_caseArrow⟩

/-- **The fixture: the diagonal and the offset arrow have an actual cut, with no `HMGU`**
(calibration; ledger G3.PM, given S0.*, S1.wire and S3.N; the review of #538, 6169801694, item 7:
"diagonal n↦(n,n) followed by a linear guard with different successor offsets, where shared term
variable specialization matters"):
1. the diagonal's output `pair(x, x)` is not linear;
2. the offset arrow's guards are linear (`PMCuts.linearGuards_cellSplit`);
3. the wired cut of the two representatives has an execution
   (`PMCuts.linearCutExecutions_holds`, clause 3), with no `HMGU`.
-/
theorem fixtureOffsetCut :
    ¬ LinearTerm (pairTerm X X) ∧ LinearGuards calOffset.1 ∧
      ∃ E, CompositeExecution 1 (calDiag sortNat).1 calOffset.1 E := by
  have hlin : LinearGuards calOffset.1 := linearGuards_cellSplit fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · show (varOccurrences (pairTerm zeroTerm (.var 1))).Nodup
      rw [show varOccurrences (pairTerm zeroTerm (.var 1)) = [1] from rfl]
      exact List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩
    · rw [List.mem_singleton.mp hc]
      show (varOccurrences (pairTerm (succTerm (.var 0)) (.var 1))).Nodup
      rw [show varOccurrences (pairTerm (succTerm (.var 0)) (.var 1)) = [0, 1] from rfl]
      exact List.nodup_cons.mpr
        ⟨by decide, List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩⟩
  exact ⟨not_linearTerm_pairTerm_self, hlin,
    linearCutExecutions_holds.2.2 natSignature _ _ _ _ _ hlin⟩

/-! ## The boundary: the diagonal and the equality test at `2` -/

/-- **The diagonal `2 → 2 × 2`, as a representative** (calibration; ledger G3.PM). -/
noncomputable def calDiagTwo :
    ArrowQuotientRep (S := natSignature) sortTwo (.prod sortTwo sortTwo) :=
  calDiag sortTwo

/-- **The cells of the equality test on `2`** (calibration; ledger G3.PM): `pair(x, x) ↦ a`,
`pair(a, b) ↦ b` and `pair(b, a) ↦ b`, `x` of sort `2`; the first guard repeats `x`. No
choice. -/
def calEqTwoCells : List (SortCtx natSignature × Term signature × Term signature) :=
  [(fun _ => some sortTwo, pairTerm X X, valueA),
    (fun _ => none, pairTerm valueA valueB, valueB),
    (fun _ => none, pairTerm valueB valueA, valueB)]

/-- **The equality test is a case-defined arrow `2 × 2 → 2`** (calibration; ledger G3.PM, given
S0.* and S3.N): its guards are typed and its outputs closed; no two unify, `a ≠ b`
(`inlTerm_ne_inrTerm`); and every closed value `pair(c, d)` of `2 × 2` is an instance of one, by
the four cases of `c` and `d` (`isValue_two_iff`). -/
theorem calEqTwo_caseArrow :
    CaseArrow (arrowQuotientTyping (S := natSignature) (.prod sortTwo sortTwo) sortTwo) 0 1
      (cellSplit calEqTwoCells) := by
  have hA : IsValue natSignature sortTwo valueA := isValue_two_iff.mpr (.inl rfl)
  have hB : IsValue natSignature sortTwo valueB := isValue_two_iff.mpr (.inr rfl)
  have hAB : valueA ≠ valueB := inlTerm_ne_inrTerm
  have hgA : ∀ θ : Nat → Term signature, Term.subst θ valueA = valueA :=
    Term.subst_of_ground (ground_of_isValue hA)
  have hgB : ∀ θ : Nat → Term signature, Term.subst θ valueB = valueB :=
    Term.subst_of_ground (ground_of_isValue hB)
  have hv : InT natSignature (fun _ => some sortTwo) sortTwo X := .var ⟨rfl, ⟨_, hA⟩⟩
  have hc : ∀ {Γ : SortCtx natSignature} {v : Term signature}, IsValue natSignature sortTwo v →
      InT natSignature Γ sortTwo v := fun h => InTWith.mono (fun _ _ h => h.elim) h
  have hnv : ∀ {v : Term signature}, IsValue natSignature sortTwo v → ∀ x, ¬ v.HasVar x :=
    fun h x hx => by
      have hm := mem_varOccurrences_iff.mpr hx
      rw [varOccurrences_eq_nil_of_isValue h] at hm
      exact nomatch hm
  have hcov : ∀ c ∈ calEqTwoCells, ∀ θ, ClosedSorted natSignature c.1 θ →
      FamilyCovers natSignature (calEqTwoCells.map fun c => (c.1, c.2.1)) (Term.subst θ c.2.1) :=
    fun c hc θ hθ => ⟨(c.1, c.2.1), List.mem_map_of_mem hc, θ, hθ, rfl⟩
  refine caseArrow_cellSplit isValue_natValue rfl rfl (fun c hc' => ?_) ?_ fun v hv' => ?_
  · rcases List.mem_cons.mp hc' with rfl | hc'
    · exact ⟨.pair hv hv, hc hA, fun x hx => (hnv hA x hx).elim⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact ⟨.pair (hc hA) (hc hB), hc hB, fun x hx => (hnv hB x hx).elim⟩
    rw [List.mem_singleton.mp hc']
    exact ⟨.pair (hc hB) (hc hA), hc hB, fun x hx => (hnv hB x hx).elim⟩
  · refine List.Pairwise.cons (fun g hg => ?_) (List.Pairwise.cons (fun g hg => ?_)
      (List.pairwise_singleton _ _))
    · rcases List.mem_cons.mp hg with rfl | hg
      · rintro ⟨α, β, e⟩
        simp only [subst_pairTerm, hgA, hgB] at e
        obtain ⟨e₁, e₂⟩ := pairTerm_inj e
        exact hAB (e₁.symm.trans e₂)
      · rw [List.mem_singleton.mp hg]
        rintro ⟨α, β, e⟩
        simp only [subst_pairTerm, hgA, hgB] at e
        obtain ⟨e₁, e₂⟩ := pairTerm_inj e
        exact hAB (e₂.symm.trans e₁)
    · rw [List.mem_singleton.mp hg]
      rintro ⟨α, β, e⟩
      simp only [subst_pairTerm, hgA, hgB] at e
      exact hAB (pairTerm_inj e).1
  · rcases InTWith.prod_cases hv' with ⟨_, -, h⟩ | ⟨c, d, rfl, hcv, hdv⟩
    · exact h.elim
    have hsame : ∀ e, IsValue natSignature sortTwo e →
        FamilyCovers natSignature (calEqTwoCells.map fun c => (c.1, c.2.1)) (pairTerm e e) :=
      fun e he => by
        have h := hcov _ List.mem_cons_self (fun _ => e) fun _ s h => by
          cases Option.some.inj h
          exact he
        rw [subst_pairTerm] at h
        exact h
    rcases isValue_two_iff.mp hcv with rfl | rfl <;> rcases isValue_two_iff.mp hdv with rfl | rfl
    · exact hsame _ hA
    · have h := hcov _ (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ => valueA)
        fun _ _ h => by cases h
      simp only [subst_pairTerm, hgA, hgB] at h
      exact h
    · have h := hcov _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ => valueA) fun _ _ h => by cases h
      simp only [subst_pairTerm, hgA, hgB] at h
      exact h
    · exact hsame _ hB

/-- **The equality test on `2`, as a representative** (calibration; ledger G3.PM). -/
noncomputable def calEqTwo :
    ArrowQuotientRep (S := natSignature) (.prod sortTwo sortTwo) sortTwo :=
  ⟨cellSplit calEqTwoCells, calEqTwo_caseArrow⟩

/-- **The fixture: the route's hypothesis fails at a pair of representatives at N's signature,
which `HMGU` covers** (calibration; ledger G3.PM, given S0.*, S1.wire, L.hMGU and S3.N; the review
of #538, 6169801694, item 7: "if the latter requires a more general unifier, state the exact
boundary"):
1. the diagonal `2 → 2 × 2` and the equality test `2 × 2 → 2` have no linear side at their facing
   output and guard, `pair(x, x)` against `pair(y, y)` (`PMCuts.FacingLinear` fails);
2. the equality test's guards are not all linear (`PMCuts.LinearGuards` fails);
3. under `HMGU` their wired cut has an execution, as the owner's hypothesis
   (`arrowQuotientExecutions_at`) says of every pair.
So the route's existence is a restriction on the representatives at N, and the owner's
hypothesis, which quantifies over every representative, is not what it gives. Whether this cut
has an execution with no `HMGU` is not said. -/
theorem fixtureOutsideRoute :
    ¬ FacingLinear calDiagTwo.1 calEqTwo.1 ∧ ¬ LinearGuards calEqTwo.1 ∧
      (HMGU → ∃ E, CompositeExecution 1 calDiagTwo.1 calEqTwo.1 E) := by
  have hnl : ¬ LinearTerm (pairTerm X X) := not_linearTerm_pairTerm_self
  have hout : calDiagTwo.1.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) (pairTerm X X)) :=
    rayRef_cellSplit.mpr ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
  have hin : calEqTwo.1.rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) (pairTerm X X)) :=
    rayRef_cellSplit.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  exact ⟨fun h => (h 0 1 _ 0 0 _ hout hin).elim hnl hnl, fun h => hnl (h 0 0 _ hin),
    fun hMGU => arrowQuotientExecutions_at hMGU _ _ _ calDiagTwo calEqTwo⟩

end PMCuts

end TranscendentalSyntax.MLL.CaseTyped.Naturals
