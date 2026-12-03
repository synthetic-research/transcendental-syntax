import Experiments.CaseTyped.Naturals.DirectWitnesses
import Experiments.CaseTyped.Naturals.PMCutsProofs
import Experiments.CaseTyped.DirectWitnessesProofs

/-!
# R_c⁺ with N: direct witnesses of actual cuts with no `HMGU`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.Naturals.DirectWitnesses`, each as `Naturals.DirectWitnesses.X_holds`.

**What it proves.**
- *Item 1, the direct arrow's cuts* (`Naturals.DirectWitnesses.directCuts_holds`): the guards of
  #559's inverse, `pair(x, inj_c y)`, and of the direct arrow, `inj_c(pair(x, y))`, are linear
  (`Naturals.DirectWitnesses.linearGuards_undistArrow`,
  `Naturals.DirectWitnesses.linearGuards_distArrow`), so #558's `FacingLinear` holds both ways
  round (`PMCuts.facingLinear_of_linearGuards`), whatever the first factor; the two cuts have actual
  executions with no `HMGU` (#558's `PMCuts.linearCutExecutions_holds`, clause 3;
  `Naturals.DirectWitnesses.exists_directCuts`), every one of them `≃_c` to the identity star
  (`DirectWitnesses.directInverseLaws_holds`); and the canonical class `dist` is the direct
  arrow's (`DirectWitnesses.dist_eq_directDist`), at every proof of the statements it reads.
- *A cut's execution from a principal solution of each diagram*
  (`Naturals.DirectWitnesses.cut_exists_execution_of_principal`): #558's step 6, with the principal
  solutions as a hypothesis in place of #538's unifier.
- *Item 2, the boundary pair* (`Naturals.DirectWitnesses.outsideRoute_holds`,
  `Naturals.DirectWitnesses.outsideComposite_holds`): the diagonal and the equality test are
  case-defined (`Naturals.DirectWitnesses.caseArrow_diagTwo`,
  `Naturals.DirectWitnesses.caseArrow_eqTwo`), outside `FacingLinear` and inside the family
  (`Naturals.DirectWitnesses.outside_facingLinear`,
  `Naturals.DirectWitnesses.facingLinearOrInstance_diagTwo_eqTwo`); every correct saturated
  diagram of their cut passes through the diagonal's star and the equality test's first, the other
  two guards not unifying with `pair(x, x)`, and has the explicit principal solution
  (`Naturals.DirectWitnesses.outsideSolution_principal`,
  `Naturals.DirectWitnesses.outsideRoute_diagram`); so the cut has an actual execution, with no
  `HMGU` (`Naturals.DirectWitnesses.exists_outsideExecution`); every execution relates each closed
  value of `2` to `a` (`Naturals.DirectWitnesses.compRel_diagTwo_eqTwo`, by Lemma A at N), and
  #558's class-level composite of the two classes is its class.
- *The family* (`Naturals.DirectWitnesses.instanceCutExecutions_holds`): at a facing pair one side
  of which is an instance of the other, the matcher (`Naturals.DirectWitnesses.instanceSubst`) is a
  principal solution in #538's sense (`Naturals.DirectWitnesses.pmPrincipal_instanceSubst`), and
  an instance stays one read in the scopes (`Naturals.DirectWitnesses.inScope_instance`); at a
  linear side, #538's unifier gives one, as in #558's step 5; either, extended at the wire's
  variable, gives the diagram's (`Naturals.DirectWitnesses.principalFamily_of_pmPrincipal`,
  `Naturals.DirectWitnesses.principalFamily_of_facing`); so a cut in the family has an actual
  execution with no `HMGU`, and so have two representatives in it at the owner's fixed typing.

**The exact contracts the witness meets** (the review of #558, 7391521504, item 5: "a certified
bridge must satisfy the exact scoped/source-grammar contracts").
- *The cut*: `PMCuts.CutOf` at the typing `[2, 2 × 2, 2]`: two R_c-shaped, so per-star, arrows with
  a star each, and relocations of a composite (`Naturals.DirectWitnesses.cutOf_diagTwo_eqTwo`).
- *The diagrams*: the correct saturated diagrams of the cut union `compositeUnion 1 ρ₀ ρ₁` under
  ES2022's `DualD`, `LinkDiagram.CorrectSaturated` as the base defines it; each is #558's
  three-vertex chain (`PMCuts.cellOutputsGuards_holds`) through a solvable pair
  (`composite_solvablePair_perStar_at`).
- *The scopes*: the variable `y` of the vertex `v` is the code `n·y + v` of `ScopeCode.forFin n`, an
  injection; a diagram's equations are reified through it (`ScopedTerm.toSource`), and they are the
  two wire equations, `pair(x₀, x₀) = x₁ = pair(x₂, x₂)`, the pads adding none (#558's
  `PMCuts.wireEquations_holds`).
- *The solution*: the library's `ScopedEquation.PrincipalFamilySolution` of the diagram's family,
  a scoped substitution that solves every equation and through which every scoped solution
  factors, its substitution `liftTerm` of the unscoped `outsideSolution` read at `(v, y)` (#558's
  `PMCuts.principalFamily_of_unscoped`).
- *The execution*: #536's `tableExecution_of_principalFamily` with its five hypotheses, an
  injective code, correct saturated diagrams, pairwise not isomorphic, covering every correct
  saturated diagram, each with a principal solution (#558's `PMCuts.diagramClasses_holds`); its
  conclusion `IsExecution DualD (cutSites (.negAtom 1) (2, []) (3, []))` of the cut union, which
  is `WiredCutExecution`, unchanged; and at R00's root relocations a `CompositeExecution 1`.

**Source contract.** `CaseTyped.Naturals.DirectWitnesses`', whose statements these are the proofs
of: the review of #559 (6178183346), item 6; the review of #558 (7391521504), item 5; and the
files and lines it cites. #558's proofs (`CaseTyped.Naturals.PMCutsProofs`):
`cellOutputsGuards_holds` (l. 149), `subst_inScope` (l. 173), `wireEquations_holds` (l. 256),
`principalFamily_of_unscoped` (l. 409), `principal_extendAt` (l. 448),
`facingLinear_of_linearGuards` (l. 549), `cut_exists_execution` (l. 569),
`linearCutExecutions_holds` (l. 629) and `classComposition_holds` (l. 678), as they stand; #558's
calibration (`CaseTyped.Naturals.PMCutsCalibration`): `calDiag_caseArrow` (l. 85),
`calEqTwo_caseArrow` (l. 210) and `fixtureOutsideRoute` (l. 293), whose proofs the boundary pair's
lemmas restate, that module being imported by nothing.

**What is not claimed.** What the specification does not claim: not the owner's
`arrowQuotientExecutionsAt` with no `HMGU`, no general first-order unifier, no execution of #559's
canonical construction with no `HMGU`, no category beyond the owner's, and nothing about dependent
or higher types, identity types or univalence; no closure of C3 or B1.5. In the review's words,
`fixtureOutsideRoute` "is a boundary of this solver, not a negative result for cut existence".

**Choices made here.**
- *Linearity is checked on the payloads' variable lists*: `varOccurrences` of each guard of the
  inverse and of the direct arrow is `[0, 1]`, computed by `rfl` at each side.
- *The explicit solution binds the guard's variable to the output's*, `x₂ ↦ x₀`, not the converse:
  either is principal; this one fixes `x₀`, the variable of the diagonal's input ray, which the
  diagram's free rays keep.
- *The equality test's other two guards are excluded by solvability*, read from the diagram
  (`composite_solvablePair_perStar_at`), not from a unifier: they are ground and differ from
  every diagonal pair.

**Choice.** No `Classical.choice` in `Naturals.DirectWitnesses.linearGuards_undistArrow`,
`Naturals.DirectWitnesses.linearGuards_distArrow`, `Naturals.DirectWitnesses.diagTwoCells_typed`,
`Naturals.DirectWitnesses.eqTwoCells_typed`, `Naturals.DirectWitnesses.pairSelf_not_linear`,
`Naturals.DirectWitnesses.outside_facingLinear`,
`Naturals.DirectWitnesses.facingLinearOrInstance_diagTwo_eqTwo`,
`Naturals.DirectWitnesses.outsideSolution_principal`, `Naturals.DirectWitnesses.instanceSubst`,
`Naturals.DirectWitnesses.pmPrincipal_instanceSubst`, `Naturals.DirectWitnesses.inScope_instance`,
`Naturals.DirectWitnesses.arrowRel_diagTwo`, `Naturals.DirectWitnesses.arrowRel_eqTwo_pairSelf`
and `Naturals.DirectWitnesses.compRel_diagTwo_eqTwo`, by the axiom probe: 14 of the 27 here. The
13 others mention IC6, executions (`CompositeExecution`) or the cut union, whose relocations use
it, and #536's constructor chooses a diagram for each index and, of the principal solutions given,
one for each diagram: existence, not a runnable normalisation algorithm.

**Ledger** (plan §4). Scope: naturals. Generated here: `Naturals.DirectWitnesses.directCuts_holds`
(G1.comp, given S0.*, S1.syntax and S1.wire); `Naturals.DirectWitnesses.exists_directCuts`
(G1.comp, given S0.* and S1.wire); `Naturals.DirectWitnesses.cut_exists_execution_of_principal`
(G3.PM, given S0.* and S1.wire); `Naturals.DirectWitnesses.caseArrow_diagTwo`,
`Naturals.DirectWitnesses.caseArrow_eqTwo`, `Naturals.DirectWitnesses.outside_facingLinear` and
`Naturals.DirectWitnesses.facingLinearOrInstance_diagTwo_eqTwo` (G3.PM, given S0.* and S3.N);
`Naturals.DirectWitnesses.outsideRoute_diagram`, `Naturals.DirectWitnesses.exists_outsideExecution`,
`Naturals.DirectWitnesses.outsideRoute_holds` and `Naturals.DirectWitnesses.outsideComposite_holds`
(G3.PM, given S0.*, S1.wire and S3.N); `Naturals.DirectWitnesses.principalFamily_of_facing` and
`Naturals.DirectWitnesses.instanceCutExecutions_holds` (G3.PM, given S0.* and S1.wire). Support,
proved: `Naturals.DirectWitnesses.linearGuards_undistArrow`,
`Naturals.DirectWitnesses.linearGuards_distArrow`, `Naturals.DirectWitnesses.cutOf_diagTwo_eqTwo`
and `Naturals.DirectWitnesses.inScope_instance` (S0.exec);
`Naturals.DirectWitnesses.diagTwoCells_typed`, `Naturals.DirectWitnesses.eqTwoCells_typed`,
`Naturals.DirectWitnesses.arrowRel_diagTwo`, `Naturals.DirectWitnesses.arrowRel_eqTwo_pairSelf` and
`Naturals.DirectWitnesses.compRel_diagTwo_eqTwo` (S0.sequent);
`Naturals.DirectWitnesses.pairSelf_not_linear` (S0.pres);
`Naturals.DirectWitnesses.outsideSolution_principal`, `Naturals.DirectWitnesses.instanceSubst`,
`Naturals.DirectWitnesses.pmPrincipal_instanceSubst` and
`Naturals.DirectWitnesses.principalFamily_of_pmPrincipal` (G3.PM). Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.DirectWitnesses`, for the statements;
`CaseTyped.Naturals.PMCutsProofs`, for #558's cuts, and through it #536's constructor
(`CaseTyped.CutDischarge`); `CaseTyped.DirectWitnessesProofs`, for the direct arrow's lemmas, and
through it #559's. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace DirectWitnesses

/-! ## Item 1: the direct arrow's actual cuts against the inverse -/

/-- **#559's inverse has linear guards** (support; ledger S0.exec): each guard
`pair(x, inj_c y)` has the variable list `[0, 1]`. No choice. -/
theorem linearGuards_undistArrow : PMCuts.LinearGuards ArrowQuotientDistributive.undistArrow := by
  intro j q u h
  obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := ArrowQuotientDistributive.rayRef_undistArrow h
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    show (varOccurrences _).Nodup
    rw [show varOccurrences (pairTerm X (injTerm c (.var 1)) : Term signature) = [0, 1] by
      cases c <;> rfl]
    decide
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The direct arrow has linear guards** (support; ledger S0.exec): each guard `inj_c(pair(x, y))`
has the variable list `[0, 1]`. No choice. -/
theorem linearGuards_distArrow : PMCuts.LinearGuards CaseTyped.DirectWitnesses.distArrow := by
  intro j q u h
  obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := CaseTyped.DirectWitnesses.rayRef_distArrow h
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    show (varOccurrences _).Nodup
    rw [show varOccurrences (injTerm c (pairTerm X (.var 1)) : Term signature) = [0, 1] by
      cases c <;> rfl]
    decide
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **The direct arrow's two cuts against the inverse have actual executions, with no `HMGU`, over a
signature with a closed value of each sort** (generated; ledger G1.comp, given S0.* and S1.wire; the
review of #559, 6178183346, item 6): both are representatives at every three sorts
(`DirectWitnesses.caseArrow_distArrow`, #559's `caseArrow_undistArrow`), and the second factor has
linear guards either way round (`Naturals.DirectWitnesses.linearGuards_undistArrow`,
`Naturals.DirectWitnesses.linearGuards_distArrow`), so #558's `PMCuts.linearCutExecutions_holds`,
clause 3, gives a `CompositeExecution 1` of each. Existence of actual executions. -/
theorem exists_directCuts {S : SortSignature} {d : CaseSort S.Base → Term signature}
    (hd : ∀ s, IsValue S s (d s)) (A B C : CaseSort S.Base) :
    (∃ E, CompositeExecution 1 CaseTyped.DirectWitnesses.distArrow
        ArrowQuotientDistributive.undistArrow E) ∧
      ∃ E, CompositeExecution 1 ArrowQuotientDistributive.undistArrow
        CaseTyped.DirectWitnesses.distArrow E :=
  ⟨PMCuts.linearCutExecutions_holds.2.2 S _ _ _
      ⟨_, CaseTyped.DirectWitnesses.caseArrow_distArrow hd A B C⟩
      ⟨_, ArrowQuotientDistributive.caseArrow_undistArrow hd A B C⟩ linearGuards_undistArrow,
    PMCuts.linearCutExecutions_holds.2.2 S _ _ _
      ⟨_, ArrowQuotientDistributive.caseArrow_undistArrow hd A B C⟩
      ⟨_, CaseTyped.DirectWitnesses.caseArrow_distArrow hd A B C⟩ linearGuards_distArrow⟩

/-- **`Naturals.DirectWitnesses.directCuts`, proved** (generated; ledger G1.comp, given S0.*,
S1.syntax and S1.wire; the review of #559, 6178183346, item 6):
1. `FacingLinear` both ways round, the second factor's guards being linear
   (`PMCuts.facingLinear_of_linearGuards`);
2. the two cuts' executions (`Naturals.DirectWitnesses.exists_directCuts`), each `≃_c` to the
   identity star (`DirectWitnesses.directInverseLaws_holds`);
3. the direct arrow as the representative of `dist` (`DirectWitnesses.dist_eq_directDist`), with
   both.
No `HMGU`. Not the canonical construction's own execution with no `HMGU`. -/
theorem directCuts_holds : directCuts := by
  refine ⟨PMCuts.facingLinear_of_linearGuards linearGuards_undistArrow,
    PMCuts.facingLinear_of_linearGuards linearGuards_distArrow, fun S O K d hd A B C => ?_,
    fun S O K d hd hj hk hkc hπ hpc hpk hex hA hc A B C => ?_⟩
  · obtain ⟨⟨E₁, hE₁⟩, E₂, hE₂⟩ := exists_directCuts hd A B C
    exact ⟨⟨E₁, hE₁,
        (CaseTyped.DirectWitnesses.directInverseLaws_holds S O K d hd A B C E₁).1 hE₁⟩,
      E₂, hE₂, (CaseTyped.DirectWitnesses.directInverseLaws_holds S O K d hd A B C E₂).2 hE₂⟩
  · exact ⟨⟨_, CaseTyped.DirectWitnesses.caseArrow_distArrow hd A B C⟩,
      (CaseTyped.DirectWitnesses.dist_eq_directDist O K hd
        (CaseTyped.DirectWitnesses.distArrow_at hd) hj hk hkc hπ hpc hpk hex hA hc A B C).symm,
      (exists_directCuts hd A B C).1, (exists_directCuts hd A B C).2,
      fun E hE => (CaseTyped.DirectWitnesses.directInverseLaws_holds S O K d hd A B C E).1 hE,
      fun E hE => (CaseTyped.DirectWitnesses.directInverseLaws_holds S O K d hd A B C E).2 hE⟩

/-! ## A cut's execution from a principal solution of each diagram

#558's step 6 (`PMCuts.cut_exists_execution`), with the principal solutions as a hypothesis in place
of #538's unifier: #536's constructor at the family of the solvable pairs. -/

/-- **A cut has an execution once every correct saturated diagram of it has a principal solution,
with no `HMGU`** (generated; ledger G3.PM, given S0.* and S1.wire; the review of #558, 7391521504,
item 5): #536's constructor (`tableExecution_of_principalFamily`) at the family indexed by the
solvable pairs, coded `j + N·k` below `M·N` for bounds `M` and `N` of the two supports, each with a
correct saturated diagram through it (#558's `PMCuts.diagramClasses_holds`, clause 2), two indices
with isomorphic diagrams being one and every correct saturated diagram isomorphic to an indexed one
(clauses 1 and 3), each with the principal solution the hypothesis gives. #558's
`PMCuts.cut_exists_execution` with its step 5 replaced by the hypothesis, the rest as it is. An
actual execution, `IsExecution` as defined; the constructor chooses the diagrams and, of the
principal solutions given, one for each. No `HMGU`, and no unifier is searched for. -/
theorem cut_exists_execution_of_principal {S : SortSignature}
    {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat} {B : CaseSort S.Base}
    {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}
    (hcut : PMCuts.CutOf κ a b c B ρ₀ ρ₁ f g)
    (hp : ∀ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD, δ.CorrectSaturated →
      Nonempty (ScopedEquation.PrincipalFamilySolution δ.equation)) :
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E := by
  obtain ⟨M, hM⟩ := hcut.2.1.support
  obtain ⟨N, hN⟩ := hcut.2.2.2.1.support
  have hcl := PMCuts.diagramClasses_holds S κ a b c B ρ₀ ρ₁ f g hcut
  have hD : ∀ m : {m : Nat // m < M * N ∧ SolvablePair f g (m / N) (m % N)},
      ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD,
        δ.CorrectSaturated ∧ PMCuts.PassesThrough δ (m.1 / N) (m.1 % N) :=
    fun m => hcl.2.1 _ _ m.2.2
  show ∃ E, IsExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
    (compositeUnion b ρ₀ ρ₁ f g) E
  refine tableExecution_of_principalFamily Subtype.val (fun _ _ h => Subtype.ext h)
    (fun m => Classical.choose (hD m)) (fun m => (Classical.choose_spec (hD m)).1)
    (fun m m' h => ?_) (fun δ hδ => ?_) fun m => hp _ (Classical.choose_spec (hD m)).1
  · obtain ⟨e₁, e₂⟩ := (hcl.2.2 _ _ _ _ _ _ (Classical.choose_spec (hD m)).1
      (Classical.choose_spec (hD m')).1 (Classical.choose_spec (hD m)).2
      (Classical.choose_spec (hD m')).2).mp h
    exact Subtype.ext (by rw [← Nat.mod_add_div m.1 N, ← Nat.mod_add_div m'.1 N, e₁, e₂])
  · obtain ⟨k, j, hpt, hkj⟩ := hcl.1 δ hδ
    have hk : (f k).isSome = true := by
      obtain ⟨_, _, _, _, hq, -⟩ := hkj
      exact RawConstellation.isSome_of_rayRef hq
    have hj : (g j).isSome = true := by
      obtain ⟨_, _, _, _, -, hq', -⟩ := hkj
      exact RawConstellation.isSome_of_rayRef hq'
    have hkM := hM k hk
    have hjN := hN j hj
    have hN0 : 0 < N := by omega
    have hmk : (j + N * k) / N = k := by
      rw [Nat.add_mul_div_left _ _ hN0, Nat.div_eq_of_lt hjN, Nat.zero_add]
    have hmj : (j + N * k) % N = j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjN]
    have hlt : j + N * k < M * N := by
      have h := Nat.mul_le_mul_left N (show k + 1 ≤ M by omega)
      rw [Nat.mul_add_one, Nat.mul_comm N M] at h
      omega
    refine ⟨⟨j + N * k, hlt, by rw [hmk, hmj]; exact hkj⟩, ?_⟩
    have hspec := Classical.choose_spec (hD ⟨j + N * k, hlt, by rw [hmk, hmj]; exact hkj⟩)
    exact (hcl.2.2 _ _ _ _ _ _ hδ hspec.1 hpt hspec.2).mpr ⟨hmk.symm, hmj.symm⟩

/-! ## Item 2: a direct witness outside `FacingLinear`

#558's boundary pair at N's signature, restated cell for cell: the diagonal and the equality test,
case-defined; outside #558's solver and inside the family; the explicit principal solution of every
correct saturated diagram of their cut; an actual execution by #536's constructor; its relation and
its class-level composite. -/

section Boundary

/-- **The diagonal's cell is typed, its output over its guard's variable** (support; ledger
S0.sequent): `x : 2` puts `x` in `T_2` and `pair(x, x)` in `T_{2 × 2}`. As in #558's
`PMCuts.calDiag_caseArrow`. No choice. -/
theorem diagTwoCells_typed : ∀ c ∈ diagTwoCells, InT natSignature c.1 sortTwo c.2.1 ∧
    InT natSignature c.1 (.prod sortTwo sortTwo) c.2.2 ∧ ∀ x, c.2.2.HasVar x → c.2.1.HasVar x := by
  intro c hc
  have hv : InT natSignature (fun _ => some sortTwo) sortTwo X :=
    .var ⟨rfl, ⟨_, isValue_natValue sortTwo⟩⟩
  rw [List.mem_singleton.mp hc]
  exact ⟨hv, .pair hv hv, fun x hx => (hasVar_pairTerm.mp hx).elim id id⟩

/-- **The diagonal `2 → 2 × 2` is a case-defined arrow** (generated; ledger G3.PM, given S0.* and
S3.N): one cell, its guard a variable, so exhaustive, every sort of N's signature being inhabited
(`isValue_natValue`); #558's `PMCuts.calDiag_caseArrow` at `2`, restated, its calibration being
imported by nothing. -/
theorem caseArrow_diagTwo :
    CaseArrow (arrowQuotientTyping (S := natSignature) sortTwo (.prod sortTwo sortTwo)) 0 1
      diagTwo :=
  caseArrow_cellSplit isValue_natValue rfl rfl diagTwoCells_typed (List.pairwise_singleton _ _)
    fun v hv' => ⟨_, List.mem_singleton_self _, fun _ => v, fun _ s' h => by
      cases Option.some.inj h
      exact hv', rfl⟩

/-- **The equality test's cells are typed, their outputs closed** (support; ledger S0.sequent):
`pair(x, x)` with `x : 2`, `pair(a, b)` and `pair(b, a)` in `T_{2 × 2}`, and `a`, `b` in `T_2`. As
in #558's `PMCuts.calEqTwo_caseArrow`. No choice. -/
theorem eqTwoCells_typed : ∀ c ∈ eqTwoCells, InT natSignature c.1 (.prod sortTwo sortTwo) c.2.1 ∧
    InT natSignature c.1 sortTwo c.2.2 ∧ ∀ x, c.2.2.HasVar x → c.2.1.HasVar x := by
  have hA : IsValue natSignature sortTwo valueA := isValue_two_iff.mpr (.inl rfl)
  have hB : IsValue natSignature sortTwo valueB := isValue_two_iff.mpr (.inr rfl)
  have hv : InT natSignature (fun _ => some sortTwo) sortTwo X := .var ⟨rfl, ⟨_, hA⟩⟩
  have hc : ∀ {Γ : SortCtx natSignature} {v : Term signature}, IsValue natSignature sortTwo v →
      InT natSignature Γ sortTwo v := fun h => InTWith.mono (fun _ _ h => h.elim) h
  have hnv : ∀ {v : Term signature}, IsValue natSignature sortTwo v → ∀ x, ¬ v.HasVar x :=
    fun h x hx => by
      have hm := mem_varOccurrences_iff.mpr hx
      rw [varOccurrences_eq_nil_of_isValue h] at hm
      exact nomatch hm
  intro c hc'
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact ⟨.pair hv hv, hc hA, fun x hx => (hnv hA x hx).elim⟩
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact ⟨.pair (hc hA) (hc hB), hc hB, fun x hx => (hnv hB x hx).elim⟩
  rw [List.mem_singleton.mp hc']
  exact ⟨.pair (hc hB) (hc hA), hc hB, fun x hx => (hnv hB x hx).elim⟩

/-- **The equality test `2 × 2 → 2` is a case-defined arrow** (generated; ledger G3.PM, given S0.*
and S3.N): its guards are typed and its outputs closed
(`Naturals.DirectWitnesses.eqTwoCells_typed`); no two unify, `a ≠ b` (`inlTerm_ne_inrTerm`); and
every closed value `pair(c, d)` of `2 × 2` is an instance of one, by the four cases of `c` and `d`
(`isValue_two_iff`). #558's `PMCuts.calEqTwo_caseArrow`, restated, its calibration being imported
by nothing. -/
theorem caseArrow_eqTwo :
    CaseArrow (arrowQuotientTyping (S := natSignature) (.prod sortTwo sortTwo) sortTwo) 0 1
      eqTwo := by
  have hA : IsValue natSignature sortTwo valueA := isValue_two_iff.mpr (.inl rfl)
  have hB : IsValue natSignature sortTwo valueB := isValue_two_iff.mpr (.inr rfl)
  have hAB : valueA ≠ valueB := inlTerm_ne_inrTerm
  have hgA : ∀ θ : Nat → Term signature, Term.subst θ valueA = valueA :=
    Term.subst_of_ground (ground_of_isValue hA)
  have hgB : ∀ θ : Nat → Term signature, Term.subst θ valueB = valueB :=
    Term.subst_of_ground (ground_of_isValue hB)
  have hcov : ∀ c ∈ eqTwoCells, ∀ θ, ClosedSorted natSignature c.1 θ →
      FamilyCovers natSignature (eqTwoCells.map fun c => (c.1, c.2.1)) (Term.subst θ c.2.1) :=
    fun c hc θ hθ => ⟨(c.1, c.2.1), List.mem_map_of_mem hc, θ, hθ, rfl⟩
  refine caseArrow_cellSplit isValue_natValue rfl rfl eqTwoCells_typed ?_ fun v hv' => ?_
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
        FamilyCovers natSignature (eqTwoCells.map fun c => (c.1, c.2.1)) (pairTerm e e) :=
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

/-- **`pair(x, x)` is not linear** (support; ledger S0.pres): its variable occurrences are `[0, 0]`.
#558's `PMCuts.not_linearTerm_pairTerm_self`, restated, its calibration being imported by nothing.
No choice. -/
theorem pairSelf_not_linear : ¬ LinearTerm (pairTerm X X : Term signature) := fun h => by
  have h' : [0, 0].Nodup := by
    rw [show [0, 0] = varOccurrences (pairTerm X X : Term signature) from rfl]
    exact h
  exact (List.nodup_cons.mp h').1 (List.mem_singleton_self 0)

/-- **Outside #558's solver** (generated; ledger G3.PM, given S0.* and S3.N): the diagonal's output
`pair(x, x)` faces the equality test's first guard `pair(x, x)`, neither linear, so `FacingLinear`
fails; and that guard is not linear, so `LinearGuards` fails. As #558's `fixtureOutsideRoute`'s
first two clauses. No choice. -/
theorem outside_facingLinear :
    ¬ PMCuts.FacingLinear diagTwo eqTwo ∧ ¬ PMCuts.LinearGuards eqTwo := by
  have hout : diagTwo.rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) (pairTerm X X)) :=
    rayRef_cellSplit.mpr ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
  have hin : eqTwo.rayRef 0 0 =
      some (LocalisedStellar.siteRay true (rootSite 0) (pairTerm X X)) :=
    rayRef_cellSplit.mpr ⟨_, rfl, .inl ⟨rfl, rfl⟩⟩
  exact ⟨fun h => (h 0 1 _ 0 0 _ hout hin).elim pairSelf_not_linear pairSelf_not_linear,
    fun h => pairSelf_not_linear (h 0 0 _ hin)⟩

/-- **Inside the family** (generated; ledger G3.PM, given S0.* and S3.N): the diagonal's one output
`pair(x, x)` faces the equality test's guards; the first, `pair(x, x)`, is an instance of it, by the
identity substitution; the other two, `pair(a, b)` and `pair(b, a)`, are ground, so linear. No
choice. -/
theorem facingLinearOrInstance_diagTwo_eqTwo : FacingLinearOrInstance diagTwo eqTwo := by
  intro k q t j q' u hq hq' _
  obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_cellSplit.mp hq
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  obtain ⟨c', hc', hu'⟩ : ∃ c', eqTwoCells[j]? = some c' ∧ u = c'.2.1 := by
    obtain ⟨c', hc', ⟨-, he'⟩ | ⟨-, he'⟩⟩ := rayRef_cellSplit.mp hq'
    · exact ⟨c', hc', (LocalisedStellar.siteRay_inj he').2.2⟩
    · exact absurd (LocalisedStellar.siteRay_inj he').1 (by decide)
  rw [(LocalisedStellar.siteRay_inj he).2.2, hu']
  have hcm : c ∈ diagTwoCells := List.mem_of_getElem? hc
  rw [List.mem_singleton.mp hcm]
  have hcm' : c' ∈ eqTwoCells := List.mem_of_getElem? hc'
  rcases List.mem_cons.mp hcm' with rfl | hcm'
  · exact .inr (.inr (.inl ⟨fun z => .var z, (Term.subst_var _).symm⟩))
  rcases List.mem_cons.mp hcm' with rfl | hcm'
  · refine .inr (.inl ?_)
    show (varOccurrences (pairTerm valueA valueB : Term signature)).Nodup
    rw [show varOccurrences (pairTerm valueA valueB : Term signature) = [] from rfl]
    exact List.nodup_nil
  rw [List.mem_singleton.mp hcm']
  refine .inr (.inl ?_)
  show (varOccurrences (pairTerm valueB valueA : Term signature)).Nodup
  rw [show varOccurrences (pairTerm valueB valueA : Term signature) = [] from rfl]
  exact List.nodup_nil

/-- **The boundary pair's cut, at relocations of a composite** (support; ledger S0.exec): at any
typing with `2`, `2 × 2` and `2` at the atoms `0`, `1` and `2`, the diagonal and the equality test
are R_c-shaped (`Naturals.DirectWitnesses.caseArrow_diagTwo`,
`Naturals.DirectWitnesses.caseArrow_eqTwo`), so per-star arrows with a star
(`perStarArrow_of_rcShaped`, `exists_occurs_of_rcShaped`): a `PMCuts.CutOf` at the cut sort
`2 × 2`, as #558's `PMCuts.linearCutExecutions_holds` builds one. -/
theorem cutOf_diagTwo_eqTwo {κ : Nat → Option (CaseSort natSignature.Base)}
    (h0 : κ 0 = some sortTwo) (h1 : κ 1 = some (.prod sortTwo sortTwo)) (h2 : κ 2 = some sortTwo)
    {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁) :
    PMCuts.CutOf κ 0 1 2 (.prod sortTwo sortTwo) ρ₀ ρ₁ diagTwo eqTwo := by
  have hf := ((arrowQuotientCaseArrow_typing_iff h0 h1).mpr caseArrow_diagTwo).1.toRcShaped
  have hg := ((arrowQuotientCaseArrow_typing_iff h1 h2).mpr caseArrow_eqTwo).1.toRcShaped
  exact ⟨h1, perStarArrow_of_rcShaped h0 hf, exists_occurs_of_rcShaped hf,
    perStarArrow_of_rcShaped h1 hg, exists_occurs_of_rcShaped hg, hρ⟩

/-- **The explicit solution solves the boundary pair's wire equations, principally** (support;
ledger G3.PM; the review of #558, 7391521504, item 5: "easily unifiable by hand after scoping"): for
three distinct vertices, `outsideSolution` sends `pair(x₀, x₀)`, the wire's variable `x₁` and
`pair(x₂, x₂)` to one term, `pair(x₀, x₀)`; and every substitution `ρ` that does so has
`ρ ∘ outsideSolution = ρ`, variable by variable: at `x₁` by the first equation, at `x₂` since
`pair(ρ x₀, ρ x₀) = pair(ρ x₂, ρ x₂)`, and elsewhere trivially. The codes of `(v, 0)` at the three
vertices are distinct, `ScopeCode.forFin` being injective. Equalities of terms. No choice. -/
theorem outsideSolution_principal {n : Nat} {v₀ v₁ v₂ : Fin n} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂)
    (h12 : v₁ ≠ v₂) :
    (Term.subst (outsideSolution n v₀ v₁ v₂) (PMCuts.inScope n v₀ (pairTerm X X)) =
        outsideSolution n v₀ v₁ v₂ ((ScopeCode.forFin n).encode v₁ 0) ∧
      outsideSolution n v₀ v₁ v₂ ((ScopeCode.forFin n).encode v₁ 0) =
        Term.subst (outsideSolution n v₀ v₁ v₂) (PMCuts.inScope n v₂ (pairTerm X X))) ∧
    ∀ ρ : Nat → Term signature,
      Term.subst ρ (PMCuts.inScope n v₀ (pairTerm X X)) = ρ ((ScopeCode.forFin n).encode v₁ 0) ∧
          ρ ((ScopeCode.forFin n).encode v₁ 0) =
            Term.subst ρ (PMCuts.inScope n v₂ (pairTerm X X)) →
        ∀ z, Term.subst ρ (outsideSolution n v₀ v₁ v₂ z) = ρ z := by
  have code : ∀ {v w : Fin n},
      (ScopeCode.forFin n).encode v 0 = (ScopeCode.forFin n).encode w 0 → v = w :=
    fun h => ((ScopeCode.forFin n).injective h).1
  have c01 : (ScopeCode.forFin n).encode v₀ 0 ≠ (ScopeCode.forFin n).encode v₁ 0 :=
    fun h => h01 (code h)
  have c02 : (ScopeCode.forFin n).encode v₀ 0 ≠ (ScopeCode.forFin n).encode v₂ 0 :=
    fun h => h02 (code h)
  have c21 : (ScopeCode.forFin n).encode v₂ 0 ≠ (ScopeCode.forFin n).encode v₁ 0 :=
    fun h => h12 (code h).symm
  have hpair : ∀ (θ : Nat → Term signature) (v : Fin n),
      Term.subst θ (PMCuts.inScope n v (pairTerm X X)) =
        pairTerm (θ ((ScopeCode.forFin n).encode v 0)) (θ ((ScopeCode.forFin n).encode v 0)) :=
    fun θ v => by
      rw [PMCuts.subst_inScope, subst_pairTerm]
      rfl
  have s0 : outsideSolution n v₀ v₁ v₂ ((ScopeCode.forFin n).encode v₀ 0) =
      .var ((ScopeCode.forFin n).encode v₀ 0) :=
    (ite_eq_right c01).trans (ite_eq_right c02)
  have s1 : outsideSolution n v₀ v₁ v₂ ((ScopeCode.forFin n).encode v₁ 0) =
      pairTerm (.var ((ScopeCode.forFin n).encode v₀ 0))
        (.var ((ScopeCode.forFin n).encode v₀ 0)) :=
    ite_eq_left rfl
  have s2 : outsideSolution n v₀ v₁ v₂ ((ScopeCode.forFin n).encode v₂ 0) =
      .var ((ScopeCode.forFin n).encode v₀ 0) :=
    (ite_eq_right c21).trans (ite_eq_left rfl)
  refine ⟨⟨by rw [hpair, s0, s1], by rw [hpair, s2, s1]⟩, fun ρ ⟨h₁, h₂⟩ z => ?_⟩
  rw [hpair] at h₁ h₂
  by_cases hz1 : z = (ScopeCode.forFin n).encode v₁ 0
  · rw [hz1, s1, subst_pairTerm]
    exact h₁
  · by_cases hz2 : z = (ScopeCode.forFin n).encode v₂ 0
    · rw [hz2, s2]
      exact (pairTerm_inj (h₁.trans h₂)).1
    · have hz : outsideSolution n v₀ v₁ v₂ z = .var z :=
        (ite_eq_right hz1).trans (ite_eq_right hz2)
      rw [hz]
      rfl

/-- **Every correct saturated diagram of the boundary pair's cut has the explicit principal
solution, with no `HMGU`** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N; the review of
#558, 7391521504, item 5: "Its facing nonlinear pair `pair(x,x)=pair(y,y)` is easily unifiable by
hand after scoping … a certified bridge must satisfy the exact scoped/source-grammar contracts"):
at every relocations of a composite,
- the diagram is the chain of a star `k` of the diagonal, the wire and a star `j` of the equality
  test (#558's `PMCuts.cellOutputsGuards_holds`); `k = 0`, the diagonal's one star, with the output
  `pair(x, x)`; and the pair is solvable (`composite_solvablePair_perStar_at`), so `j = 0`: the
  other guards `pair(a, b)` and `pair(b, a)` are ground and do not unify with `pair(x, x)`,
  `a ≠ b`;
- its reified equations are the two wire equations (#558's `PMCuts.wireEquations_holds`), which
  `outsideSolution` solves principally (`Naturals.DirectWitnesses.outsideSolution_principal`), so,
  read back through `liftTerm`, it is a `ScopedEquation.PrincipalFamilySolution` of them (#558's
  `PMCuts.principalFamily_of_unscoped`).
Equalities of vertex labels and of scoped terms. No unifier is searched for. -/
theorem outsideRoute_diagram {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁)
    (δ : LinkDiagram (compositeUnion 1 ρ₀ ρ₁ diagTwo eqTwo) DualD) (hδ : δ.CorrectSaturated) :
    ∃ v₀ v₁ v₂ : Fin δ.graph.vertexCount,
      δ.map.vertex v₀ = 0 ∧ δ.map.vertex v₁ = 2 ∧ δ.map.vertex v₂ = 1 ∧
        (∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) ∧
        ∃ w : ScopedEquation.PrincipalFamilySolution δ.equation, ∀ v y,
          w.substitution v y = liftTerm δ.connected.1
            (outsideSolution δ.graph.vertexCount v₀ v₁ v₂
              ((ScopeCode.forFin δ.graph.vertexCount).encode v y)) := by
  have hcut := cutOf_diagTwo_eqTwo (κ := fun n => ([sortTwo, .prod sortTwo sortTwo, sortTwo] :
    List (CaseSort natSignature.Base))[n]?) rfl rfl rfl hρ
  obtain ⟨v₀, v₁, v₂, k, j, q, q', t, u, -, -, hv₀, hv₁, hv₂, hcases, hq, hq', -, -, -⟩ :=
    PMCuts.cellOutputsGuards_holds.2 natSignature _ 0 1 2 _ ρ₀ ρ₁ diagTwo eqTwo hcut δ hδ
  obtain ⟨q₀, t₀, q₀', u₀, hq₀, hq₀', α, β, e⟩ :=
    composite_solvablePair_perStar_at hρ hcut.2.1 hcut.2.2.1 hcut.2.2.2.1 hcut.2.2.2.2.1 hδ hv₀ hv₂
  rw [hcut.2.1.shape.payload_eq hq₀ hq, hcut.2.2.2.1.shape.payload_eq hq₀' hq'] at e
  -- the diagonal's star: its one star, with the output `pair(x, x)`
  have hkt : k = 0 ∧ t = pairTerm X X := by
    obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_cellSplit.mp hq
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    rcases k with _ | k
    · have hc' : (fun _ => some sortTwo, X, pairTerm X X) = c := Option.some.inj hc
      subst hc'
      exact ⟨rfl, (LocalisedStellar.siteRay_inj he).2.2⟩
    · simp [diagTwoCells] at hc
  obtain ⟨rfl, rfl⟩ := hkt
  -- the equality test's star: the first, the other two guards not unifying with `pair(x, x)`
  have hA : IsValue natSignature sortTwo valueA := isValue_two_iff.mpr (.inl rfl)
  have hB : IsValue natSignature sortTwo valueB := isValue_two_iff.mpr (.inr rfl)
  have hgA : ∀ θ : Nat → Term signature, Term.subst θ valueA = valueA :=
    Term.subst_of_ground (ground_of_isValue hA)
  have hgB : ∀ θ : Nat → Term signature, Term.subst θ valueB = valueB :=
    Term.subst_of_ground (ground_of_isValue hB)
  have hju : j = 0 ∧ u = pairTerm X X := by
    obtain ⟨c, hc, hu'⟩ : ∃ c, eqTwoCells[j]? = some c ∧ u = c.2.1 := by
      obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_cellSplit.mp hq'
      · exact ⟨c, hc, (LocalisedStellar.siteRay_inj he).2.2⟩
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
    rw [hu'] at e ⊢
    rcases j with _ | _ | _ | j
    · have hc' : (fun _ => some sortTwo, pairTerm X X, valueA) = c := Option.some.inj hc
      subst hc'
      exact ⟨rfl, rfl⟩
    · have hc' : (fun _ => none, pairTerm valueA valueB, valueB) = c := Option.some.inj hc
      subst hc'
      rw [subst_pairTerm, subst_pairTerm, hgA, hgB] at e
      obtain ⟨e₁, e₂⟩ := pairTerm_inj e
      exact absurd (e₁.symm.trans e₂) inlTerm_ne_inrTerm
    · have hc' : (fun _ => none, pairTerm valueB valueA, valueB) = c := Option.some.inj hc
      subst hc'
      rw [subst_pairTerm, subst_pairTerm, hgA, hgB] at e
      obtain ⟨e₁, e₂⟩ := pairTerm_inj e
      exact absurd (e₂.symm.trans e₁) inlTerm_ne_inrTerm
    · simp [eqTwoCells] at hc
  obtain ⟨rfl, rfl⟩ := hju
  have h01 : v₀ ≠ v₁ := fun h => by
    rw [h, hv₁] at hv₀
    omega
  have h02 : v₀ ≠ v₂ := fun h => by
    rw [h, hv₂] at hv₀
    omega
  have h12 : v₁ ≠ v₂ := fun h => by
    rw [h, hv₂] at hv₁
    omega
  obtain ⟨hsol, hprin⟩ := outsideSolution_principal h01 h02 h12
  have hwire := PMCuts.wireEquations_holds natSignature _ 0 1 2 _ ρ₀ ρ₁ diagTwo eqTwo hcut δ hδ.2
    v₀ v₁ v₂ 0 0 q q' (pairTerm X X) (pairTerm X X) hv₀ hv₁ hv₂ hcases hq hq'
  obtain ⟨w, hw⟩ := PMCuts.principalFamily_of_unscoped δ.connected.1 (P := δ.equation)
    (outsideSolution δ.graph.vertexCount v₀ v₁ v₂) ((hwire _).mpr hsol)
    fun ρ hρ' => hprin ρ ((hwire ρ).mp hρ')
  exact ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hcases, w, hw⟩

/-- **The boundary pair's cut has an actual execution, with no `HMGU`** (generated; ledger G3.PM,
given S0.*, S1.wire and S3.N; the review of #558, 7391521504, item 5: "a direct HMGU-free positive
witness"): at every relocations of a composite, #536's constructor, through
`Naturals.DirectWitnesses.cut_exists_execution_of_principal`, at the explicit principal solutions
(`Naturals.DirectWitnesses.outsideRoute_diagram`). An actual execution, `IsExecution` unchanged. -/
theorem exists_outsideExecution {ρ₀ ρ₁ : SiteRelocation} (hρ : CompositeRelocations ρ₀ ρ₁) :
    ∃ E, WiredCutExecution (.negAtom 1) (2, []) (3, []) (ρ₀.relocate diagTwo) (ρ₁.relocate eqTwo)
      E :=
  cut_exists_execution_of_principal (cutOf_diagTwo_eqTwo (κ := fun n =>
      ([sortTwo, .prod sortTwo sortTwo, sortTwo] : List (CaseSort natSignature.Base))[n]?)
      rfl rfl rfl hρ) fun δ hδ =>
    let ⟨_, _, _, _, _, _, _, w, _⟩ := outsideRoute_diagram hρ δ hδ
    ⟨w⟩

end Boundary

/-- **`Naturals.DirectWitnesses.outsideRoute`, proved** (generated; ledger G3.PM, given S0.*,
S1.wire and S3.N; the review of #558, 7391521504, item 5):
1. `Naturals.DirectWitnesses.caseArrow_diagTwo` and `Naturals.DirectWitnesses.caseArrow_eqTwo`;
2. `Naturals.DirectWitnesses.outside_facingLinear` and
   `Naturals.DirectWitnesses.facingLinearOrInstance_diagTwo_eqTwo`;
3. `Naturals.DirectWitnesses.outsideRoute_diagram`;
4. `Naturals.DirectWitnesses.exists_outsideExecution`, and at R00's root relocations
   (`compositeRelocations_root`) a `CompositeExecution 1`.
No `HMGU`. -/
theorem outsideRoute_holds : outsideRoute :=
  ⟨caseArrow_diagTwo, caseArrow_eqTwo, outside_facingLinear.1, outside_facingLinear.2,
    facingLinearOrInstance_diagTwo_eqTwo, fun _ _ hρ δ hδ => outsideRoute_diagram hρ δ hδ,
    fun _ _ hρ => exists_outsideExecution hρ,
    let ⟨E, hE⟩ := exists_outsideExecution compositeRelocations_root
    ⟨E, _, _, compositeRelocations_root, hE⟩⟩

/-! ## The boundary pair's composite: its relation and its class -/

section Composite

/-- **The relation of the diagonal** (support; ledger S0.sequent): `x ↦ pair(x, x)`, for the
closed values `x` of `2`, and nothing else; the cell's relation (`arrowRel_cellSplit_iff`). An
equality of relations. -/
theorem arrowRel_diagTwo (x y : Term signature) :
    arrowQuotientRel (S := natSignature) sortTwo (.prod sortTwo sortTwo) diagTwo x y ↔
      IsValue natSignature sortTwo x ∧ y = pairTerm x x := by
  refine (arrowRel_cellSplit_iff
    (κ := arrowQuotientTyping (S := natSignature) sortTwo (.prod sortTwo sortTwo)) (a := 0) (b := 1)
    isValue_natValue rfl rfl diagTwoCells_typed).trans ?_
  constructor
  · rintro ⟨c, hc, σ, hσ, rfl, rfl⟩
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨hσ 0 _ rfl, subst_pairTerm σ X X⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨_, List.mem_singleton_self _, fun _ => x, fun _ s h => by
      cases Option.some.inj h
      exact hx, rfl, subst_pairTerm _ X X⟩

/-- **The relation of the equality test on a diagonal pair** (support; ledger S0.sequent): for a
closed value `x` of `2`, it relates `pair(x, x)` to `a`, and to nothing else: the first cell does,
and the others' guards `pair(a, b)`, `pair(b, a)` are not diagonal, `a ≠ b`. An equality of
relations. -/
theorem arrowRel_eqTwo_pairSelf {x : Term signature} (hx : IsValue natSignature sortTwo x)
    (z : Term signature) :
    arrowQuotientRel (S := natSignature) (.prod sortTwo sortTwo) sortTwo eqTwo (pairTerm x x) z ↔
      z = valueA := by
  have hA : IsValue natSignature sortTwo valueA := isValue_two_iff.mpr (.inl rfl)
  have hB : IsValue natSignature sortTwo valueB := isValue_two_iff.mpr (.inr rfl)
  have hgA : ∀ θ : Nat → Term signature, Term.subst θ valueA = valueA :=
    Term.subst_of_ground (ground_of_isValue hA)
  have hgB : ∀ θ : Nat → Term signature, Term.subst θ valueB = valueB :=
    Term.subst_of_ground (ground_of_isValue hB)
  refine (arrowRel_cellSplit_iff
    (κ := arrowQuotientTyping (S := natSignature) (.prod sortTwo sortTwo) sortTwo) (a := 0) (b := 1)
    isValue_natValue rfl rfl eqTwoCells_typed).trans ?_
  constructor
  · rintro ⟨c, hc, σ, -, hg, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hgA σ
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [subst_pairTerm, hgA, hgB] at hg
      obtain ⟨e₁, e₂⟩ := pairTerm_inj hg
      exact absurd (e₁.trans e₂.symm) inlTerm_ne_inrTerm
    rw [List.mem_singleton.mp hc] at hg
    rw [subst_pairTerm, hgA, hgB] at hg
    obtain ⟨e₁, e₂⟩ := pairTerm_inj hg
    exact absurd (e₂.trans e₁.symm) inlTerm_ne_inrTerm
  · rintro rfl
    exact ⟨_, List.mem_cons_self, fun _ => x, fun _ s h => by
      cases Option.some.inj h
      exact hx, subst_pairTerm _ X X, hgA _⟩

/-- **The relational composite of the diagonal and the equality test is the constant `a`**
(support; ledger S0.sequent): `x ↦ pair(x, x) ↦ a`, for the closed values `x` of `2`. An equality
of relations. -/
theorem compRel_diagTwo_eqTwo (x z : Term signature) :
    (∃ y, arrowQuotientRel (S := natSignature) sortTwo (.prod sortTwo sortTwo) diagTwo x y ∧
        arrowQuotientRel (S := natSignature) (.prod sortTwo sortTwo) sortTwo eqTwo y z) ↔
      IsValue natSignature sortTwo x ∧ z = valueA := by
  constructor
  · rintro ⟨y, h₁, h₂⟩
    obtain ⟨hx, rfl⟩ := (arrowRel_diagTwo x y).mp h₁
    exact ⟨hx, (arrowRel_eqTwo_pairSelf hx z).mp h₂⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨_, (arrowRel_diagTwo x _).mpr ⟨hx, rfl⟩, (arrowRel_eqTwo_pairSelf hx _).mpr rfl⟩

end Composite

/-- **`Naturals.DirectWitnesses.outsideComposite`, proved** (generated; ledger G3.PM, given S0.*,
S1.wire and S3.N; the review of #558, 7391521504, item 5):
1. every execution is a representative with the relational composite, by Lemma A at N
   (`arrowQuotientLemmaA_at`, which takes no `HMGU`), the constant `a`
   (`Naturals.DirectWitnesses.compRel_diagTwo_eqTwo`);
2. #558's `PMCuts.classComposition_holds`, clause 2, at congruence at N
   (`arrowQuotientCongr_at`), for the class, and clause 4, at Result S at N
   (`arrowQuotientSeparation_at`), for its relation.
No `HMGU`; #558's class-level existence is read as a hypothesis, not substituted for the owner's. -/
theorem outsideComposite_holds : outsideComposite := by
  have hA := arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue
  refine ⟨fun E hE x z => ?_, fun hcl hf hg => ⟨fun E hE => ?_, fun x z => ?_⟩⟩
  · exact ((hA _ _ _ ⟨diagTwo, caseArrow_diagTwo⟩ ⟨eqTwo, caseArrow_eqTwo⟩ E hE).2 x z).trans
      (compRel_diagTwo_eqTwo x z)
  · exact (PMCuts.classComposition_holds natSignature).2.1 hcl hA
      (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue) _ _ _ ⟨diagTwo, hf⟩
      ⟨eqTwo, hg⟩ E hE
  · exact ((PMCuts.classComposition_holds natSignature).2.2.2
      (arrowQuotientSeparation_at natOracle) hcl hA _ _ _ _ _ x z).trans
      (compRel_diagTwo_eqTwo x z)

/-! ## The family: a linear side, or one side an instance of the other

A facing pair whose one side is an instance of the other has its matcher as a principal solution,
written out (`Naturals.DirectWitnesses.instanceSubst`); at a linear side, #538's unifier gives one,
as in #558's step 5. Either, extended at the wire's variable, is a principal solution of the
diagram's equations; #536's constructor then gives the cut's execution. -/

section Family

/-- **The matcher of an instance, as a substitution** (support; ledger G3.PM): `σ` on the variables
of `u`, the identity elsewhere. For `t = uσ` with `t` and `u` apart, a principal solution of
`t = u` (`Naturals.DirectWitnesses.pmPrincipal_instanceSubst`). The variables of `u` are read off
`varOccurrences`, a list, so the test is decidable. No choice. -/
def instanceSubst (σ : Nat → Term signature) (u : Term signature) : Nat → Term signature :=
  fun z => if z ∈ varOccurrences u then σ z else .var z

/-- **The matcher of an instance is a principal solution, in #538's sense** (support; ledger G3.PM;
the review of #558, 7391521504, item 5: "easily unifiable by hand after scoping"): for `t = uσ`,
`t` and `u` sharing no variable, `instanceSubst σ u` sends `u` to `t` and fixes `t`, so solves
`t = u`; every solution `ρ` has `ρ ∘ instanceSubst σ u = ρ`, since `uρ = tρ = u(σρ)` makes `ρ` and
`σρ` agree on the variables of `u` (`FreeTermLifts.eq_of_subst_eq`); it fixes every variable of
neither, and sends a variable of `u` to a term over those of `t`. At the empty sort context, whose
sorted clause is vacuous. No choice. -/
theorem pmPrincipal_instanceSubst {S : SortSignature} {σ : Nat → Term signature}
    {t u : Term signature} (ht : t = Term.subst σ u) (hap : ∀ z, t.HasVar z → ¬ u.HasVar z) :
    PMPrincipal S (fun _ => none) (fun z => t.HasVar z ∨ u.HasVar z)
      (fun ρ => Term.subst ρ t = Term.subst ρ u) (instanceSubst σ u) := by
  have hu : Term.subst (instanceSubst σ u) u = t := by
    rw [ht]
    exact Term.subst_congr_hasVar _ _ fun z hz => ite_eq_left (mem_varOccurrences_iff.mpr hz)
  have ht' : Term.subst (instanceSubst σ u) t = t :=
    (Term.subst_congr_hasVar _ (fun z => .var z) fun z hz =>
      ite_eq_right fun hm => hap z hz (mem_varOccurrences_iff.mp hm)).trans (Term.subst_var t)
  refine ⟨fun z s hz => (Option.some_ne_none s hz.1.symm).elim, ht'.trans hu.symm,
    fun ρ hρ z => ?_, fun z hz => ite_eq_right fun hm => hz (.inr (mem_varOccurrences_iff.mp hm)),
    fun z x hx => ?_⟩
  · by_cases hm : z ∈ varOccurrences u
    · rw [show instanceSubst σ u z = σ z from ite_eq_left hm]
      have e : Term.subst ρ u = Term.subst (fun y => Term.subst ρ (σ y)) u := by
        rw [← hρ, ht, SourceDualDescent.subst_subst]
      exact (FreeTermLifts.eq_of_subst_eq (mem_varOccurrences_iff.mp hm) e).symm
    · rw [show instanceSubst σ u z = .var z from ite_eq_right hm]
      rfl
  · by_cases hm : z ∈ varOccurrences u
    · rw [show instanceSubst σ u z = σ z from ite_eq_left hm] at hx
      have hzu := mem_varOccurrences_iff.mp hm
      refine .inr ⟨.inr hzu, .inl ?_⟩
      rw [ht]
      exact FreeTermLifts.hasVar_subst.mpr ⟨z, hzu, hx⟩
    · rw [show instanceSubst σ u z = .var z from ite_eq_right hm] at hx
      exact .inl hx.symm

/-- **An instance, read in two scopes, is an instance** (support; ledger S0.exec): if `t = uσ`, then
`t` in the scope of `v₀` is `u` in the scope of `v₂` under the substitution that reads a variable
of the scope of `v₂` back to `u`'s (`ScopeCode.forFinDecode`), applies `σ`, and reads the result
in the scope of `v₀`. No choice. -/
theorem inScope_instance {n : Nat} (hn : 0 < n) (v₀ v₂ : Fin n) {σ : Nat → Term signature}
    {t u : Term signature} (ht : t = Term.subst σ u) :
    PMCuts.inScope n v₀ t = Term.subst
      (fun z => PMCuts.inScope n v₀ (σ (ScopeCode.forFinDecode n hn z).2))
      (PMCuts.inScope n v₂ u) := by
  rw [PMCuts.subst_inScope, ht]
  unfold PMCuts.inScope
  rw [SourceDualDescent.subst_subst]
  refine Term.subst_congr_hasVar _ _ fun y _ => ?_
  rw [ScopeCode.forFinDecode_encode]

/-- **A principal solution of a diagram's facing pair, in #538's sense, gives one of the diagram's
equations** (support; ledger G3.PM; the review of #538, 6169801694, item 7: "factorization in
ScopedEquation.PrincipalFamilySolution"): at a saturated diagram of a cut, through a star `k` of
`f`, the wire and a star `j` of `g`, with the output `t` and the guard `u`: a principal solution
`θ₁` of `t = u` read in the scopes of `v₀` and `v₂`, under any sort context, extended at the wire's
variable (#558's `PMCuts.principal_extendAt`), solves the diagram's reified equations, which are the
wire equations (`PMCuts.wireEquations_holds`), and every solution factors through it; so, read
back through `liftTerm`, a `ScopedEquation.PrincipalFamilySolution`
(`PMCuts.principalFamily_of_unscoped`). The second half of #558's
`PMCuts.principalFactorisation_holds`, at any principal solution. With choice only through the cut
union's relocations, which its statement mentions: the solution is given, not chosen. -/
theorem principalFamily_of_pmPrincipal {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b c : Nat} {B : CaseSort S.Base} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}
    (hcut : PMCuts.CutOf κ a b c B ρ₀ ρ₁ f g)
    {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD} (hsat : δ.Saturated)
    {v₀ v₁ v₂ : Fin δ.graph.vertexCount} {k j q q' : Nat} {t u : Term signature}
    (hv₀ : δ.map.vertex v₀ = 4 * k) (hv₁ : δ.map.vertex v₁ = 2)
    (hv₂ : δ.map.vertex v₂ = 2 * j + 1) (hcases : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂)
    (hq : f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t))
    (hq' : g.rayRef j q' = some (LocalisedStellar.siteRay true (rootSite 0) u))
    {S' : SortSignature} {Δ : SortCtx S'} {θ₁ : Nat → Term signature}
    (hθ₁ : PMPrincipal S' Δ
      (fun z => (PMCuts.inScope δ.graph.vertexCount v₀ t).HasVar z ∨
        (PMCuts.inScope δ.graph.vertexCount v₂ u).HasVar z)
      (fun σ => Term.subst σ (PMCuts.inScope δ.graph.vertexCount v₀ t) =
        Term.subst σ (PMCuts.inScope δ.graph.vertexCount v₂ u)) θ₁) :
    Nonempty (ScopedEquation.PrincipalFamilySolution δ.equation) := by
  have h10 : v₁ ≠ v₀ := fun h => by
    rw [h, hv₀] at hv₁
    omega
  have h12 : v₁ ≠ v₂ := fun h => by
    rw [h, hv₂] at hv₁
    omega
  have hw : ∀ (v : Fin δ.graph.vertexCount) (s : Term signature), v₁ ≠ v →
      ¬ (PMCuts.inScope δ.graph.vertexCount v s).HasVar
        ((ScopeCode.forFin δ.graph.vertexCount).encode v₁ 0) := fun v s hne hs => by
    obtain ⟨y, -, e⟩ := PMCuts.hasVar_inScope.mp hs
    exact hne ((ScopeCode.forFin _).injective e).1.symm
  have hwire := PMCuts.wireEquations_holds S κ a b c B ρ₀ ρ₁ f g hcut δ hsat v₀ v₁ v₂ k j q q' t u
    hv₀ hv₁ hv₂ hcases hq hq'
  obtain ⟨⟨hs₁, hs₂⟩, hp⟩ := PMCuts.principal_extendAt hθ₁ (hw v₀ t h10) (hw v₂ u h12)
  obtain ⟨w, -⟩ := PMCuts.principalFamily_of_unscoped δ.connected.1 (P := δ.equation) _
    ((hwire _).mpr ⟨hs₁, hs₂⟩) fun ρ hρ' => hp ρ ((hwire ρ).mp hρ')
  exact ⟨w⟩

/-- **Every correct saturated diagram of a cut in the family has a principal solution, with no
`HMGU`** (generated; ledger G3.PM, given S0.* and S1.wire; the review of #558, 7391521504, item 5):
the diagram is the chain of a star `k` of `f`, the wire and a star `j` of `g`, with the output `t`
and the guard `u` typed at the cut sort (#558's `PMCuts.cellOutputsGuards_holds`), apart in their
scopes (`PMCuts.apartScopedVariables_holds`); the pair is solvable
(`composite_solvablePair_perStar_at`), so the family's condition applies:
- at a linear side, #538's unifier (`pmUnified_of_linear`): no unifier contradicts the solvable
  pair, read in the scopes; a principal one gives the diagram's
  (`Naturals.DirectWitnesses.principalFamily_of_pmPrincipal`);
- at an instance, either way round, the matcher read in the scopes
  (`Naturals.DirectWitnesses.inScope_instance`) is principal
  (`Naturals.DirectWitnesses.pmPrincipal_instanceSubst`), and gives it.
Given, not searched for: no general unifier. -/
theorem principalFamily_of_facing {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b c : Nat} {B : CaseSort S.Base} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}
    (hcut : PMCuts.CutOf κ a b c B ρ₀ ρ₁ f g) (hfam : FacingLinearOrInstance f g)
    (δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD) (hδ : δ.CorrectSaturated) :
    Nonempty (ScopedEquation.PrincipalFamilySolution δ.equation) := by
  obtain ⟨v₀, v₁, v₂, k, j, q, q', t, u, Γ, Γ', hv₀, hv₁, hv₂, hcases, hq, hq', ht, hu, -⟩ :=
    PMCuts.cellOutputsGuards_holds.2 S κ a b c B ρ₀ ρ₁ f g hcut δ hδ
  have hn : 0 < δ.graph.vertexCount := δ.connected.1
  have h02 : v₀ ≠ v₂ := fun h => by
    rw [h, hv₂] at hv₀
    omega
  have h10 : v₁ ≠ v₀ := fun h => by
    rw [h, hv₀] at hv₁
    omega
  have h12 : v₁ ≠ v₂ := fun h => by
    rw [h, hv₂] at hv₁
    omega
  obtain ⟨hap, -, -, ⟨Δ, -, -, ht', hu'⟩, hlt, hlu⟩ :=
    PMCuts.apartScopedVariables_holds S _ v₀ v₁ v₂ B Γ Γ' t u h02 h10 h12 ht hu
  obtain ⟨q₀, t₀, q₀', u₀, hq₀, hq₀', hun⟩ := composite_solvablePair_perStar_at hcut.2.2.2.2.2
    hcut.2.1 hcut.2.2.1 hcut.2.2.2.1 hcut.2.2.2.2.1 hδ hv₀ hv₂
  rw [hcut.2.1.shape.payload_eq hq₀ hq, hcut.2.2.2.1.shape.payload_eq hq₀' hq'] at hun
  have hsc : ∃ σ : Nat → Term signature,
      Term.subst σ (PMCuts.inScope δ.graph.vertexCount v₀ t) =
        Term.subst σ (PMCuts.inScope δ.graph.vertexCount v₂ u) := by
    obtain ⟨α, β, e⟩ := hun
    refine ⟨fun z => if (ScopeCode.forFinDecode _ hn z).1 = v₀ then
      α (ScopeCode.forFinDecode _ hn z).2 else β (ScopeCode.forFinDecode _ hn z).2, ?_⟩
    rw [PMCuts.subst_inScope, PMCuts.subst_inScope]
    refine ((Term.subst_congr_hasVar _ α fun y _ => ?_).trans e).trans
      (Term.subst_congr_hasVar β _ fun y _ => ?_)
    · show (if (ScopeCode.forFinDecode _ hn _).1 = v₀ then _ else _) = _
      rw [ScopeCode.forFinDecode_encode]
      exact ite_eq_left rfl
    · show _ = (if (ScopeCode.forFinDecode _ hn _).1 = v₀ then _ else _)
      rw [ScopeCode.forFinDecode_encode]
      exact (ite_eq_right fun h => h02 h.symm).symm
  rcases hfam k q t j q' u hq hq' hun with hlt' | hlu' | ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · rcases pmUnified_of_linear ht' (hlt hlt') _ hu' (fun z hz hz' => hap z hz' hz) with
      hno | ⟨θ₁, hθ₁, -⟩
    · exact absurd (let ⟨σ, e⟩ := hsc; ⟨σ, e.symm⟩) hno
    · exact principalFamily_of_pmPrincipal hcut hδ.2 hv₀ hv₁ hv₂ hcases hq hq'
        (hθ₁.mono (fun _ hz => hz.symm) fun _ => eq_comm)
  · rcases pmUnified_of_linear hu' (hlu hlu') _ ht' hap with hno | ⟨θ₁, hθ₁, -⟩
    · exact absurd hsc hno
    · exact principalFamily_of_pmPrincipal hcut hδ.2 hv₀ hv₁ hv₂ hcases hq hq' hθ₁
  · exact principalFamily_of_pmPrincipal hcut hδ.2 hv₀ hv₁ hv₂ hcases hq hq'
      (pmPrincipal_instanceSubst (S := S) (inScope_instance hn v₀ v₂ hσ) hap)
  · exact principalFamily_of_pmPrincipal hcut hδ.2 hv₀ hv₁ hv₂ hcases hq hq'
      ((pmPrincipal_instanceSubst (S := S) (inScope_instance hn v₂ v₀ hσ)
        fun z hz hz' => hap z hz' hz).mono (fun _ hz => hz.symm) fun _ => eq_comm)

end Family

/-- **`Naturals.DirectWitnesses.instanceCutExecutions`, proved** (generated; ledger G3.PM, given
S0.* and S1.wire; the review of #558, 7391521504, item 5):
1. a linear side at a facing pair is one at every facing pair that unifies;
2. `Naturals.DirectWitnesses.cut_exists_execution_of_principal`, at the principal solutions of
   `Naturals.DirectWitnesses.principalFamily_of_facing`;
3. at the owner's fixed typing, the two representatives at the typing `[A, B, C]` are per-star
   arrows with a star, and R00's root relocations are relocations of a composite, as in #558's
   `PMCuts.linearCutExecutions_holds`: a `CompositeExecution 1`.
For every pair in the family, not for every pair: not the owner's `arrowQuotientExecutionsAt`. No
`HMGU`. -/
theorem instanceCutExecutions_holds : instanceCutExecutions := by
  have hcut : ∀ (S : SortSignature) (κ : Nat → Option (CaseSort S.Base)) (a b c : Nat)
      (B : CaseSort S.Base) (ρ₀ ρ₁ : SiteRelocation) (f g : RawConstellation signature),
      PMCuts.CutOf κ a b c B ρ₀ ρ₁ f g → FacingLinearOrInstance f g →
      ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E :=
    fun _ _ _ _ _ _ _ _ _ _ h hfam =>
      cut_exists_execution_of_principal h fun δ hδ => principalFamily_of_facing h hfam δ hδ
  refine ⟨fun _ _ h k q t j q' u hq hq' _ => (h k q t j q' u hq hq').elim .inl
    fun hu => .inr (.inl hu), hcut, fun S A B C f g hfam => ?_⟩
  let κ : Nat → Option (CaseSort S.Base) := fun n => [A, B, C][n]?
  have h0 : κ 0 = some A := rfl
  have h1 : κ 1 = some B := rfl
  have h2 : κ 2 = some C := rfl
  have hf := ((arrowQuotientCaseArrow_typing_iff h0 h1).mpr f.2).1.toRcShaped
  have hg := ((arrowQuotientCaseArrow_typing_iff h1 h2).mpr g.2).1.toRcShaped
  obtain ⟨E, hE⟩ := hcut S κ 0 1 2 B _ _ f.1 g.1
    ⟨h1, perStarArrow_of_rcShaped h0 hf, exists_occurs_of_rcShaped hf,
      perStarArrow_of_rcShaped h1 hg, exists_occurs_of_rcShaped hg, compositeRelocations_root⟩ hfam
  exact ⟨E, _, _, compositeRelocations_root, hE⟩

end DirectWitnesses

end TranscendentalSyntax.MLL.CaseTyped.Naturals
