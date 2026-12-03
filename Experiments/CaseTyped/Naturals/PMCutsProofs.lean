import Experiments.CaseTyped.Naturals.PMCutsTargets
import Experiments.CaseTyped.CutDischarge

/-!
# R_c⁺ with N: actual cuts of linear PM representatives with no `HMGU`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the targets of
`CaseTyped.Naturals.PMCutsTargets`, in the order of the route that the review of #538 sets
(6169801694, item 7), each as `PMCuts.X_holds`.

**What it proves.**
- *Step 1, linear PM cell outputs and guards* (`PMCuts.cellOutputsGuards_holds`): the split of a
  presentation with linear guards has linear guards (`PMCuts.linearGuards_cellSplit`); and a
  correct saturated diagram of a cut is the chain of a star of `f`, the wire and a star of `g`
  (`composite_line_perStar`), whose output and guard are typed at the cut sort, each under its
  star's context (`PerStarArrow.star_typed`, `inT_of_rayTyped`).
- *Step 2, apart scoped variables* (`PMCuts.apartScopedVariables_holds`): the variables of a term
  in the scope of a vertex are the codes of its variables there (`PMCuts.hasVar_inScope`), which
  `ScopeCode.forFin`'s injectivity keeps apart; the joined context reads each scope's context
  back through `ScopeCode.forFinDecode` (`PMCuts.joinCtx`, `PMCuts.joinCtx_left`,
  `PMCuts.joinCtx_right`); and an injective renaming keeps a term linear (#538's
  `pmLinearTerm_rename`).
- *Step 3, wire equations and pads* (`PMCuts.wireEquations_holds`): the reified equations of a
  diagram are its unscoped equations at the vertex-by-vertex reading of the substitution
  (`PMCuts.reified_iff_solves`), which the base reads as the two equations through the wire
  (`composite_solves_iff_perStar`); a term in a scope under a substitution is the term under the
  substitution read at that scope (`PMCuts.subst_inScope`).
- *Step 4, all the correct saturated diagram classes* (`PMCuts.diagramClasses_holds`): a correct
  saturated diagram passes through a solvable pair (`composite_solvablePair_perStar_at`); a
  solvable pair is a choice of a star in each slot of the cut's site chain
  (`PMCuts.pairChoice`), solved slot by slot by the two unifying substitutions with the wire's
  variable sent to their common image, so the class of a correct saturated diagram
  (`SiteChain.exists_chainDiagram`); and two saturated diagrams are isomorphic exactly when they
  pass through one pair (`SiteChain.sameSlots_of_isoRel`, `PMCuts.vertex_eq_pairChoice`,
  `SiteChain.isoRel_of_sameSlots`).
- *Step 5, the factorisation in `ScopedEquation.PrincipalFamilySolution`*
  (`PMCuts.principalFactorisation_holds`): an unscoped principal solution of a family's reified
  equations, read back through `liftTerm`, is a scoped one (`PMCuts.principalFamily_of_unscoped`,
  the converse of the base's `principal_unscoped`); and at a correct saturated diagram of a cut
  with a linear side, #538's unifier of the output and the guard, in their scopes
  (`pmUnified_of_linear`), extended at the wire's variable (`PMCuts.extendAt`,
  `PMCuts.principal_extendAt`), is one, by the wire equations; its other alternative, no
  unifier, contradicts the diagram's correctness.
- *Step 6, executions by the representative-family construction*
  (`PMCuts.linearCutExecutions_holds`): #536's constructor (`tableExecution_of_principalFamily`)
  at the family of the solvable pairs, coded below the product of the supports' bounds, each
  with a correct saturated diagram through it and that diagram's principal solution, gives an
  execution of the cut (`PMCuts.cut_exists_execution`); at the owner's fixed typing, at R00's
  root relocations, a `CompositeExecution 1` of every two representatives with a linear side at
  each facing pair, in particular of every first representative with every second one whose
  guards are linear (`PMCuts.facingLinear_of_linearGuards`).
- *Existence on classes, apart* (`PMCuts.classComposition_holds`, over every sort signature): the
  owner's hypothesis gives the class-level one; the class-level composite is the class of what it
  chose (`PMCuts.classComp_spec`), so of every actual cut, by congruence; it is the owner's
  composite when both hypotheses hold (`ArrowQuotientHom.comp_ofRep`); and its relation is the
  relational composite, by Lemma A.
- *At N, with no `HMGU`* (`PMCuts.classExecutionsNat_holds`, `PMCuts.classCompositionNat_holds`):
  every class has a representative with linear guards, the split of a linear presentation of its
  relation, one class with the original by Result S (`PMCuts.exists_linearRep_nat`); so every
  first representative cuts it, and the class-level interface holds; its composite's relation is
  the relational composite, and under `HMGU` it is `NatHom.comp hMGU`, the composition of
  `natCaseArrowCategory hMGU`.

**Source contract.** `CaseTyped.Naturals.PMCutsTargets`', whose statements these are the proofs
of: the review of #542 (6171532939), item 8 (iv); the review of #538 (6169801694), item 7; the
review of #551 (6175459804), item 6; and the files and lines it cites.

**What is not claimed.** What the specification does not claim: not the owner's present
hypothesis `arrowQuotientExecutionsAt`, nothing inferred from `pmCompPresentation`, no most general
unifier in general, no category law of the class-level composite with no `HMGU`, no natural-number
object, recursion or internal empty type, nothing about dependent or higher types, identity types
or univalence, and no closure of C3 or B1.5.

**Choices made here.**
- *Through the base's composite lemmas*, at per-star arrows: the line of a saturated diagram and
  its solutions (`composite_line_perStar`, `composite_solves_iff_perStar`), the stars' typing
  (`PerStarArrow.star_typed`); nothing about a cut is proved twice.
- *The joined context decodes a variable once* (`PMCuts.joinCtx`): the variable `z` is the
  variable `z / n` of the vertex `z % n`, read in the first context at `v₀`, in the second at
  `v₂`, and unsorted elsewhere.

**Choice.** No `Classical.choice` in 13 of the 25 declarations: `PMCuts.linearGuards_cellSplit`,
`PMCuts.hasVar_inScope`, `PMCuts.subst_inScope`, `PMCuts.joinCtx` and its two lemmas,
`PMCuts.reified_iff_solves`, `PMCuts.apartScopedVariables_holds`, `PMCuts.pairChoice`,
`PMCuts.principalFamily_of_unscoped`, `PMCuts.extendAt`, `PMCuts.principal_extendAt` and
`PMCuts.facingLinear_of_linearGuards`. `PMCuts.cellOutputsGuards_holds`,
`PMCuts.wireEquations_holds`, `PMCuts.vertex_eq_pairChoice`, `PMCuts.diagramClasses_holds` and
`PMCuts.principalFactorisation_holds` mention the cut union, whose relocations use it; the
principal solutions themselves are given, not chosen. `PMCuts.cut_exists_execution` and
`PMCuts.linearCutExecutions_holds` mention executions (`LocalisedStellar.freezeRay`), and #536's
constructor chooses a diagram for each index and, of the principal solutions proved to exist, one
for each diagram. The class-level declarations use it too: `PMCuts.classComp_spec` and
`PMCuts.classComposition_holds` through `PMCuts.classComp`'s `Classical.choose` and the
executions; `PMCuts.exists_linearRep_nat`, `PMCuts.classExecutionsNat_holds` and
`PMCuts.classCompositionNat_holds` also through Lemma L, IC6 and Result S at N.

**Ledger** (plan §4). Scope: naturals. Generated here: `PMCuts.cellOutputsGuards_holds`,
`PMCuts.wireEquations_holds`, `PMCuts.diagramClasses_holds`,
`PMCuts.principalFactorisation_holds`, `PMCuts.cut_exists_execution`,
`PMCuts.linearCutExecutions_holds` and `PMCuts.classComposition_holds` (G3.PM, given S0.* and
S1.wire); `PMCuts.apartScopedVariables_holds` (G3.PM, given S0.*); `PMCuts.exists_linearRep_nat`
(G3.PM, given S0.* and S3.N); `PMCuts.classExecutionsNat_holds` (G3.PM, given S0.*, S1.wire and
S3.N); `PMCuts.classCompositionNat_holds` (G3.PM, given S0.*, S1.wire, L.hMGU and S3.N). The nine
targets of `CaseTyped.Naturals.PMCutsTargets` are proved here. Support, proved:
`PMCuts.classComp_spec` (G1.comp, given S0.* and S1.wire);
`PMCuts.linearGuards_cellSplit`, `PMCuts.hasVar_inScope`, `PMCuts.subst_inScope`,
`PMCuts.reified_iff_solves`, `PMCuts.pairChoice`, `PMCuts.vertex_eq_pairChoice`,
`PMCuts.principalFamily_of_unscoped` and `PMCuts.facingLinear_of_linearGuards` (S0.exec);
`PMCuts.joinCtx`, `PMCuts.joinCtx_left` and `PMCuts.joinCtx_right` (S0.sorts); `PMCuts.extendAt`
and `PMCuts.principal_extendAt` (G3.PM). Supplied here: nothing.

**Imports.** `CaseTyped.Naturals.PMCutsTargets`, for the statements, and through it the owner,
the base's composite lemmas, `liftTerm` and #538's unifier; `CaseTyped.CutDischarge`, for #536's
representative-family constructor (`tableExecution_of_principalFamily`) and the injectivity of
the reification (`tableLiftTerm_toSource`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

namespace PMCuts

/-! ## Step 1: linear PM cell outputs and guards -/

/-- **The split of a presentation with linear guards has linear guards** (support; ledger
S0.exec): a `+` ray of the split at `(0, [])` is a cell's guard (`rayRef_cellSplit`). No
choice. -/
theorem linearGuards_cellSplit {S : SortSignature}
    {cells : List (SortCtx S × Term signature × Term signature)}
    (h : ∀ c ∈ cells, LinearTerm c.2.1) : LinearGuards (cellSplit cells) := by
  intro j q u hu
  obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_cellSplit.mp hu
  · rw [(LocalisedStellar.siteRay_inj he).2.2]
    exact h c (List.mem_of_getElem? hc)
  · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)

/-- **`PMCuts.cellOutputsGuards`, proved** (generated; ledger G3.PM, given S0.* and S1.wire; the
review of #538, 6169801694, item 7: "linear PM cell outputs/guards"):
1. `PMCuts.linearGuards_cellSplit`;
2. a correct saturated diagram is the chain of a star `k` of `f`, the wire and a star `j` of `g`
   (`composite_line_perStar`); the star `k` has an output `t` and the star `j` a guard `u`
   (`ArrowShape.output`, `ArrowShape.input`), each typed at the cut sort `B` under its star's
   context (`PerStarArrow.star_typed`, `inT_of_rayTyped`, at the location's output and input
   sorts); and a linear side at every facing pair is one at this one.
No choice. -/
theorem cellOutputsGuards_holds : cellOutputsGuards := by
  refine ⟨fun _ _ h => linearGuards_cellSplit h, ?_⟩
  intro S κ a b c B ρ₀ ρ₁ f g ⟨hB, hf, hfne, hg, hgne, hρ⟩ δ hδ
  obtain ⟨v₀, v₁, v₂, k, j, hv₀, hk, hv₁, hv₂, hj, hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne hδ.2
  obtain ⟨q, t, hq⟩ := hf.shape.output k hk
  obtain ⟨q', u, hq'⟩ := hg.shape.input j hj
  obtain ⟨Γ, hΓ⟩ := hf.star_typed hk
  obtain ⟨Γ', hΓ'⟩ := hg.star_typed hj
  exact ⟨v₀, v₁, v₂, k, j, q, q', t, u, Γ, Γ', hv₀, hv₁, hv₂, hcases, hq, hq',
    inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hΓ q _ hq),
    inT_of_rayTyped (arrowLocation_sortAt_input.trans hB) (hΓ' q' _ hq'),
    fun hl => hl k q t j q' u hq hq'⟩

/-! ## Step 2: apart scoped variables -/

/-- **The variables of a term in the scope of a vertex** (support; ledger S0.exec): the codes of
its variables at that vertex. No choice. -/
theorem hasVar_inScope {n : Nat} {v : Fin n} {t : Term signature} {z : Nat} :
    (inScope n v t).HasVar z ↔ ∃ y, t.HasVar y ∧ (ScopeCode.forFin n).encode v y = z :=
  FreeTermLifts.hasVar_subst

/-- **A term in the scope of a vertex, under a substitution** (support; ledger S0.exec): the term
under the substitution read at that vertex. No choice. -/
theorem subst_inScope (ρ : Nat → Term signature) {n : Nat} (v : Fin n) (t : Term signature) :
    Term.subst ρ (inScope n v t) = Term.subst (fun y => ρ ((ScopeCode.forFin n).encode v y)) t :=
  SourceDualDescent.subst_subst ρ _ t

/-- **Two sort contexts joined at two vertices** (support; ledger S0.sorts): the variable `z` is
the variable `z / n` of the vertex `z % n` (`ScopeCode.forFinDecode`); it has its sort in `Γ` at
the vertex `v₀`, in `Γ'` at `v₂`, and none elsewhere. The scoped form of #538's `pmJoinCtx`. No
choice. -/
def joinCtx {S : SortSignature} {n : Nat} (hn : 0 < n) (v₀ v₂ : Fin n) (Γ Γ' : SortCtx S) :
    SortCtx S := fun z =>
  if (ScopeCode.forFinDecode n hn z).1 = v₀ then Γ (ScopeCode.forFinDecode n hn z).2
  else if (ScopeCode.forFinDecode n hn z).1 = v₂ then Γ' (ScopeCode.forFinDecode n hn z).2
  else none

/-- (support; ledger S0.sorts) The joined context reads the first context at `v₀`. -/
theorem joinCtx_left {S : SortSignature} {n : Nat} (hn : 0 < n) (v₀ v₂ : Fin n)
    (Γ Γ' : SortCtx S) (y : Nat) :
    joinCtx hn v₀ v₂ Γ Γ' ((ScopeCode.forFin n).encode v₀ y) = Γ y := by
  unfold joinCtx
  rw [ScopeCode.forFinDecode_encode]
  exact ite_eq_left rfl

/-- (support; ledger S0.sorts) The joined context reads the second context at `v₂ ≠ v₀`. -/
theorem joinCtx_right {S : SortSignature} {n : Nat} (hn : 0 < n) {v₀ v₂ : Fin n} (h : v₀ ≠ v₂)
    (Γ Γ' : SortCtx S) (y : Nat) :
    joinCtx hn v₀ v₂ Γ Γ' ((ScopeCode.forFin n).encode v₂ y) = Γ' y := by
  unfold joinCtx
  rw [ScopeCode.forFinDecode_encode]
  rw [ite_eq_right (Ne.symm h)]
  exact ite_eq_left rfl

/-- **`PMCuts.apartScopedVariables`, proved** (generated; ledger G3.PM, given S0.*; the review of
#538, 6169801694, item 7: "apart scoped variables"): the variables of the two terms are codes at
`v₀` and at `v₂` (`PMCuts.hasVar_inScope`), and `ScopeCode.forFin`'s codes are injective, so
they are apart from each other and from the codes at `v₁`; the joined context
(`PMCuts.joinCtx`) types both, a variable of sort `s` under `Γ` going to its code, of sort `s`
under the join (`InTWith.subst`); and the renaming `y ↦ (v, y)` is injective, so it keeps a term
linear (#538's `pmLinearTerm_rename`). No choice. -/
theorem apartScopedVariables_holds : apartScopedVariables := by
  intro S n v₀ v₁ v₂ B Γ Γ' t u h02 h10 h12 ht hu
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v₀.isLt
  have code : ∀ {v w : Fin n} {x y : Nat},
      (ScopeCode.forFin n).encode v x = (ScopeCode.forFin n).encode w y → v = w ∧ x = y :=
    fun h => (ScopeCode.forFin n).injective h
  refine ⟨fun z hz hz' => ?_, fun y hy => ?_, fun y hy => ?_,
    ⟨joinCtx hn v₀ v₂ Γ Γ', joinCtx_left hn v₀ v₂ Γ Γ', joinCtx_right hn h02 Γ Γ',
      InTWith.subst ht fun x _ hx => .var ⟨(joinCtx_left hn v₀ v₂ Γ Γ' x).trans hx.1, hx.2⟩,
      InTWith.subst hu fun x _ hx => .var ⟨(joinCtx_right hn h02 Γ Γ' x).trans hx.1, hx.2⟩⟩,
    pmLinearTerm_rename fun a b h => (code h).2, pmLinearTerm_rename fun a b h => (code h).2⟩
  · obtain ⟨y, -, rfl⟩ := hasVar_inScope.mp hz
    obtain ⟨y', -, e⟩ := hasVar_inScope.mp hz'
    exact h02 (code e).1.symm
  · obtain ⟨y', -, e⟩ := hasVar_inScope.mp hy
    exact h10 (code e).1.symm
  · obtain ⟨y', -, e⟩ := hasVar_inScope.mp hy
    exact h12 (code e).1.symm

/-! ## Step 3: wire equations and pads -/

/-- **A diagram's equations, reified, are its unscoped equations read vertex by vertex** (support;
ledger S0.exec): reified through `ScopeCode.forFin`, an edge's sides are its rays' uncoloured terms
renamed into their vertices' scopes (`ScopedTerm.toSource_fromTerm`), so a substitution solves
them exactly when its vertex-by-vertex reading solves the diagram (`LinkDiagram.Solves`). No
choice. -/
theorem reified_iff_solves {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (ρ : Nat → Term signature) :
    (∀ e, Term.subst ρ ((δ.equation e).lhs.toSource (ScopeCode.forFin δ.graph.vertexCount)) =
        Term.subst ρ ((δ.equation e).rhs.toSource (ScopeCode.forFin δ.graph.vertexCount))) ↔
      δ.Solves fun v y => ρ ((ScopeCode.forFin δ.graph.vertexCount).encode v y) := by
  refine forall_congr' fun e => ?_
  show Term.subst ρ ((ScopedTerm.fromTerm _ _).toSource _) =
      Term.subst ρ ((ScopedTerm.fromTerm _ _).toSource _) ↔ _
  rw [ScopedTerm.toSource_fromTerm, ScopedTerm.toSource_fromTerm, Term.subst_rename,
    Term.subst_rename]
  rfl

/-- **`PMCuts.wireEquations`, proved** (generated; ledger G3.PM, given S0.* and S1.wire; the review
of #538, 6169801694, item 7: "wire equations and pads"): the reified equations are the diagram's
unscoped ones (`PMCuts.reified_iff_solves`), which are `f`'s output, the wire's two `X` and `g`'s
guard in one chain of equalities (`composite_solves_iff_perStar`); a star of each has one output
and one guard (`ArrowShape.payload_eq`), and a term in a scope under a substitution is the term
under its reading at that scope (`PMCuts.subst_inScope`). The pads meet no edge, so they enter no
equation. -/
theorem wireEquations_holds : wireEquations := by
  intro S κ a b c B ρ₀ ρ₁ f g ⟨_, hf, hfne, hg, hgne, hρ⟩ δ hsat v₀ v₁ v₂ k j q q' t u hv₀ hv₁ hv₂
    hcases hq hq' ρ
  rw [reified_iff_solves, composite_solves_iff_perStar hρ hf hfne hg hgne hsat hv₀ hv₁ hv₂ hcases,
    subst_inScope, subst_inScope]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁ q t hq, h₂ q' u hq'⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun q₁ t₁ h => ?_, fun q₁ u₁ h => ?_⟩
    · rw [hf.shape.payload_eq h hq]
      exact h₁
    · rw [hg.shape.payload_eq h hq']
      exact h₂

/-! ## Step 4: all the correct saturated diagram classes -/

/-- **The stars of a pair, slot by slot** (support; ledger S0.exec): the star `4k` of the cut
union in the slot `0`, the wire `2` in the slot `1` and the star `2j + 1` in the slot `2`, as
the base's `compositeChoice` names them through an index `j + N·k`. No choice. -/
def pairChoice (k j i : Nat) : Nat := if i = 0 then 4 * k else if i = 1 then 2 else 2 * j + 1

section Classes

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b c : Nat}
  {f g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **A saturated diagram through a pair follows the pair's choice** (support; ledger S0.exec):
its three vertices are at the stars `4k`, `2` and `2j + 1` (`composite_line_perStar`), so each
vertex is at the star that `PMCuts.pairChoice k j` gives its slot. No choice. -/
theorem vertex_eq_pairChoice (hρ : CompositeRelocations ρ₀ ρ₁) (hf : PerStarArrow κ a b f)
    (hfne : ∃ k, (f k).isSome = true) (hg : PerStarArrow κ b c g)
    (hgne : ∃ j, (g j).isSome = true) {δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD}
    (hsat : δ.Saturated) {k j : Nat} (hp : PassesThrough δ k j) :
    ∀ v, δ.map.vertex v = pairChoice k j (oneCutSlot (δ.map.vertex v)) := by
  obtain ⟨v₀, v₁, v₂, k', j', hv₀, -, hv₁, hv₂, -, hcases⟩ :=
    composite_line_perStar hρ hf hfne hg hgne hsat
  obtain ⟨x₀, x₂, hx₀, hx₂⟩ := hp
  have hk : k' = k := by
    rcases hcases x₀ with rfl | rfl | rfl
    · rw [hv₀] at hx₀
      omega
    · rw [hv₁] at hx₀
      omega
    · rw [hv₂] at hx₀
      omega
  have hj : j' = j := by
    rcases hcases x₂ with rfl | rfl | rfl
    · rw [hv₀] at hx₂
      omega
    · rw [hv₁] at hx₂
      omega
    · rw [hv₂] at hx₂
      omega
  subst hk hj
  intro v
  rcases hcases v with rfl | rfl | rfl
  · rw [hv₀, oneCutSlot_arrow]
    rfl
  · rw [hv₁]
    rfl
  · rw [hv₂, oneCutSlot_second]
    rfl

end Classes

/-- **`PMCuts.diagramClasses`, proved** (generated; ledger G3.PM, given S0.* and S1.wire; the
review of #538, 6169801694, item 7: "all correct saturated diagram classes"):
1. a correct saturated diagram is the chain of a star `k` of `f`, the wire and a star `j` of `g`
   (`composite_line_perStar`), and its two stars form a solvable pair
   (`composite_solvablePair_perStar_at`);
2. a solvable pair `(k, j)`, with `α` and `β` unifying `f`'s output `t` and `g`'s guard `u`, is a
   choice of a star in each slot of the cut's site chain (`PMCuts.pairChoice`), solved slot by
   slot by `α`, the wire's variable sent to `tα`, and `β` (`SiteChain.ChainSolves`, each port's
   payload read by `composite_rPort_first_perStar`, `composite_lPort_wire_perStar`,
   `composite_rPort_wire_perStar` and `composite_lPort_second_perStar`), so the class of a correct
   saturated diagram (`SiteChain.exists_chainDiagram`), which passes through the pair;
3. isomorphic diagrams have the same star in each slot (`SiteChain.sameSlots_of_isoRel`), so pass
   through one pair; and two saturated diagrams through one pair follow its choice
   (`PMCuts.vertex_eq_pairChoice`), so they are isomorphic (`SiteChain.isoRel_of_sameSlots`).
No `HMGU`, and no execution. -/
theorem diagramClasses_holds : diagramClasses := by
  intro S κ a b c B ρ₀ ρ₁ f g ⟨_, hf, hfne, hg, hgne, hρ⟩
  refine ⟨fun δ hδ => ?_, fun k j hkj => ?_, fun δ δ' k j k' j' hδ hδ' hp hp' => ?_⟩
  · obtain ⟨v₀, -, v₂, k, j, hv₀, -, -, hv₂, -, -⟩ :=
      composite_line_perStar hρ hf hfne hg hgne hδ.2
    exact ⟨k, j, ⟨v₀, v₂, hv₀, hv₂⟩,
      composite_solvablePair_perStar_at hρ hf hfne hg hgne hδ hv₀ hv₂⟩
  · obtain ⟨q, t, q', u, hq, hq', α, β, e⟩ := hkj
    have hk : (f k).isSome = true := RawConstellation.isSome_of_rayRef hq
    have hj : (g j).isSome = true := RawConstellation.isSome_of_rayRef hq'
    have hc : (compositeChainPerStar hρ hf hfne hg hgne).Choice (pairChoice k j) := by
      intro i hi
      have hi' : i < 3 := hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact ⟨compositeUnion_isSome_first hk, oneCutSlot_arrow k⟩
      · rw [show pairChoice k j 1 = 2 from rfl]
        exact ⟨compositeUnion_isSome_wire, rfl⟩
      · exact ⟨compositeUnion_isSome_second hj, oneCutSlot_second j⟩
    have hθ : (compositeChainPerStar hρ hf hfne hg hgne).ChainSolves
        (fun i => if i = 0 then α else if i = 1 then fun _ => Term.subst α t else β)
        (pairChoice k j) := by
      intro i hi p t₀ q₀ u₀ hR hL
      have hi' : i + 1 < 3 := hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · have hR' := composite_rPort_first_perStar.mp hR
        obtain ⟨-, rfl⟩ := composite_lPort_wire_perStar.mp hL
        rw [hf.shape.payload_eq hR' hq]
        rfl
      · obtain ⟨-, rfl⟩ := composite_rPort_wire_perStar.mp hR
        have hL' := composite_lPort_second_perStar.mp hL
        rw [hg.shape.payload_eq hL' hq']
        exact e
    obtain ⟨δ, hδ, hv⟩ :=
      (compositeChainPerStar hρ hf hfne hg hgne).exists_chainDiagram (show 0 < 3 by decide) hc hθ
    obtain ⟨v₀, -, v₂, k', j', hv₀, -, -, hv₂, -, -⟩ :=
      composite_line_perStar hρ hf hfne hg hgne hδ.2
    refine ⟨δ, hδ, v₀, v₂, ?_, ?_⟩
    · calc δ.map.vertex v₀ = pairChoice k j (oneCutSlot (δ.map.vertex v₀)) := hv v₀
        _ = 4 * k := by rw [hv₀, oneCutSlot_arrow]; rfl
    · calc δ.map.vertex v₂ = pairChoice k j (oneCutSlot (δ.map.vertex v₂)) := hv v₂
        _ = 2 * j + 1 := by rw [hv₂, oneCutSlot_second]; rfl
  · constructor
    · intro hiso
      have hss := (compositeChainPerStar hρ hf hfne hg hgne).sameSlots_of_isoRel hδ'.2 hiso
      obtain ⟨x₀, x₂, hx₀, hx₂⟩ := hp
      obtain ⟨y₀, y₂, hy₀, hy₂⟩ := hp'
      have e₀ := hss x₀ y₀ (by
        show oneCutSlot _ = oneCutSlot _
        rw [hx₀, hy₀, oneCutSlot_arrow, oneCutSlot_arrow])
      have e₂ := hss x₂ y₂ (by
        show oneCutSlot _ = oneCutSlot _
        rw [hx₂, hy₂, oneCutSlot_second, oneCutSlot_second])
      rw [hx₀, hy₀] at e₀
      rw [hx₂, hy₂] at e₂
      exact ⟨by omega, by omega⟩
    · rintro ⟨rfl, rfl⟩
      have hv := vertex_eq_pairChoice hρ hf hfne hg hgne hδ.2 hp
      have hv' := vertex_eq_pairChoice hρ hf hfne hg hgne hδ'.2 hp'
      exact (compositeChainPerStar hρ hf hfne hg hgne).isoRel_of_sameSlots hδ.2 hδ'.2
        fun w w' hww' => (hv w).trans ((congrArg (pairChoice k j) hww').trans (hv' w').symm)

/-! ## Step 5: the factorisation in `ScopedEquation.PrincipalFamilySolution` -/

/-- **From an unscoped principal solution to a scoped one** (support; ledger S0.exec; the review
of #538, 6169801694, item 7: "factorization in ScopedEquation.PrincipalFamilySolution"): for a
family `P` of scoped equations over `n > 0` vertices and an unscoped `θ` that solves `P`'s
equations reified through `ScopeCode.forFin n`, and through which every unscoped solution `ρ`
factors (`ρ ∘ θ = ρ`), the scoped substitution `(v, y) ↦ liftTerm (θ (v, y))` is a principal
family solution of `P`. It solves `P` by `scopedSubst_lift`; a scoped solution `η` reads unscoped
as a solution (`toSource_scopedSubst`), so `η` factors through it by `η` itself, reification being
injective (`tableLiftTerm_toSource`). The converse of the base's `principal_unscoped`. No
unifier is asked for, and nothing is chosen. -/
theorem principalFamily_of_unscoped {n : Nat} (hn : 0 < n) {ι : Type}
    {P : ι → ScopedEquation signature (Fin n)} (θ : Nat → Term signature)
    (hsol : ∀ e, Term.subst θ ((P e).lhs.toSource (ScopeCode.forFin n)) =
      Term.subst θ ((P e).rhs.toSource (ScopeCode.forFin n)))
    (hprin : ∀ ρ : Nat → Term signature,
      (∀ e, Term.subst ρ ((P e).lhs.toSource (ScopeCode.forFin n)) =
        Term.subst ρ ((P e).rhs.toSource (ScopeCode.forFin n))) →
      ∀ z, Term.subst ρ (θ z) = ρ z) :
    ∃ w : ScopedEquation.PrincipalFamilySolution P,
      ∀ v y, w.substitution v y = liftTerm hn (θ ((ScopeCode.forFin n).encode v y)) := by
  refine ⟨⟨fun v y => liftTerm hn (θ ((ScopeCode.forFin n).encode v y)), fun e => ?_,
    fun η hη => ⟨η, fun v x => ?_⟩⟩, fun _ _ => rfl⟩
  · show ScopedTerm.subst _ (P e).lhs = ScopedTerm.subst _ (P e).rhs
    rw [scopedSubst_lift hn θ, scopedSubst_lift hn θ, hsol e]
  · have hρ : ∀ e, Term.subst (unscopedSubst hn η) ((P e).lhs.toSource (ScopeCode.forFin n)) =
        Term.subst (unscopedSubst hn η) ((P e).rhs.toSource (ScopeCode.forFin n)) := fun e => by
      rw [← toSource_scopedSubst hn η, ← toSource_scopedSubst hn η]
      exact congrArg _ (hη e)
    have key := hprin _ hρ ((ScopeCode.forFin n).encode v x)
    rw [unscopedSubst_encode hn η] at key
    have h2 : (ScopedTerm.subst η (liftTerm hn (θ ((ScopeCode.forFin n).encode v x)))).toSource
        (ScopeCode.forFin n) = (η v x).toSource (ScopeCode.forFin n) := by
      rw [toSource_scopedSubst hn η, toSource_liftTerm hn, key]
    have h3 := congrArg (liftTerm hn) h2
    rw [tableLiftTerm_toSource hn, tableLiftTerm_toSource hn] at h3
    exact h3.symm

/-- **A substitution changed at one variable** (support; ledger G3.PM): `θ₁`, with `w` sent to
`s`. No choice. -/
def extendAt (θ₁ : Nat → Term signature) (w : Nat) (s : Term signature) : Nat → Term signature :=
  fun z => if z = w then s else θ₁ z

/-- **#538's principal unifier, extended at the wire's variable, solves the wire equations
principally** (support; ledger G3.PM; the review of #538, 6169801694, item 7: "wire equations"):
let `θ₁` be a principal solution of `t' = u'` in #538's sense (`PMPrincipal`), moving only their
variables, and `w` a variable of neither. Then `θ₁` with `w` sent to `t'θ₁`
(`PMCuts.extendAt`) sends `t'`, `w` and `u'` to one term, and every substitution that does so is
an instance of it: at `w` because it unifies `t'` and `u'`, so factors through `θ₁` on `t'`, and
elsewhere by `θ₁`'s principality. No choice. -/
theorem principal_extendAt {S : SortSignature} {Δ : SortCtx S} {t' u' : Term signature}
    {w : Nat} {θ₁ : Nat → Term signature}
    (h : PMPrincipal S Δ (fun z => t'.HasVar z ∨ u'.HasVar z)
      (fun σ => Term.subst σ t' = Term.subst σ u') θ₁)
    (hwt : ¬ t'.HasVar w) (hwu : ¬ u'.HasVar w) :
    (Term.subst (extendAt θ₁ w (Term.subst θ₁ t')) t' = extendAt θ₁ w (Term.subst θ₁ t') w ∧
      extendAt θ₁ w (Term.subst θ₁ t') w = Term.subst (extendAt θ₁ w (Term.subst θ₁ t')) u') ∧
    ∀ ρ : Nat → Term signature, Term.subst ρ t' = ρ w ∧ ρ w = Term.subst ρ u' →
      ∀ z, Term.subst ρ (extendAt θ₁ w (Term.subst θ₁ t') z) = ρ z := by
  have hagree : ∀ {s : Term signature}, ¬ s.HasVar w →
      Term.subst (extendAt θ₁ w (Term.subst θ₁ t')) s = Term.subst θ₁ s := fun {s} hs =>
    Term.subst_congr_hasVar _ _ fun x hx => ite_eq_right fun (e : x = w) => hs (e ▸ hx)
  have hw : extendAt θ₁ w (Term.subst θ₁ t') w = Term.subst θ₁ t' := ite_eq_left rfl
  refine ⟨⟨by rw [hagree hwt, hw], by rw [hagree hwu, hw]; exact h.2.1⟩, fun ρ ⟨h₁, h₂⟩ z => ?_⟩
  have hp := h.2.2.1 ρ (h₁.trans h₂)
  by_cases hz : z = w
  · subst hz
    rw [hw, SourceDualDescent.subst_subst,
      show (fun x => Term.subst ρ (θ₁ x)) = ρ from funext hp]
    exact h₁
  · show Term.subst ρ (if z = w then _ else θ₁ z) = ρ z
    rw [ite_eq_right hz]
    exact hp z

/-- **`PMCuts.principalFactorisation`, proved** (generated; ledger G3.PM, given S0.* and S1.wire;
the review of #538, 6169801694, item 7: "factorization in ScopedEquation.PrincipalFamilySolution"):
1. `PMCuts.principalFamily_of_unscoped`;
2. for a correct saturated diagram of a cut whose facing pairs have a linear side: the output `t`
   and the guard `u`, read in the scopes of `v₀` and `v₂`, are apart from each other and from
   the wire's variable, and typed under one joined context (`PMCuts.apartScopedVariables_holds`);
   one of them is linear, so #538's unifier (`pmUnified_of_linear`) gives no unifier, against the
   diagram's correctness, read through the wire equations (`PMCuts.wireEquations_holds`), or a
   principal one `θ₁`, which, extended at the wire's variable (`PMCuts.principal_extendAt`), is
   an unscoped principal solution of the diagram's reified equations, by the wire equations
   again; so a scoped one (`PMCuts.principalFamily_of_unscoped`).
Equalities of scoped terms. No `HMGU`: #538's unifier is a proof of existence for this problem,
and nothing is searched for. -/
theorem principalFactorisation_holds : principalFactorisation := by
  refine ⟨fun n hn ι P θ hsol hprin => principalFamily_of_unscoped hn θ hsol hprin, ?_⟩
  intro S κ a b c B ρ₀ ρ₁ f g hcut hlin δ hδ v₀ v₁ v₂ k j q q' t u hv₀ hv₁ hv₂ hcases hq hq'
  obtain ⟨hB, hf, hfne, hg, hgne, hρ⟩ := hcut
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
  obtain ⟨Γ, hΓ⟩ := hf.star_typed (RawConstellation.isSome_of_rayRef hq)
  obtain ⟨Γ', hΓ'⟩ := hg.star_typed (RawConstellation.isSome_of_rayRef hq')
  obtain ⟨hap, hw₀, hw₂, ⟨Δ, -, -, ht', hu'⟩, hlt, hlu⟩ :=
    apartScopedVariables_holds S _ v₀ v₁ v₂ B Γ Γ' t u h02 h10 h12
      (inT_of_rayTyped (arrowLocation_sortAt_output.trans hB) (hΓ q _ hq))
      (inT_of_rayTyped (arrowLocation_sortAt_input.trans hB) (hΓ' q' _ hq'))
  have hwire := wireEquations_holds S κ a b c B ρ₀ ρ₁ f g ⟨hB, hf, hfne, hg, hgne, hρ⟩ δ hδ.2
    v₀ v₁ v₂ k j q q' t u hv₀ hv₁ hv₂ hcases hq hq'
  have hun : (¬ ∃ σ : Nat → Term signature,
        Term.subst σ (inScope δ.graph.vertexCount v₀ t) =
          Term.subst σ (inScope δ.graph.vertexCount v₂ u)) ∨
      ∃ θ₁, PMPrincipal S Δ
        (fun z => (inScope δ.graph.vertexCount v₀ t).HasVar z ∨
          (inScope δ.graph.vertexCount v₂ u).HasVar z)
        (fun σ => Term.subst σ (inScope δ.graph.vertexCount v₀ t) =
          Term.subst σ (inScope δ.graph.vertexCount v₂ u)) θ₁ := by
    rcases hlin k q t j q' u hq hq' with hlt' | hlu'
    · rcases pmUnified_of_linear ht' (hlt hlt') _ hu' (fun z hz hz' => hap z hz' hz) with
        hno | ⟨θ₁, hθ₁, -⟩
      · exact .inl fun ⟨σ, e⟩ => hno ⟨σ, e.symm⟩
      · exact .inr ⟨θ₁, hθ₁.mono (fun _ hz => hz.symm) fun _ => eq_comm⟩
    · rcases pmUnified_of_linear hu' (hlu hlu') _ ht' hap with hno | ⟨θ₁, hθ₁, -⟩
      · exact .inl hno
      · exact .inr ⟨θ₁, hθ₁⟩
  rcases hun with hno | ⟨θ₁, hθ₁⟩
  · exfalso
    obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hδ.1
    let σ : Nat → Term signature := fun z =>
      ξ (ScopeCode.forFinDecode _ hn z).1 (ScopeCode.forFinDecode _ hn z).2
    have hσ : δ.Solves fun v y => σ ((ScopeCode.forFin δ.graph.vertexCount).encode v y) := by
      have e : (fun v y => σ ((ScopeCode.forFin δ.graph.vertexCount).encode v y)) = ξ :=
        funext fun v => funext fun y => by
          show ξ (ScopeCode.forFinDecode _ hn _).1 (ScopeCode.forFinDecode _ hn _).2 = ξ v y
          rw [ScopeCode.forFinDecode_encode]
      rw [e]
      exact hξ
    obtain ⟨e₁, e₂⟩ := (hwire σ).mp ((reified_iff_solves δ σ).mpr hσ)
    exact hno ⟨σ, e₁.trans e₂⟩
  · obtain ⟨⟨hs₁, hs₂⟩, hp⟩ := principal_extendAt hθ₁ (hw₀ 0) (hw₂ 0)
    obtain ⟨w, hw⟩ := principalFamily_of_unscoped hn
      (P := δ.equation)
      (extendAt θ₁ ((ScopeCode.forFin δ.graph.vertexCount).encode v₁ 0)
        (Term.subst θ₁ (inScope δ.graph.vertexCount v₀ t)))
      ((hwire _).mpr ⟨hs₁, hs₂⟩) fun ρ hρ' => hp ρ ((hwire ρ).mp hρ')
    exact ⟨Δ, θ₁, hθ₁, w, hw⟩

/-! ## Step 6: executions, by the representative-family construction -/

/-- **A second factor with linear guards gives every facing pair a linear side** (support; ledger
S0.exec): whatever the first factor. No choice. -/
theorem facingLinear_of_linearGuards {f g : RawConstellation signature} (h : LinearGuards g) :
    FacingLinear f g :=
  fun _ _ _ j q' u _ hu => .inr (h j q' u hu)

/-- **A cut whose facing pairs have a linear side has an execution, with no `HMGU`** (generated;
ledger G3.PM, given S0.* and S1.wire; the review of #538, 6169801694, item 7: "then
representative-family construction as in #536"): #536's constructor
(`tableExecution_of_principalFamily`) at the family indexed by the solvable pairs, coded
`j + N·k` below `M·N` for bounds `M` and `N` of the two supports:
- the diagram of an index is a correct saturated diagram through its pair, chosen
  (`PMCuts.diagramClasses_holds`, clause 2);
- two indices whose diagrams are isomorphic are one, isomorphic diagrams passing through one pair
  (clause 3), and every correct saturated diagram is isomorphic to the diagram of the index of its
  pair (clauses 1 and 3);
- each diagram has a principal solution, #538's unifier extended at the wire's variable
  (`PMCuts.principalFactorisation_holds`, at the chain that `PMCuts.cellOutputsGuards_holds`
  reads).
An actual execution, `IsExecution` as defined; the constructor chooses the diagrams and, among
the principal solutions proved to exist, one for each. No `HMGU`, and nothing inferred from
`pmCompPresentation`. -/
theorem cut_exists_execution {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b c : Nat} {B : CaseSort S.Base} {ρ₀ ρ₁ : SiteRelocation} {f g : RawConstellation signature}
    (hcut : CutOf κ a b c B ρ₀ ρ₁ f g) (hlin : FacingLinear f g) :
    ∃ E, WiredCutExecution (.negAtom b) (2, []) (3, []) (ρ₀.relocate f) (ρ₁.relocate g) E := by
  obtain ⟨M, hM⟩ := hcut.2.1.support
  obtain ⟨N, hN⟩ := hcut.2.2.2.1.support
  have hcl := diagramClasses_holds S κ a b c B ρ₀ ρ₁ f g hcut
  have hD : ∀ m : {m : Nat // m < M * N ∧ SolvablePair f g (m / N) (m % N)},
      ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ f g) DualD,
        δ.CorrectSaturated ∧ PassesThrough δ (m.1 / N) (m.1 % N) :=
    fun m => hcl.2.1 _ _ m.2.2
  show ∃ E, IsExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
    (compositeUnion b ρ₀ ρ₁ f g) E
  refine tableExecution_of_principalFamily Subtype.val (fun _ _ h => Subtype.ext h)
    (fun m => Classical.choose (hD m)) (fun m => (Classical.choose_spec (hD m)).1)
    (fun m m' h => ?_) (fun δ hδ => ?_) fun m => ?_
  · obtain ⟨e₁, e₂⟩ := (hcl.2.2 _ _ _ _ _ _ (Classical.choose_spec (hD m)).1
      (Classical.choose_spec (hD m')).1 (Classical.choose_spec (hD m)).2
      (Classical.choose_spec (hD m')).2).mp h
    exact Subtype.ext (by rw [← Nat.mod_add_div m.1 N, ← Nat.mod_add_div m'.1 N, e₁, e₂])
  · obtain ⟨k, j, hp, hkj⟩ := hcl.1 δ hδ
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
    exact (hcl.2.2 _ _ _ _ _ _ hδ hspec.1 hp hspec.2).mpr ⟨hmk.symm, hmj.symm⟩
  · have hδ := (Classical.choose_spec (hD m)).1
    obtain ⟨v₀, v₁, v₂, k, j, q, q', t, u, -, -, hv₀, hv₁, hv₂, hcases, hq, hq', -⟩ :=
      cellOutputsGuards_holds.2 S κ a b c B ρ₀ ρ₁ f g hcut _ hδ
    obtain ⟨-, -, -, w, -⟩ := principalFactorisation_holds.2 S κ a b c B ρ₀ ρ₁ f g hcut hlin _ hδ
      v₀ v₁ v₂ k j q q' t u hv₀ hv₁ hv₂ hcases hq hq'
    exact ⟨w⟩

/-- **`PMCuts.linearCutExecutions`, proved** (generated; ledger G3.PM, given S0.* and S1.wire; the
review of #538, 6169801694, item 7; the review of #542, 6171532939, item 8 (iv)):
1. `PMCuts.cut_exists_execution`;
2. at the owner's fixed typing, the two representatives at the assignment `[A, B, C]`
   (`arrowQuotientCaseArrow_typing_iff`) are R_c-shaped, so per-star arrows with a star
   (`perStarArrow_of_rcShaped`, `exists_occurs_of_rcShaped`), and R00's root relocations are
   relocations of a composite (`compositeRelocations_root`): the cut has an execution, a
   `CompositeExecution 1`, as the owner's `arrowQuotientExecutions_at` builds one under `HMGU`;
3. a second factor with linear guards gives every facing pair a linear side
   (`PMCuts.facingLinear_of_linearGuards`).
For every pair with a linear side, not for every pair: this is not the owner's
`arrowQuotientExecutionsAt`. No `HMGU`. -/
theorem linearCutExecutions_holds : linearCutExecutions := by
  have h2 : ∀ (S : SortSignature) (A B C : CaseSort S.Base) (f : ArrowQuotientRep A B)
      (g : ArrowQuotientRep B C), FacingLinear f.1 g.1 → ∃ E, CompositeExecution 1 f.1 g.1 E := by
    intro S A B C f g hlin
    let κ : Nat → Option (CaseSort S.Base) := fun n => [A, B, C][n]?
    have h0 : κ 0 = some A := rfl
    have h1 : κ 1 = some B := rfl
    have h2 : κ 2 = some C := rfl
    have hf := ((arrowQuotientCaseArrow_typing_iff h0 h1).mpr f.2).1.toRcShaped
    have hg := ((arrowQuotientCaseArrow_typing_iff h1 h2).mpr g.2).1.toRcShaped
    obtain ⟨E, hE⟩ := cut_exists_execution (κ := κ) (a := 0) (b := 1) (c := 2)
      ⟨h1, perStarArrow_of_rcShaped h0 hf, exists_occurs_of_rcShaped hf,
        perStarArrow_of_rcShaped h1 hg, exists_occurs_of_rcShaped hg, compositeRelocations_root⟩
      hlin
    exact ⟨E, _, _, compositeRelocations_root, hE⟩
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ hcut hlin => cut_exists_execution hcut hlin, h2,
    fun S A B C f g hlin => h2 S A B C f g (facingLinear_of_linearGuards hlin)⟩

/-! ## Existence on classes, and its compatibility with the owner's -/

/-- **What the class-level composite chose** (support; ledger G1.comp, given S0.* and S1.wire):
representatives `f` of `p` and `g` of `q`, and an execution `E` of their wired cut, a
representative by Lemma A, whose class `PMCuts.classComp` is, by definition. Equalities of
`≃_c`-classes. -/
theorem classComp_spec {S : SortSignature} (hcl : ClassExecutionsAt S)
    (hA : arrowQuotientLemmaAAt S) {A B C : CaseSort S.Base} (p : ArrowQuotientHom A B)
    (q : ArrowQuotientHom B C) :
    ∃ (f : ArrowQuotientRep A B) (g : ArrowQuotientRep B C) (E : ArrowQuotientRep A C),
      ArrowQuotientHom.ofRep f = p ∧ ArrowQuotientHom.ofRep g = q ∧
        CompositeExecution 1 f.1 g.1 E.1 ∧ classComp hcl hA p q = ArrowQuotientHom.ofRep E :=
  have h := hcl A B C p q
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
      (hA A B C _ _ _ (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec h))).2.2).1⟩,
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1,
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.1,
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2, rfl⟩

/-- **`PMCuts.classComposition`, proved** (generated; ledger G3.PM, given S0.* and S1.wire; the
review of #542, 6171532939, item 8 (iv): "prove compatibility when both hold"), over every sort
signature:
1. the owner's hypothesis at a class's representatives (`ArrowQuotientHom.exists_rep`);
2. the class-level composite is the class of an execution of representatives of the two classes
   (`PMCuts.classComp_spec`), so of every execution of every representatives, by congruence;
3. the owner's composite is the class of every actual cut (`ArrowQuotientHom.comp_ofRep`), so of
   the class-level composite's;
4. the class-level composite's relation is its execution's, the relational composite by Lemma A.
Equalities of `≃_c`-classes, and of relations between closed terms in clause 4. No `HMGU`. -/
theorem classComposition_holds : classComposition := by
  intro S
  refine ⟨fun hex A B C p q => ?_, fun hcl hA hc A B C f g E hE => ?_,
    fun hex hcl hA hc A B C p q => ?_, fun hs hcl hA A B C p q x z => ?_⟩
  · obtain ⟨f, rfl⟩ := ArrowQuotientHom.exists_rep p
    obtain ⟨g, rfl⟩ := ArrowQuotientHom.exists_rep q
    obtain ⟨E, hE⟩ := hex A B C f g
    exact ⟨f, g, E, rfl, rfl, hE⟩
  · obtain ⟨f', g', E', hf', hg', hE', heq⟩ :=
      classComp_spec hcl hA (ArrowQuotientHom.ofRep f) (ArrowQuotientHom.ofRep g)
    rw [heq]
    exact ArrowQuotientHom.ofRep_eq_ofRep_iff.mpr (hc A B C f' f g' g
      (ArrowQuotientHom.ofRep_eq_ofRep_iff.mp hf') (ArrowQuotientHom.ofRep_eq_ofRep_iff.mp hg')
      E'.1 E.1 hE' hE)
  · obtain ⟨f, g, E, rfl, rfl, hE, heq⟩ := classComp_spec hcl hA p q
    rw [heq]
    exact ArrowQuotientHom.comp_ofRep hex hA hc f g hE
  · obtain ⟨f, g, E, rfl, rfl, hE, heq⟩ := classComp_spec hcl hA p q
    rw [heq]
    exact (hA A B C f g E.1 hE).2 x z

/-! ## At N, with no `HMGU` -/

/-- **Every class at N has a representative with linear guards** (generated; ledger G3.PM, given
S0.* and S3.N; IK report §1.5, l. 297: "every arrow is ≃_c to a presentation with linear, N-sorted
guards"): a representative's relation is a function of PM (`isPMFunction_of_caseArrow`, by Lemma
L), whose linear presentation splits into a case-defined arrow with that relation
(`caseArrow_cellSplit`, `arrowRel_cellSplit_iff`), with linear guards
(`PMCuts.linearGuards_cellSplit`); one relation, so one class, by Result S at N
(`arrowQuotientSeparation_at`, D1-b). An equality of `≃_c`-classes; no `HMGU`, and no
execution. -/
theorem exists_linearRep_nat (A B : CaseSort natSignature.Base) (p : ArrowQuotientHom A B) :
    ∃ f : ArrowQuotientRep A B, ArrowQuotientHom.ofRep f = p ∧ LinearGuards f.1 := by
  obtain ⟨f₀, rfl⟩ := ArrowQuotientHom.exists_rep p
  obtain ⟨cells, hcells, hdis, hex, hrel⟩ :=
    isPMFunction_of_caseArrow (κ := arrowQuotientTyping A B) (a := 0) (b := 1) rfl rfl f₀.2
  have hc' : ∀ c ∈ cells, InT natSignature c.1 A c.2.1 ∧ InT natSignature c.1 B c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x :=
    fun c hc => ⟨(hcells c hc).1, (hcells c hc).2.2.1, (hcells c hc).2.2.2⟩
  refine ⟨⟨cellSplit cells, caseArrow_cellSplit isValue_natValue rfl rfl hc' hdis hex⟩,
    ArrowQuotientHom.ofRep_eq_ofRep_iff.mpr ((arrowQuotientSeparation_at natOracle A B _ f₀).mpr
      fun x y => (arrowRel_cellSplit_iff isValue_natValue rfl rfl hc').trans (hrel x y).symm),
    linearGuards_cellSplit fun c hc => (hcells c hc).2.1⟩

/-- **`PMCuts.classExecutionsNat`, proved** (generated; ledger G3.PM, given S0.*, S1.wire and S3.N;
the review of #542, 6171532939, item 8 (iv): "a new existence hypothesis on CLASSES"):
1. `PMCuts.exists_linearRep_nat`;
2. a representative with linear guards of the second class has an execution of its wired cut
   with every first representative (`PMCuts.linearCutExecutions_holds`, clause 3);
3. so every two classes have representatives with an execution, a representative of the first
   class being taken (`ArrowQuotientHom.exists_rep`).
Existence on classes, and in clause 2 for every first representative. No `HMGU`. -/
theorem classExecutionsNat_holds : classExecutionsNat := by
  have h2 : ∀ (A B C : CaseSort natSignature.Base) (f : ArrowQuotientRep A B)
      (q : ArrowQuotientHom B C), ∃ (g : ArrowQuotientRep B C) (E : RawConstellation signature),
        ArrowQuotientHom.ofRep g = q ∧ LinearGuards g.1 ∧ CompositeExecution 1 f.1 g.1 E := by
    intro A B C f q
    obtain ⟨g, hg, hlin⟩ := exists_linearRep_nat B C q
    obtain ⟨E, hE⟩ := linearCutExecutions_holds.2.2 natSignature A B C f g hlin
    exact ⟨g, E, hg, hlin, hE⟩
  refine ⟨exists_linearRep_nat, h2, fun A B C p q => ?_⟩
  obtain ⟨f, rfl⟩ := ArrowQuotientHom.exists_rep p
  obtain ⟨g, E, hg, -, hE⟩ := h2 A B C f q
  exact ⟨f, g, E, rfl, hg, hE⟩

/-- **`PMCuts.classCompositionNat`, proved** (generated; ledger G3.PM, given S0.*, S1.wire, L.hMGU
and S3.N; the review of #542, 6171532939, item 8 (iv): "prove compatibility when both hold"):
1. `PMCuts.classExecutionsNat_holds`, clause 3;
2. `PMCuts.classComposition_holds`, clause 4, at Result S at N, `NatHom.rel` being the owner's
   relation of a class at it, by definition;
3. `PMCuts.classComposition_holds`, clause 3, at the existence that `HMGU` gives
   (`arrowQuotientExecutions_at`) and at Lemma A and congruence at N, `NatHom.comp hMGU` being
   the owner's composition at them, by definition.
`HMGU` enters clause 3 only, as the hypothesis of the composition compared with. -/
theorem classCompositionNat_holds : classCompositionNat :=
  ⟨classExecutionsNat_holds.2.2, fun hcl =>
    ⟨fun A B C p q x z => (classComposition_holds natSignature).2.2.2
        (arrowQuotientSeparation_at natOracle) hcl
        (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue) A B C p q x z,
      fun hMGU A B C p q => (classComposition_holds natSignature).2.2.1
        (arrowQuotientExecutions_at hMGU) hcl
        (arrowQuotientLemmaA_at natOracle SortCode.nat isValue_natValue)
        (arrowQuotientCongr_at natOracle SortCode.nat isValue_natValue) A B C p q⟩⟩

end PMCuts

end TranscendentalSyntax.MLL.CaseTyped.Naturals
