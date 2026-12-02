import Experiments.CaseTyped.Realisation

/-!
# R_c⁺: the cells of an arrow, its presentation by guards and outputs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module reads a case-defined arrow as the sources write it,
`{[+i(π_k), −o(t_k)]}` (IK report l. 26), a finite list of cells `(Γ_k, π_k, t_k)`: a sort context,
a guard and an output; and, back, a list of cells as an arrow. P3's third proof wave reads arrows
through it: A2 (`arrowsOutOfNat`, in `CaseTyped.Naturals.UnaryArrows`) and K2's image
(`pmAdequacy`, in `CaseTyped.Naturals.PM`), whose target `IsPMFunction` is stated on such cells.
Nothing here is special to N: every statement is over any sort signature.

**What it proves.**
- *The cell of a star* (`IsCellOf`): the star's input payload, its output payload, and a sort
  context that types the star, cut down to the star's variables (`restrictCtx`). Every star of a
  typed constellation of the arrow shape has one (`exists_isCellOf`); its guard and its output are
  the star's (`IsCellOf.guard_eq`, `IsCellOf.output_eq`); they are in `T_A` and `T_B`
  (`IsCellOf.inT`); a closed sorted substitution of any context that types the star is one of the
  cell's context (`IsCellOf.closedSorted`), two contexts typing one star agreeing on its variables;
  the cell's instances are pairs of the relation (`IsCellOf.arrowRel`); and in a determinate
  arrow, the context sorts only variables of the guard (`IsCellOf.hasVar_guard`).
- *The relation of a list of cells* (`CellRel`): the pairs that some cell and some closed sorted
  substitution of its context give, the last clause of `IsPMFunction`.
- *The cells of an arrow, as a list* (`exists_cells`): one cell for each star, over a constellation
  of finite support, without choice, cells at different places being cells of different stars.
  Then the relation of the arrow is its cells' (`arrowRel_iff_cells`), its guards are pairwise
  non-unifiable when its splits are well-shaped (`disjointFamily_cells`), and they are exhaustive
  when the arrow is (`exhaustiveFamily_cells`).
- *A case-defined arrow is presented by cells* (`exists_cells_of_caseArrow`): over a sort signature
  with a value of each sort, a list of cells, each with its guard in `T_A` and its output in `T_B`
  under a context that sorts only variables of the guard, the guards pairwise non-unifiable and
  exhaustive, whose relation is the arrow's.
- *The split of a list of cells* (`cellSplit`): one star `[+i(π), −o(t)]` for each cell. It has
  the arrow shape (`arrowShape_cellSplit`), is typed under the cells' contexts
  (`typed_cellSplit`), R_c-shaped when the guards are pairwise non-unifiable
  (`rcShaped_cellSplit`), determinate when each output is over its guard's variables
  (`determinate_cellSplit`) and exhaustive when the guards are (`exhaustiveAt_cellSplit`), and its
  relation is the cells' (`arrowRel_cellSplit_iff`).
- *A list of cells with pairwise non-unifiable, exhaustive guards is a case-defined arrow*
  (`caseArrow_cellSplit`), over a sort signature with a value of each sort: a member by IC6.

**Source contract.** IK report l. 26 ("Arrows A → B are admissible single-leaf constellations
{[+i(π_k), −o(t_k)]} at {i: A, o: B}: typed, determinate (vars(t_k) ⊆ vars(π_k)), with pairwise
non-unifiable guards"), l. 79 (PM's presentations, "a finite partition of V_A into instance sets of
linear patterns, with output terms over each pattern's variables") and §1.5, l. 302 ("a PM
presentation is admissible and exhaustive, hence a member (A1)"); DT report ll. 14–15 (`R_f`,
"R_f(c) = ⟦t_kρ⟧ for the unique k with c = π_kρ"). Read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/DT-final-report.md).

**What is not claimed.**
- Anything up to `~ps` or on the nose: a star may carry pads, which no cell records, and the cells
  present the relation. An arrow and the split of its cells have one relation; that they are `≃_c`
  is D1-b, not stated here.
- That every relation is realised: the split is built from a given finite list of cells. It is no
  table over the values of a sort: DT's ground split (`CaseTyped.Realisation`'s `groundSplit`) is
  the split at closed guards (`groundSplit_eq_cellSplit`), listed from `genValues` at the
  generated types, and nothing here lists the values of a sort.
- Nothing about verdicts beyond IC6's use.

**Choices made here.**
- *A cell's context is cut down to its star's variables.* `ArrowRel` takes any context that types
  the star; two such contexts agree on the star's variables (`RayTyped.ctx_eq`) and may differ
  elsewhere, so the restricted one is the one whose closed sorted substitutions every other
  context's are.
- *The list follows the stars' indices*, below the support's bound: finite choice, by
  `CaseTyped.ConsumerTests`' `exists_list_of_forall`.
- *The split's star is the base's `groundStar π t`*, the star `[+i(π), −o(t)]` at the arrows' sites
  with no pad, whatever the guard; its name is `CaseTyped.Realisation`'s.
- *Back from the split, a substitution is changed outside the guard's variables to the values
  `d`*: a context that types a cell's star agrees with the cell's on the guard's variables only.
- *Stated over any sort signature, and kept here.* The statements have no consumer outside this
  wave (candidates to move to the base: the cells beside `CaseTyped.ArrowRelations`' fibres, the
  split beside `CaseTyped.Realisation`'s ground split, which is its instance).

**Choice.** `exists_cells_of_caseArrow` and `caseArrow_cellSplit` use `Classical.choice`, through
IC6 (`memberIffExhaustive_at`), which relates membership and exhaustiveness. Every other
declaration here rests on `propext` and `Quot.sound` alone.

**Ledger** (plan §4). Scope: naturals. Support: `IsCellOf`, `CellRel` and `cellSplit`
(S0.sequent), and, proved, `exists_isCellOf`, `IsCellOf.occurs`, `IsCellOf.guard`,
`IsCellOf.output`, `IsCellOf.guard_eq`, `IsCellOf.output_eq`, `IsCellOf.inT`,
`IsCellOf.closedSorted`, `IsCellOf.arrowRel`, `IsCellOf.hasVar_guard`, `exists_cells`,
`arrowRel_iff_cells`, `exhaustiveFamily_cells`, `groundSplit_eq_cellSplit`, `cellSplit_eq_some`,
`occurs_cellSplit`,
`rayRef_cellSplit`, `arrowShape_cellSplit`, `rcShaped_cellSplit`, `determinate_cellSplit`,
`exhaustiveAt_cellSplit` and `arrowRel_cellSplit_iff` (S0.sequent), `disjointFamily_cells`
(S0.H3c), `rayTyped_groundStar_of_inT` and `typed_cellSplit` (S0.universe). Generated here:
`exists_cells_of_caseArrow` and `caseArrow_cellSplit` (G3.PM, given S0.*).

**Imports.** `CaseTyped.Realisation`, for the star `groundStar`, and through it
`CaseTyped.ArrowRelations` (`restrictCtx_eq_some`), `CaseTyped.ArrowPlacement` (`ArrowShape`,
`arrowShape_of_rcShaped`, the shape converse `rcShaped_of_arrowShape`, the arrows' location),
`CaseTyped.InternalCompleteness` (IC6, `memberIffExhaustive_at`), `CaseTyped.RelationalInvariance`
(`rayRef_eq_rayAt`, `RayTyped.ctx_eq`, `InT.ctx_eq`), `CaseTyped.Grounding` (`restrictCtx`,
`starVars`) and `CaseTyped.ConsumerTests` (`exists_list_of_forall`, `range_nodup`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## The cell of a star -/

section Cells

variable {S : SortSignature} {L : Location S} {i o : StableSite}
  {f : RawConstellation signature} {k : Nat} {c : SortCtx S × Term signature × Term signature}

/-- **`c` is a cell of the star `k` of `f`** (support; ledger S0.sequent; IK report l. 26, an
arrow as `{[+i(π_k), −o(t_k)]}`): its guard `c.2.1` is the payload of a `+` ray of the star at `i`,
its output `c.2.2` that of a `−` ray at `o`, and its context `c.1` a sort context that types the
star at `L`, cut down to the star's variables. -/
def IsCellOf (L : Location S) (i o : StableSite) (f : RawConstellation signature) (k : Nat)
    (c : SortCtx S × Term signature × Term signature) : Prop :=
  ∃ (s : RawStar signature) (Γ : SortCtx S) (p q : Fin s.1), f k = some s ∧
    (∀ j, RayTyped S L Γ (s.2 j)) ∧ c.1 = restrictCtx Γ s ∧
    s.2 p = LocalisedStellar.siteRay true i c.2.1 ∧
    s.2 q = LocalisedStellar.siteRay false o c.2.2

/-- **Every star of a typed arrow-shaped constellation has a cell** (support; ledger S0.sequent).
-/
theorem exists_isCellOf (hf : ArrowShape i o f) (hT : Typed S L f) (hk : Occurs f k) :
    ∃ c, IsCellOf L i o f k c := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨Γ, hΓ⟩ := hT k s hs
  obtain ⟨p, π, hp⟩ := hf.input k hk
  obtain ⟨q, t, hq⟩ := hf.output k hk
  obtain ⟨p', hp', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
  obtain ⟨q', hq', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
  exact ⟨(restrictCtx Γ s, π, t), s, Γ, p', q', hs, hΓ, rfl, hp', hq'⟩

/-- **A cell's star occurs** (support; ledger S0.sequent). -/
theorem IsCellOf.occurs (h : IsCellOf L i o f k c) : Occurs f k := by
  obtain ⟨s, -, -, -, hs, -⟩ := h
  unfold Occurs
  rw [hs]
  rfl

/-- **A cell's guard is an input payload of its star** (support; ledger S0.sequent). -/
theorem IsCellOf.guard (h : IsCellOf L i o f k c) :
    ∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true i c.2.1) := by
  obtain ⟨s, -, p, -, hs, -, -, hp, -⟩ := h
  exact ⟨p.val, by rw [rayRef_eq_rayAt hs, starRayAt_val, hp]⟩

/-- **A cell's output is an output payload of its star** (support; ledger S0.sequent). -/
theorem IsCellOf.output (h : IsCellOf L i o f k c) :
    ∃ q, f.rayRef k q = some (LocalisedStellar.siteRay false o c.2.2) := by
  obtain ⟨s, -, -, q, hs, -, -, -, hq⟩ := h
  exact ⟨q.val, by rw [rayRef_eq_rayAt hs, starRayAt_val, hq]⟩

/-- **The input payload of a star is its cell's guard** (support; ledger S0.sequent): a star of
the arrow shape holds one `+` ray at the input. -/
theorem IsCellOf.guard_eq (hf : ArrowShape i o f) (h : IsCellOf L i o f k c) {p : Nat}
    {π : Term signature} (hp : f.rayRef k p = some (LocalisedStellar.siteRay true i π)) :
    π = c.2.1 :=
  let ⟨_, hp'⟩ := h.guard
  hf.payload_eq hp hp'

/-- **The output payload of a star is its cell's output** (support; ledger S0.sequent). -/
theorem IsCellOf.output_eq (hf : ArrowShape i o f) (h : IsCellOf L i o f k c) {q : Nat}
    {t : Term signature} (hq : f.rayRef k q = some (LocalisedStellar.siteRay false o t)) :
    t = c.2.2 :=
  let ⟨_, hq'⟩ := h.output
  hf.payload_eq hq hq'

/-- **A cell's guard and output are sorted by its context** (support; ledger S0.sequent), at the
sorts of the two sites. -/
theorem IsCellOf.inT {A B : CaseSort S.Base} (hi : L.sortAt i = some A)
    (ho : L.sortAt o = some B) (h : IsCellOf L i o f k c) :
    InT S c.1 A c.2.1 ∧ InT S c.1 B c.2.2 := by
  obtain ⟨s, Γ, p, q, -, hΓ, hc, hp, hq⟩ := h
  rw [hc]
  refine ⟨inT_of_rayTyped (c := true) hi ?_, inT_of_rayTyped (c := false) ho ?_⟩
  · rw [← hp]
    exact RayTyped.restrictCtx hΓ p
  · rw [← hq]
    exact RayTyped.restrictCtx hΓ q

/-- **A closed sorted substitution of a context that types the star is one of its cell's context**
(support; ledger S0.sequent): the cell's context sorts only variables of the star, at which two
contexts typing it agree (`RayTyped.ctx_eq`). -/
theorem IsCellOf.closedSorted (h : IsCellOf L i o f k c) {s : RawStar signature}
    {Γ' : SortCtx S} (hs : f k = some s) (hΓ' : ∀ j, RayTyped S L Γ' (s.2 j))
    {σ : Nat → Term signature} (hσ : ClosedSorted S Γ' σ) : ClosedSorted S c.1 σ := by
  obtain ⟨s', Γ, -, -, hs', hΓ, hc, -, -⟩ := h
  obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
  intro x τ hx
  rw [hc] at hx
  obtain ⟨hm, hΓx⟩ := restrictCtx_eq_some hx
  obtain ⟨j, hj⟩ := mem_starVars.mp hm
  exact hσ x τ (((hΓ' j).ctx_eq (hΓ j) hj).trans hΓx)

/-- **A cell's instances are pairs of the relation** (support; ledger S0.sequent). -/
theorem IsCellOf.arrowRel (h : IsCellOf L i o f k c) {σ : Nat → Term signature}
    (hσ : ClosedSorted S c.1 σ) :
    ArrowRel S L i o f (Term.subst σ c.2.1) (Term.subst σ c.2.2) := by
  obtain ⟨s, Γ, p, q, hs, hΓ, hc, hp, hq⟩ := h
  rw [hc] at hσ
  exact ⟨k, s, restrictCtx Γ s, hs, RayTyped.restrictCtx hΓ, p, q, c.2.1, c.2.2, hp, hq, σ, hσ,
    rfl, rfl⟩

/-- **In a determinate arrow, a cell's context sorts only variables of its guard** (support; ledger
S0.sequent; IK report l. 26, "determinate (vars(t_k) ⊆ vars(π_k))"): a sorted variable of the
context is a variable of the star, which determinacy puts in the input payload. -/
theorem IsCellOf.hasVar_guard {Θ : Placement} (hf : ArrowShape i o f) (hdet : Determinate L Θ f)
    (hin : ∀ ℓ, InputSite Θ ℓ → ℓ = i) (h : IsCellOf L i o f k c) {x : Nat}
    {τ : CaseSort S.Base} (hx : c.1 x = some τ) : c.2.1.HasVar x := by
  obtain ⟨s, Γ, -, -, hs, hΓ, hc, -, -⟩ := id h
  rw [hc] at hx
  obtain ⟨j, hj⟩ := mem_starVars.mp (restrictCtx_eq_some hx).1
  obtain ⟨p', ℓ, t, hℓ, hp', ht⟩ :=
    hdet k s hs (restrictCtx Γ s) (RayTyped.restrictCtx hΓ) x τ j hx hj
  obtain rfl := hin ℓ hℓ
  rw [← h.guard_eq hf (p := p'.val) (π := t) (by rw [rayRef_eq_rayAt hs, starRayAt_val, hp'])]
  exact ht

end Cells

/-! ## The relation of a list of cells -/

/-- **The relation of a list of cells** (support; ledger S0.sequent; IK report l. 79, a function
"given by a finite partition of V_A into instance sets of linear patterns, with output terms over
each pattern's variables"; DT report l. 15, `R_f`): `x` is related to `y` when some cell and some
closed sorted substitution of its context send its guard to `x` and its output to `y`. The last
clause of `CaseTyped.Naturals.Targets`' `IsPMFunction` says that `R` is this relation. -/
def CellRel (S : SortSignature) (cells : List (SortCtx S × Term signature × Term signature))
    (x y : Term signature) : Prop :=
  ∃ c ∈ cells, ∃ σ, ClosedSorted S c.1 σ ∧ Term.subst σ c.2.1 = x ∧ Term.subst σ c.2.2 = y

/-! ## The cells of an arrow, as a list -/

section CellLists

variable {S : SortSignature} {L : Location S} {i o : StableSite}
  {f : RawConstellation signature}
  {cells : List (SortCtx S × Term signature × Term signature)}

/-- **The cells of an arrow-shaped constellation of finite support, listed** (support; ledger
S0.sequent): a list holding a cell of every star, and cells only, two of its places holding cells
of two different stars. One cell for each index of a star below the support's bound, in order;
no choice (`exists_list_of_forall`). -/
theorem exists_cells (hf : ArrowShape i o f) (hT : Typed S L f) (hsupp : ∃ N, f.SupportBelow N) :
    ∃ cells : List (SortCtx S × Term signature × Term signature),
      (∀ c ∈ cells, ∃ k, IsCellOf L i o f k c) ∧
      (∀ k, Occurs f k → ∃ c ∈ cells, IsCellOf L i o f k c) ∧
      cells.Pairwise fun c c' =>
        ∃ k k', k ≠ k' ∧ IsCellOf L i o f k c ∧ IsCellOf L i o f k' c' := by
  obtain ⟨N, hN⟩ := hsupp
  have hks : ∀ k, k ∈ (List.range N).filter (fun k => (f k).isSome) ↔ Occurs f k := fun k => by
    rw [List.mem_filter, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hN k h, h⟩⟩
  have hnd : ((List.range N).filter fun k => (f k).isSome).Nodup :=
    List.Pairwise.filter _ (range_nodup N)
  obtain ⟨cells, hlen, hcell⟩ := exists_list_of_forall (R := IsCellOf L i o f) _
    fun k hk => exists_isCellOf hf hT ((hks k).mp hk)
  refine ⟨cells, fun c hc => ?_, fun k hk => ?_, ?_⟩
  · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
    exact ⟨_, hcell idx (hlen ▸ hidx) hidx⟩
  · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hks k).mpr hk)
    exact ⟨cells[idx]'(hlen ▸ hidx), List.getElem_mem _, hcell idx hidx _⟩
  · refine List.pairwise_iff_getElem.mpr fun idx idx' h h' hlt => ?_
    exact ⟨_, _, List.pairwise_iff_getElem.mp hnd idx idx' (hlen ▸ h) (hlen ▸ h') hlt,
      hcell idx _ h, hcell idx' _ h'⟩

/-- **The relation of an arrow is the union of its cells' instances** (support; ledger S0.sequent;
DT report ll. 14–15): a pair of the relation is an instance of the cell of its star, the star's
payloads being the cell's and the pair's substitution one of the cell's context; and a cell's
instance is a pair of the relation. -/
theorem arrowRel_iff_cells (hf : ArrowShape i o f)
    (h₁ : ∀ c ∈ cells, ∃ k, IsCellOf L i o f k c)
    (h₂ : ∀ k, Occurs f k → ∃ c ∈ cells, IsCellOf L i o f k c) {x y : Term signature} :
    ArrowRel S L i o f x y ↔ CellRel S cells x y := by
  constructor
  · rintro ⟨k, s, Γ', hs, hΓ', p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩
    have hk : Occurs f k := by
      unfold Occurs
      rw [hs]
      rfl
    obtain ⟨c, hc, hcell⟩ := h₂ k hk
    have eπ : π = c.2.1 := hcell.guard_eq hf (p := p.val)
      (by rw [rayRef_eq_rayAt hs, starRayAt_val, hp])
    have et : t = c.2.2 := hcell.output_eq hf (q := q.val)
      (by rw [rayRef_eq_rayAt hs, starRayAt_val, hq])
    exact ⟨c, hc, σ, hcell.closedSorted hs hΓ' hσ, by rw [eπ], by rw [et]⟩
  · rintro ⟨c, hc, σ, hσ, rfl, rfl⟩
    obtain ⟨k, hcell⟩ := h₁ c hc
    exact hcell.arrowRel hσ

/-- **The guards of an arrow's cells are pairwise non-unifiable** (support; ledger S0.H3c), when
its splits are well-shaped and its input is case-typed: the cells at two places are cells of two
different stars, alternatives of the split at the input. -/
theorem disjointFamily_cells (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f)
    (hfs : SplitsWellShaped L f)
    (hpw : cells.Pairwise fun c c' =>
      ∃ k k', k ≠ k' ∧ IsCellOf L i o f k c ∧ IsCellOf L i o f k' c') :
    DisjointFamily S (cells.map fun c => (c.1, c.2.1)) := by
  have halt : ∀ {j j' : Nat}, Occurs f j → Occurs f j' → j' ≠ j → IsAlternative L f j i :=
    fun {j j'} hj hj' hne => by
      obtain ⟨p₁, π₁, h₁⟩ := hf.input j hj
      obtain ⟨p₂, π₂, h₂⟩ := hf.input j' hj'
      exact ⟨hcti, ⟨p₁, π₁, h₁⟩, j', hne, ⟨p₂, π₂, h₂⟩⟩
  refine List.pairwise_map.mpr (List.Pairwise.imp (fun {c c'} h => ?_) hpw)
  obtain ⟨k, k', hne, hc, hc'⟩ := h
  obtain ⟨p, hp⟩ := hc.guard
  obtain ⟨p', hp'⟩ := hc'.guard
  exact hfs.disjoint k k' i (halt hc.occurs hc'.occurs (Ne.symm hne))
    (halt hc'.occurs hc.occurs hne) hne p p' _ _ hp hp'

/-- **The guards of an exhaustive arrow's cells are exhaustive** (support; ledger S0.sequent): a
value that a star's guard covers is an instance of the guard of the star's cell. -/
theorem exhaustiveFamily_cells {A : CaseSort S.Base} (hf : ArrowShape i o f)
    (h₂ : ∀ k, Occurs f k → ∃ c ∈ cells, IsCellOf L i o f k c)
    (hex : ExhaustiveAt S L i A f) :
    ExhaustiveFamily S A (cells.map fun c => (c.1, c.2.1)) := by
  intro v hv
  obtain ⟨k, s, Γ', p, π, hs, hΓ', hp, θ, hθ, rfl⟩ := hex v hv
  have hk : Occurs f k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨c, hc, hcell⟩ := h₂ k hk
  have eπ : π = c.2.1 := hcell.guard_eq hf (p := p.val)
    (by rw [rayRef_eq_rayAt hs, starRayAt_val, hp])
  exact ⟨(c.1, c.2.1), List.mem_map.mpr ⟨c, hc, rfl⟩, θ, hcell.closedSorted hs hΓ' hθ, by rw [eπ]⟩

end CellLists

/-! ## A case-defined arrow is presented by cells -/

/-- **A case-defined arrow `A → B` is presented by cells** (generated; ledger G3.PM, given S0.*;
IK report l. 26, "Arrows A → B are admissible single-leaf constellations {[+i(π_k), −o(t_k)]} …
typed, determinate (vars(t_k) ⊆ vars(π_k)), with pairwise non-unifiable guards"; DT report
ll. 14–15, `R_f`): over a sort signature with a value `d s` of each sort, a finite list of cells
`(Γ, π, t)`, with `π ∈ T_A` and `t ∈ T_B` under `Γ`, `Γ` sorting only variables of `π`, the guards
pairwise non-unifiable and exhaustive at `A`, such that the arrow relates `x` to `y` exactly when
some cell and some closed sorted substitution of its context send its guard to `x` and its output
to `y`. The cells are the stars', one each (`exists_cells`); the guards are disjoint by the split
shape, exhaustive by IC6 (`memberIffExhaustive_at`), the arrow being a member, and the contexts
are kept to the guards' variables by determinacy. -/
theorem exists_cells_of_caseArrow {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)}
    {a b : Nat} {A B : CaseSort S.Base} {f : RawConstellation signature}
    {d : CaseSort S.Base → Term signature} (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A)
    (hb : κ b = some B) (hf : CaseArrow κ a b f) :
    ∃ cells : List (SortCtx S × Term signature × Term signature),
      (∀ c ∈ cells, InT S c.1 A c.2.1 ∧ InT S c.1 B c.2.2 ∧
        ∀ x τ, c.1 x = some τ → c.2.1.HasVar x) ∧
      DisjointFamily S (cells.map fun c => (c.1, c.2.1)) ∧
      ExhaustiveFamily S A (cells.map fun c => (c.1, c.2.1)) ∧
      ∀ x y, ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) f x y ↔
        CellRel S cells x y := by
  have hshape := arrowShape_of_rcShaped ha hb hf.1.toRcShaped
  obtain ⟨cells, h₁, h₂, hpw⟩ := exists_cells (L := arrowLocation κ a b) hshape hf.1.typed
    hf.1.support
  refine ⟨cells, fun c hc => ?_, ?_, ?_, fun x y => arrowRel_iff_cells hshape h₁ h₂⟩
  · obtain ⟨k, hcell⟩ := h₁ c hc
    obtain ⟨hπ, ht⟩ := hcell.inT (arrowLocation_sortAt_input.trans ha)
      (arrowLocation_sortAt_output.trans hb)
    exact ⟨hπ, ht, fun x τ hx => hcell.hasVar_guard hshape hf.1.determinate
      (fun ℓ hℓ => inputSite_arrow_iff.mp hℓ) hx⟩
  · exact disjointFamily_cells (arrowLocation_isCaseTyped ha hb).1 hshape hf.1.splits hpw
  · exact exhaustiveFamily_cells hshape h₂
      ((memberIffExhaustive_at S hd κ a b A B ha hb f hf.1).mp hf.2)

/-! ## The split of a list of cells, and the arrow it is

The converse: a list of cells whose guards are pairwise non-unifiable and exhaustive, each output
over its guard's variables, is the presentation of a case-defined arrow, the constellation with one
star `[+i(π), −o(t)]` for each cell. The star is the base's `groundStar π t`, whatever the guard;
DT's ground split (`CaseTyped.Realisation`'s `groundSplit`) is this split at closed guards. Here
the guards are the patterns of a given finite presentation: no table over the values of a sort is
built. -/

section Split

variable {S : SortSignature} {κ : Nat → Option (CaseSort S.Base)} {a b : Nat}
  {A B : CaseSort S.Base} {cells : List (SortCtx S × Term signature × Term signature)}

/-- **The split of a list of cells** (support; ledger S0.sequent; IK report l. 26, an arrow as
`{[+i(π_k), −o(t_k)]}`): the star `[+i(π), −o(t)]` of each cell `(Γ, π, t)`, at the arrows' input
`(0, [])` and output `(1, [])`, with no pad, in the list's order. -/
def cellSplit (cells : List (SortCtx S × Term signature × Term signature)) :
    RawConstellation signature :=
  RawConstellation.ofList (cells.map fun c => groundStar c.2.1 c.2.2)

/-- **DT's ground split is the split of its cells** (support; ledger S0.sequent; DT report §1.5,
l. 222): `groundSplit dom u` is the split of the cells `(Γ c, c, u c)`, `c ∈ dom`, whatever the
contexts. So the base's ground split is this split at closed guards. -/
theorem groundSplit_eq_cellSplit (Γ : Term signature → SortCtx S) (dom : List (Term signature))
    (u : Term signature → Term signature) :
    groundSplit dom u = cellSplit (dom.map fun c => (Γ c, c, u c)) := by
  unfold groundSplit cellSplit
  rw [List.map_map]
  rfl

/-- **The stars of a split** (support; ledger S0.sequent): the star of the `k`-th cell. -/
theorem cellSplit_eq_some {k : Nat} {s : RawStar signature} :
    cellSplit cells k = some s ↔ ∃ c, cells[k]? = some c ∧ s = groundStar c.2.1 c.2.2 := by
  show (cells.map fun c => groundStar c.2.1 c.2.2)[k]? = some s ↔ _
  rw [List.getElem?_map, Option.map_eq_some_iff]
  exact ⟨fun ⟨c, hc, he⟩ => ⟨c, hc, he.symm⟩, fun ⟨c, hc, he⟩ => ⟨c, hc, he.symm⟩⟩

/-- **A split has a star at each place of its list** (support; ledger S0.sequent). -/
theorem occurs_cellSplit {k : Nat} : Occurs (cellSplit cells) k ↔ k < cells.length := by
  unfold Occurs
  show ((cells.map fun c => groundStar c.2.1 c.2.2)[k]?).isSome = true ↔ _
  rw [List.getElem?_map, Option.isSome_map, Option.isSome_iff_ne_none, Ne,
    List.getElem?_eq_none_iff, Nat.not_le]

/-- **The rays of a split** (support; ledger S0.sequent): the star of a cell has `+i(π)` at `0`
and `−o(t)` at `1`, and no other ray. -/
theorem rayRef_cellSplit {k p : Nat} {x : Term signature} :
    (cellSplit cells).rayRef k p = some x ↔ ∃ c, cells[k]? = some c ∧
      ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) c.2.1) ∨
        (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) c.2.2)) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef h)
    obtain ⟨c, hc, rfl⟩ := cellSplit_eq_some.mp hs
    rw [LocalisedStellar.rayRef_of_some hs] at h
    refine ⟨c, hc, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    | n + 2, h =>
        rw [dite_eq_right (show ¬ n + 2 < (groundStar c.2.1 c.2.2).1 from
          Nat.not_lt.mpr (Nat.le_add_left 2 n))] at h
        cases h
  · rintro ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [LocalisedStellar.rayRef_of_some (cellSplit_eq_some.mpr ⟨c, hc, rfl⟩)]
      rfl
    · rw [LocalisedStellar.rayRef_of_some (cellSplit_eq_some.mpr ⟨c, hc, rfl⟩)]
      rfl

/-- **A split has the arrow shape** (support; ledger S0.sequent; B19): each star holds one `+` ray
at the input and one `−` ray at the output, and nothing else. -/
theorem arrowShape_cellSplit : ArrowShape (rootSite 0) (rootSite 1) (cellSplit cells) where
  sign h := by
    obtain ⟨c, -, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_cellSplit.mp h
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      exact .inr ⟨rfl, rfl⟩
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, hc, -⟩ := cellSplit_eq_some.mp hs
    exact ⟨0, c.2.1, rayRef_cellSplit.mpr ⟨c, hc, .inl ⟨rfl, rfl⟩⟩⟩
  output k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨c, hc, -⟩ := cellSplit_eq_some.mp hs
    exact ⟨1, c.2.2, rayRef_cellSplit.mpr ⟨c, hc, .inr ⟨rfl, rfl⟩⟩⟩
  uniq h h' := by
    obtain ⟨c, -, ⟨rfl, he⟩ | ⟨rfl, he⟩⟩ := rayRef_cellSplit.mp h <;>
      obtain ⟨c', -, ⟨rfl, he'⟩ | ⟨rfl, he'⟩⟩ := rayRef_cellSplit.mp h'
    · rfl
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · exact absurd ((LocalisedStellar.siteRay_inj he).1.symm.trans
        (LocalisedStellar.siteRay_inj he').1) (by decide)
    · rfl

/-- **The rays of `[+i(π), −o(t)]` are typed** (support; ledger S0.universe), at the arrows'
location, under any context that puts `π` in `T_A` and `t` in `T_B`: `CaseTyped.Realisation`'s
`rayTyped_groundStar`, for a guard that need not be closed. -/
theorem rayTyped_groundStar_of_inT (ha : κ a = some A) (hb : κ b = some B) {Γ : SortCtx S}
    {π t : Term signature} (hπ : InT S Γ A π) (ht : InT S Γ B t) (j : Fin (groundStar π t).1) :
    RayTyped S (arrowLocation κ a b) Γ ((groundStar π t).2 j) := by
  show RayTyped S _ Γ (if j.val = 0 then _ else _)
  split
  · exact .inl ⟨true, rootSite 0, π, rfl, arrowLocation_sites.mpr (.inl rfl),
      .inl ⟨A, arrowLocation_sortAt_input.trans ha, hπ⟩⟩
  · exact .inl ⟨false, rootSite 1, t, rfl, arrowLocation_sites.mpr (.inr rfl),
      .inl ⟨B, arrowLocation_sortAt_output.trans hb, ht⟩⟩

/-- **A split is typed** (support; ledger S0.universe): the star of a cell under the cell's
context. -/
theorem typed_cellSplit (ha : κ a = some A) (hb : κ b = some B)
    (hcells : ∀ c ∈ cells, InT S c.1 A c.2.1 ∧ InT S c.1 B c.2.2) :
    Typed S (arrowLocation κ a b) (cellSplit cells) := by
  intro k s hs
  obtain ⟨c, hc, rfl⟩ := cellSplit_eq_some.mp hs
  have hcd := List.mem_of_getElem? hc
  exact ⟨c.1, rayTyped_groundStar_of_inT ha hb (hcells c hcd).1 (hcells c hcd).2⟩

/-- **A split is R_c-shaped** (support; ledger S0.sequent; B19), for a nonempty list of typed cells
with pairwise non-unifiable guards: arrow-shaped, typed, finite, with a star, so the shape converse
`rcShaped_of_arrowShape` applies. -/
theorem rcShaped_cellSplit (ha : κ a = some A) (hb : κ b = some B) (hne : cells ≠ [])
    (hcells : ∀ c ∈ cells, InT S c.1 A c.2.1 ∧ InT S c.1 B c.2.2)
    (hdis : DisjointFamily S (cells.map fun c => (c.1, c.2.1))) :
    RcShaped κ (arrowPlacement a b) (cellSplit cells) := by
  refine rcShaped_of_arrowShape ha hb arrowShape_cellSplit (typed_cellSplit ha hb hcells)
    ⟨_, fun _ hk => occurs_cellSplit.mp hk⟩
    ⟨0, occurs_cellSplit.mpr (List.length_pos_iff.mpr hne)⟩ ?_
  intro k k' p p' π π' hne' h h' hu
  have hguard : ∀ {k p : Nat} {π : Term signature},
      (cellSplit cells).rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      ∃ hk : k < cells.length, cells[k].2.1 = π := fun {k p π} h => by
    obtain ⟨c, hc, ⟨-, he⟩ | ⟨-, he⟩⟩ := rayRef_cellSplit.mp h
    · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
      exact ⟨hk, ((LocalisedStellar.siteRay_inj he).2.2).symm⟩
    · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
  obtain ⟨hk, rfl⟩ := hguard h
  obtain ⟨hk', rfl⟩ := hguard h'
  have hpw := List.pairwise_iff_getElem.mp (List.pairwise_map.mp hdis)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
  · exact hpw k k' hk hk' hlt hu
  · exact hpw k' k hk' hk hgt hu.symm

/-- **A split is determinate** (support; ledger S0.sequent; B19), when each output is over its
guard's variables: a variable of a star is one of its guard. -/
theorem determinate_cellSplit {L : Location S}
    (hvars : ∀ c ∈ cells, ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) :
    Determinate L (arrowPlacement a b) (cellSplit cells) := by
  intro k s hs Γ _ x τ j _ hx
  obtain ⟨c, hc, rfl⟩ := cellSplit_eq_some.mp hs
  have hcd := List.mem_of_getElem? hc
  have hπx : c.2.1.HasVar x := by
    revert hx
    show Term.HasVar x (if j.val = 0 then _ else _) → _
    split
    · rintro ⟨_, hx⟩
      exact hx
    · rintro ⟨_, hx⟩
      exact hvars c hcd x hx
  exact ⟨⟨0, Nat.zero_lt_two⟩, rootSite 0, c.2.1, inputSite_arrow_iff.mpr rfl, rfl, hπx⟩

/-- **A split with exhaustive guards is exhaustive at its input** (support; ledger S0.sequent). -/
theorem exhaustiveAt_cellSplit (ha : κ a = some A) (hb : κ b = some B)
    (hcells : ∀ c ∈ cells, InT S c.1 A c.2.1 ∧ InT S c.1 B c.2.2)
    (hex : ExhaustiveFamily S A (cells.map fun c => (c.1, c.2.1))) :
    ExhaustiveAt S (arrowLocation κ a b) (rootSite 0) A (cellSplit cells) := by
  intro v hv
  obtain ⟨g, hg, hinst⟩ := hex v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
  exact ⟨k, groundStar c.2.1 c.2.2, c.1, ⟨0, Nat.zero_lt_two⟩, c.2.1,
    cellSplit_eq_some.mpr ⟨c, hk, rfl⟩,
    rayTyped_groundStar_of_inT ha hb (hcells c hc).1 (hcells c hc).2, rfl, hinst⟩

/-- **The relation of a split is the relation of its cells** (support; ledger S0.sequent; DT report
ll. 14–15), over a sort signature with a value `d s` of each sort, when each output is over its
guard's variables. A pair of the relation is a star's guard and output under a closed sorted
substitution of some context that types the star; that context and the cell's agree on the guard's
variables (`InT.ctx_eq`), so the substitution, changed to `d` outside them, is one of the cell's
context with the same instances. -/
theorem arrowRel_cellSplit_iff {d : CaseSort S.Base → Term signature}
    (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A) (hb : κ b = some B)
    (hcells : ∀ c ∈ cells, InT S c.1 A c.2.1 ∧ InT S c.1 B c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x) {x y : Term signature} :
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) (cellSplit cells) x y ↔
      CellRel S cells x y := by
  constructor
  · rintro ⟨k, s, Γ', hs, hΓ', p, q, π, t, hp, hq, σ, hσ, rfl, rfl⟩
    obtain ⟨c, hc, rfl⟩ := cellSplit_eq_some.mp hs
    have hcd := List.mem_of_getElem? hc
    obtain ⟨hπ, -, hvars⟩ := hcells c hcd
    have hpi : π = c.2.1 := by
      revert hp
      show (if p.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact ((LocalisedStellar.siteRay_inj e).2.2).symm
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
    have hqt : t = c.2.2 := by
      revert hq
      show (if q.val = 0 then _ else _) = _ → _
      split
      · intro e
        exact absurd (LocalisedStellar.siteRay_inj e).1 (by decide)
      · intro e
        exact ((LocalisedStellar.siteRay_inj e).2.2).symm
    subst hpi hqt
    have hπ' : InT S Γ' A c.2.1 := inT_of_rayTyped (c := true)
      (arrowLocation_sortAt_input.trans ha) (hp ▸ hΓ' p)
    refine ⟨c, hcd, fun z => if z ∈ c.2.1.varList then σ z else
      match c.1 z with
      | some s => d s
      | none => .var z, fun z s hz => ?_, ?_, ?_⟩
    · show IsValue S s (if z ∈ c.2.1.varList then σ z else
        match c.1 z with
        | some s => d s
        | none => .var z)
      by_cases hm : z ∈ c.2.1.varList
      · rw [ite_eq_left hm]
        exact hσ z s ((hπ'.ctx_eq hπ (Term.hasVar_of_mem_varList hm)).trans hz)
      · rw [ite_eq_right hm, hz]
        exact hd s
    · exact Term.subst_congr_hasVar _ _ fun z hz => ite_eq_left (Term.mem_varList hz)
    · exact Term.subst_congr_hasVar _ _ fun z hz => ite_eq_left (Term.mem_varList (hvars z hz))
  · rintro ⟨c, hc, σ, hσ, rfl, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
    exact ⟨k, groundStar c.2.1 c.2.2, c.1, cellSplit_eq_some.mpr ⟨c, hk, rfl⟩,
      rayTyped_groundStar_of_inT ha hb (hcells c hc).1 (hcells c hc).2.1, ⟨0, Nat.zero_lt_two⟩,
      ⟨1, Nat.one_lt_two⟩, c.2.1, c.2.2, rfl, rfl, σ, hσ, rfl, rfl⟩

/-- **A list of cells with pairwise non-unifiable, exhaustive guards is a case-defined arrow**
(generated; ledger G3.PM, given S0.*; IK report §1.5, l. 302, "a PM presentation is admissible and
exhaustive, hence a member (A1)"; IK report l. 26): over a sort signature with a value `d s` of
each sort, if each cell has its guard in `T_A` and its output in `T_B` under its context, the
output over the guard's variables, and the guards are pairwise non-unifiable and exhaustive at
`A`, then the split of the cells is a case-defined arrow `A → B`: R_c-shaped
(`rcShaped_cellSplit`), determinate (`determinate_cellSplit`), and a member by IC6
(`memberIffExhaustive_at`), being exhaustive (`exhaustiveAt_cellSplit`). Its relation is the
cells' (`arrowRel_cellSplit_iff`). The list is not empty: a value of `A` is covered. -/
theorem caseArrow_cellSplit {d : CaseSort S.Base → Term signature}
    (hd : ∀ s, IsValue S s (d s)) (ha : κ a = some A) (hb : κ b = some B)
    (hcells : ∀ c ∈ cells, InT S c.1 A c.2.1 ∧ InT S c.1 B c.2.2 ∧
      ∀ x, c.2.2.HasVar x → c.2.1.HasVar x)
    (hdis : DisjointFamily S (cells.map fun c => (c.1, c.2.1)))
    (hex : ExhaustiveFamily S A (cells.map fun c => (c.1, c.2.1))) :
    CaseArrow κ a b (cellSplit cells) := by
  have hne : cells ≠ [] := by
    intro h
    obtain ⟨g, hg, -⟩ := hex (d A) (hd A)
    rw [h] at hg
    cases hg
  have hty : ∀ c ∈ cells, InT S c.1 A c.2.1 ∧ InT S c.1 B c.2.2 :=
    fun c hc => ⟨(hcells c hc).1, (hcells c hc).2.1⟩
  have hadm : RcAdmissible κ (arrowPlacement a b) (cellSplit cells) :=
    ⟨rcShaped_cellSplit ha hb hne hty hdis, determinate_cellSplit fun c hc => (hcells c hc).2.2⟩
  exact ⟨hadm, (memberIffExhaustive_at S hd κ a b A B ha hb _ hadm).mpr
    (exhaustiveAt_cellSplit ha hb hty hex)⟩

end Split

end TranscendentalSyntax.MLL.CaseTyped.Naturals
