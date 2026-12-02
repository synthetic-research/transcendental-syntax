import Experiments.CaseTyped.ArrowRelations

/-!
# R_c⁺: the cells of an arrow, its presentation by guards and outputs

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module reads a case-defined arrow as the sources write it,
`{[+i(π_k), −o(t_k)]}` (IK report l. 26), a finite list of cells `(Γ_k, π_k, t_k)`: a sort context,
a guard and an output. P3's third proof wave reads arrows through it: A2 (`arrowsOutOfNat`, in
`CaseTyped.Naturals.UnaryArrows`) and K2's image (`pmAdequacy`, in `CaseTyped.Naturals.PM`), whose
target `IsPMFunction` is stated on such cells. Nothing here is special to N: every statement is
over any sort signature.

**What it proves.**
- *The cell of a star* (`IsCellOf`): the star's input payload, its output payload, and a sort
  context that types the star, cut down to the star's variables (`restrictCtx`). Every star of a
  typed constellation of the arrow shape has one (`exists_isCellOf`); its guard and its output are
  the star's (`IsCellOf.guard_eq`, `IsCellOf.output_eq`); they are in `T_A` and `T_B`
  (`IsCellOf.inT`); a closed sorted substitution of any context that types the star is one of the
  cell's context (`IsCellOf.closedSorted`), two contexts typing one star agreeing on its variables;
  the cell's instances are pairs of the relation (`IsCellOf.arrowRel`); and in a determinate
  arrow, the context sorts only variables of the guard (`IsCellOf.hasVar_guard`).
- *The cells of an arrow, as a list* (`exists_cells`): one cell for each star, over a constellation
  of finite support, without choice, cells at different places being cells of different stars.
  Then the relation of the arrow is the union of its cells' (`arrowRel_iff_cells`), its guards are
  pairwise non-unifiable when its splits are well-shaped (`disjointFamily_cells`), and they are
  exhaustive when the arrow is (`exhaustiveFamily_cells`).
- *A case-defined arrow is presented by cells* (`exists_cells_of_caseArrow`): over a sort signature
  with a value of each sort, a list of cells, each with its guard in `T_A` and its output in `T_B`
  under a context that sorts only variables of the guard, the guards pairwise non-unifiable and
  exhaustive, whose instances are exactly the pairs of the arrow's relation.

**Source contract.** IK report l. 26 ("Arrows A → B are admissible single-leaf constellations
{[+i(π_k), −o(t_k)]} at {i: A, o: B}: typed, determinate (vars(t_k) ⊆ vars(π_k)), with pairwise
non-unifiable guards") and l. 79 (PM's presentations, "a finite partition of V_A into instance sets
of linear patterns, with output terms over each pattern's variables"); DT report ll. 14–15 (`R_f`,
"R_f(c) = ⟦t_kρ⟧ for the unique k with c = π_kρ"). Read-only in the Gate 0 notes
(reports/IK-final-report.md, reports/DT-final-report.md).

**What is not claimed.** That a list of cells is an arrow: the converse, from cells to a
case-defined arrow, is `CaseTyped.Naturals.PM`'s. Nothing up to `~ps` or on the nose: a star may
carry pads, which no cell records, and the cells present the relation. Nothing about verdicts.

**Choices made here.**
- *A cell's context is cut down to its star's variables.* `ArrowRel` takes any context that types
  the star; two such contexts agree on the star's variables (`RayTyped.ctx_eq`) and may differ
  elsewhere, so the restricted one is the one whose closed sorted substitutions every other
  context's are.
- *The list follows the stars' indices*, below the support's bound: finite choice, by
  `CaseTyped.ConsumerTests`' `exists_list_of_forall`.
- *Stated over any sort signature, and kept here.* The statements have no second consumer outside
  this wave (candidates to move to the base, beside `CaseTyped.ArrowRelations`' fibres).

**Choice.** `exists_cells_of_caseArrow` uses `Classical.choice`, through IC6
(`memberIffExhaustive_at`), which gives the exhaustiveness of a member. Every other declaration
here rests on `propext` and `Quot.sound` alone.

**Ledger** (plan §4). Scope: naturals. Support: `IsCellOf` (S0.sequent), and, proved,
`exists_isCellOf`, `IsCellOf.occurs`, `IsCellOf.guard`, `IsCellOf.output`, `IsCellOf.guard_eq`,
`IsCellOf.output_eq`, `IsCellOf.inT`, `IsCellOf.closedSorted`, `IsCellOf.arrowRel`,
`IsCellOf.hasVar_guard`, `exists_cells`, `arrowRel_iff_cells`, `disjointFamily_cells` and
`exhaustiveFamily_cells` (S0.sequent). Generated here: `exists_cells_of_caseArrow` (G3.PM, given
S0.*).

**Imports.** `CaseTyped.ArrowRelations`, for `restrictCtx_eq_some`, and through it
`CaseTyped.ArrowPlacement` (`ArrowShape`, `arrowShape_of_rcShaped`, the arrows' location),
`CaseTyped.InternalCompleteness` (IC6, `memberIffExhaustive_at`), `CaseTyped.RelationalInvariance`
(`rayRef_eq_rayAt`, `RayTyped.ctx_eq`), `CaseTyped.Grounding` (`restrictCtx`, `starVars`) and
`CaseTyped.ConsumerTests` (`exists_list_of_forall`, `range_nodup`).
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
    ArrowRel S L i o f x y ↔ ∃ c ∈ cells, ∃ σ, ClosedSorted S c.1 σ ∧
      Term.subst σ c.2.1 = x ∧ Term.subst σ c.2.2 = y := by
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
        ∃ c ∈ cells, ∃ σ, ClosedSorted S c.1 σ ∧ Term.subst σ c.2.1 = x ∧
          Term.subst σ c.2.2 = y := by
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

end TranscendentalSyntax.MLL.CaseTyped.Naturals
