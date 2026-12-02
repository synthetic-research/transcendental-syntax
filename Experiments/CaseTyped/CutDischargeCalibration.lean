import Experiments.CaseTyped.CutDischarge

/-!
# R_c⁺: cut discharge, calibrated (H3c.3, and H3c.2's regressions)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. (The full module docstring is written with the last step.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The blank bystander (H3c.3) -/

/-- **`id_1` with a blank bystander** (calibration; ledger G1.comp; #58 record 7327471280, H3c.3:
"Adding a blank bystander"): the closed star `[+i(⋆), −o(⋆)]` and the blank star `[]`, at `0` and
`1`. The blank star has no input and no output, so the constellation is outside the per-star
arrow-shaped fragment (`not_plainArrowShape_calBystander`). -/
def calBystander : RawConstellation signature :=
  RawConstellation.ofList [groundStar unitTerm unitTerm, blankStar]

/-- **The table of `id_1`, `[+i(⋆), −o(⋆)]`** (calibration; ledger G1.comp): the one row `(⋆, ⋆)`.
-/
def calIdOne : List (Term signature × Term signature) := [(unitTerm, unitTerm)]

/-- **The bystander has no ray** (support; ledger S0.sequent). -/
theorem rayRef_calBystander_one (p : Nat) : calBystander.rayRef 1 p = none := by
  simp [RawConstellation.rayRef, calBystander, RawConstellation.ofList, blankStar]

/-- **`id_1` with a blank bystander is outside the fragment** (calibration; ledger G1.comp): its
blank star has no input. -/
theorem not_plainArrowShape_calBystander : ¬ PlainArrowShape calBystander := fun h => by
  obtain ⟨p, π, hp⟩ := h.shape.input 1 rfl
  rw [rayRef_calBystander_one] at hp
  cases hp

namespace Fixtures

/-- **The statement: a blank bystander discharges the cut and misses the boundary** (H3c.3; stated
before its proof, `Fixtures.blankBystanderDischarges_holds`; #58 record 7327471280, H3c.3: "Adding a
blank bystander gives a saturated singleton with no free cut ray, hence it discharges vacuously
but fails external boundary coverage … shows why a general execution rule cannot simply be
CutDischarged alone"): the counterexample to "cut discharge alone is an execution rule". In the
cut union of `id_1` with a blank bystander (`calBystander`) against `id_1`, at the relocations of
a composite, some correct saturated diagram discharges the cut, and no free port carries the input
`+(0)` or the output `−(1)`: off the fragment, the equivalence of `cutUnionDischarge` fails. -/
def blankBystanderDischarges : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ calBystander (rowTable calIdOne)) DualD,
      δ.CorrectSaturated ∧ δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ∧
      (¬ ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 true (rootSite 0)) ∧
      ¬ ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 false (rootSite 1)

end Fixtures

section Bystander

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {g : RawConstellation signature}

/-- **The bystander's star in the cut union has no ray** (support; ledger S0.exec): at `4 · 1`,
relocated, still blank. -/
theorem rayRef_calBystander_union (p : Nat) :
    (compositeUnion b ρ₀ ρ₁ calBystander g).rayRef (4 * 1) p = none := by
  rw [compositeUnion_rayRef_first]
  change (calBystander.mapRays ρ₀.ray).rayRef 1 p = none
  rw [RawConstellation.rayRef_mapRays, rayRef_calBystander_one]
  rfl

/-- **The bystander alone is a correct saturated diagram with no port** (support; ledger S0.exec):
no equation, and no ray to link or to leave free. -/
theorem calBystander_single :
    (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ calBystander g) DualD (4 * 1)
        (compositeUnion_isSome_first (j := 1) rfl)).CorrectSaturated ∧
      ((LinkDiagram.single (compositeUnion b ρ₀ ρ₁ calBystander g) DualD (4 * 1)
        (compositeUnion_isSome_first (j := 1) rfl)).Port → False) := by
  have noRay : ∀ (k : Nat) (r : IndexedRay (compositeUnion b ρ₀ ρ₁ calBystander g) k),
      k = 4 * 1 → False := fun k r hk => by
    subst hk
    have e := r.rayRef_eq
    rw [rayRef_calBystander_union] at e
    cases e
  refine ⟨⟨LinkDiagram.single_correct _ _, LinkDiagram.single_saturated _ fun d =>
    ⟨fun h => noRay _ d.left h, fun h => noRay _ d.right h⟩⟩, fun q => ?_⟩
  · have e := LinkDiagram.rayRef_starAt _ q.1 q.2
    rw [show (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ calBystander g) DualD (4 * 1)
        (compositeUnion_isSome_first (j := 1) rfl)).map.vertex q.1 = 4 * 1 from rfl,
      rayRef_calBystander_union] at e
    cases e

end Bystander

/-- **A blank bystander discharges the cut and misses the boundary** (H3c.3; calibration; ledger
G1.comp, given S0.*; the statement `Fixtures.blankBystanderDischarges`): the bystander alone
(`calBystander_single`) is correct and saturated, and has no port at all, so no free cut ray, and
no free input or output. -/
theorem Fixtures.blankBystanderDischarges_holds : Fixtures.blankBystanderDischarges := by
  intro b ρ₀ ρ₁ _
  obtain ⟨hcs, hnoport⟩ := calBystander_single (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁)
    (g := rowTable calIdOne)
  exact ⟨_, hcs, fun q _ => (hnoport q).elim, fun ⟨q, _, _⟩ => hnoport q,
    fun ⟨q, _, _⟩ => hnoport q⟩

/-! ## The selected execution's regressions (H3c.2), and the bystander under it (H3c.3) -/

namespace Fixtures

/-- **The statement: from an empty source every selected composite is empty; in particular
`id_1 ∘ !_{0,1}` is empty** (H3c.2; stated before its proof, `Fixtures.selectedEmptySource_holds`;
#58 record 7327471280, H3c.2: "For source 0, every selected output is empty; in particular
id_1 ∘ !_{0,1} is empty"): over any sort signature, a table whose inputs are closed values of an
uninhabited sort `Z` has no row, and every selected composite of it with a closed table has no
star. The table `!_{0,1}` is the empty table, and its selected composites with `id_1` are exactly
the empty constellation: it is one, with no `HMGU`, and every one is empty. -/
def selectedEmptySource : Prop :=
  (∀ (S : SortSignature) (Z : CaseSort S.Base), ¬ SortInhabited S Z →
    ∀ (b : Nat) (F G : List (Term signature × Term signature)), ClosedRows G →
      (∀ r ∈ F, IsValue S Z r.1) →
        F = [] ∧ ∀ E, SelectedCompositeExecution b (rowTable F) (rowTable G) E → ∀ k, E k = none) ∧
    ∀ b : Nat, SelectedCompositeExecution b (rowTable []) (rowTable calIdOne)
        (emptyConstellation signature) ∧
      ∀ E, SelectedCompositeExecution b (rowTable []) (rowTable calIdOne) E → ∀ k, E k = none

/-- **The statement: the bare wire is rejected** (H3c.2; stated before its proof,
`Fixtures.selectedBareWireRejected_holds`; H3c.2: "the bare wire is rejected even though ordinary
untyped execution includes it"): for two empty tables, at the relocations of a composite, the bare
wire is a correct saturated diagram, so every ordinary execution covers it, but it does not
discharge the cut, and every selected execution is empty. -/
def selectedBareWireRejected : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ (rowTable []) (rowTable [])) DualD 2
        compositeUnion_isSome_wire).CorrectSaturated ∧
      ¬ (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ (rowTable []) (rowTable [])) DualD 2
        compositeUnion_isSome_wire).CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ∧
      ∀ E, IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ (rowTable []) (rowTable [])) E → ∀ k, E k = none

/-- **The statement: through an empty intermediate every selected composite is empty** (H3c.2;
stated before its proof, `Fixtures.selectedEmptyIntermediate_holds`; H3c.2: "Through an empty
intermediate sort a total first factor must itself be empty"): over any sort signature, tables
whose outputs, for the first, and inputs, for the second, are closed values of an uninhabited
sort `Z` have no row, and every selected composite of them is empty. -/
def selectedEmptyIntermediate : Prop :=
  ∀ (S : SortSignature) (Z : CaseSort S.Base), ¬ SortInhabited S Z →
    ∀ (b : Nat) (F G : List (Term signature × Term signature)),
      (∀ r ∈ F, IsValue S Z r.2) → (∀ r ∈ G, IsValue S Z r.1) →
        F = [] ∧ G = [] ∧
          ∀ E, SelectedCompositeExecution b (rowTable F) (rowTable G) E → ∀ k, E k = none

/-- **The statement: under the selected execution, the bystander gives a star with no ray** (H3c.3;
stated before its proof, `Fixtures.blankBystanderSelected_holds`; H3c.3: "shows why a general
execution rule cannot simply be CutDischarged alone"): selecting by cut discharge alone, every
selected execution of `id_1` with a blank bystander, cut against `id_1`, has a star with no ray, no
arrow's output. -/
def blankBystanderSelected : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    ∀ E, IsSelectedExecution DualD (cutSites (.negAtom b) (2, []) (3, []))
        (compositeUnion b ρ₀ ρ₁ calBystander (rowTable calIdOne)) E →
      ∃ o : E.Occurrence, (E.starAt o).1 = 0

end Fixtures

/-- **The table of `id_1` is closed** (support; ledger S0.pres): `⋆` is a closed value. -/
theorem closedRows_calIdOne : ClosedRows calIdOne := by
  have hv : IsValue genSignature .one unitTerm := .unit
  intro r hr
  rw [calIdOne, List.mem_singleton] at hr
  subst hr
  exact ⟨⟨InTWith.plainTerm hv, ground_of_isValue hv⟩, ⟨InTWith.plainTerm hv, ground_of_isValue hv⟩⟩

/-- **The empty table is closed** (support; ledger S0.sequent). -/
theorem closedRows_nil : ClosedRows ([] : List (Term signature × Term signature)) :=
  fun _ h => absurd h (List.not_mem_nil)

/-- **A selected composite with an empty table is empty** (support; ledger S0.exec): for every
choice of relocations (`cutTable_selected_incomplete`). -/
theorem selectedComposite_empty_of_incomplete {b : Nat}
    {F G : List (Term signature × Term signature)} (hF : ClosedRows F) (hG : ClosedRows G)
    (h : F = [] ∨ G = []) {E : RawConstellation signature}
    (hE : SelectedCompositeExecution b (rowTable F) (rowTable G) E) : ∀ k, E k = none := by
  obtain ⟨ρ₀, ρ₁, hρ, hsel⟩ := hE
  exact (cutTable_selected_incomplete hρ hF hG h).2 E hsel

/-- **A table of values of an uninhabited sort is empty** (support; ledger S0.pres): a row would
give a closed value. -/
theorem eq_nil_of_values_uninhabited {S : SortSignature} {Z : CaseSort S.Base}
    (hZ : ¬ SortInhabited S Z) {F : List (Term signature × Term signature)}
    {v : Term signature × Term signature → Term signature} (h : ∀ r ∈ F, IsValue S Z (v r)) :
    F = [] :=
  eq_nil_of_forall_not_mem fun r hr => hZ ⟨_, h r hr⟩

/-- **From an empty source every selected composite is empty; in particular `id_1 ∘ !_{0,1}`**
(H3c.2; calibration; ledger G1.comp, given S0.*; the statement `Fixtures.selectedEmptySource`): a
table of closed values of an uninhabited sort has no row (`eq_nil_of_values_uninhabited`), and
then no diagram discharges the cut (`cutTable_selected_incomplete`). -/
theorem Fixtures.selectedEmptySource_holds : Fixtures.selectedEmptySource := by
  refine ⟨fun S Z hZ b F G hG hF => ?_, fun b => ?_⟩
  · obtain rfl := eq_nil_of_values_uninhabited hZ hF
    exact ⟨rfl, fun E hE => selectedComposite_empty_of_incomplete closedRows_nil hG (.inl rfl) hE⟩
  · refine ⟨⟨_, _, compositeRelocations_root,
      (cutTable_selected_incomplete compositeRelocations_root closedRows_nil closedRows_calIdOne
        (.inl rfl)).1⟩, fun E hE =>
      selectedComposite_empty_of_incomplete closedRows_nil closedRows_calIdOne (.inl rfl) hE⟩

/-- **The bare wire is rejected** (H3c.2; calibration; ledger G1.comp, given S0.*; the statement
`Fixtures.selectedBareWireRejected`): the bare wire is correct and saturated
(`cutUnion_wire_witness`), it has no `f` vertex, so it does not discharge the cut
(`cutUnion_cutDischarged_iff`), and every selected execution is empty
(`cutTable_selected_incomplete`). -/
theorem Fixtures.selectedBareWireRejected_holds : Fixtures.selectedBareWireRejected := by
  intro b ρ₀ ρ₁ hρ
  have hf := closedRows_nil.plainArrowShape
  have hfe : ∀ k, ¬ Occurs (rowTable ([] : List (Term signature × Term signature))) k :=
    fun k hk => Nat.not_lt_zero _ (occurs_rowTable.mp hk)
  obtain ⟨hcs, -⟩ := cutUnion_wire_witness (b := b) hρ hf hf hfe hfe
  refine ⟨hcs, fun hd => ?_, (cutTable_selected_incomplete hρ closedRows_nil closedRows_nil
    (.inl rfl)).2⟩
  obtain ⟨⟨v, hv⟩, -⟩ := (cutUnion_cutDischarged_iff hρ hf hf hcs.2).mp hd
  exact absurd (show (2 : Nat) % 4 = 0 from hv) (by decide)

/-- **Through an empty intermediate every selected composite is empty** (H3c.2; calibration;
ledger G1.comp, given S0.*; the statement `Fixtures.selectedEmptyIntermediate`): both tables have
no row (`eq_nil_of_values_uninhabited`), and then every selected composite is empty
(`cutTable_selected_incomplete`). -/
theorem Fixtures.selectedEmptyIntermediate_holds : Fixtures.selectedEmptyIntermediate := by
  intro S Z hZ b F G hF hG
  obtain rfl := eq_nil_of_values_uninhabited hZ hF
  obtain rfl := eq_nil_of_values_uninhabited hZ hG
  exact ⟨rfl, rfl, fun E hE =>
    selectedComposite_empty_of_incomplete closedRows_nil closedRows_nil (.inl rfl) hE⟩

/-- **Under the selected execution, the bystander gives a star with no ray** (H3c.3; calibration;
ledger G1.comp, given S0.*; the statement `Fixtures.blankBystanderSelected`): the bystander alone is
a correct saturated diagram that discharges the cut (`Fixtures.blankBystanderDischarges_holds`'s
diagram), so a representative is isomorphic to it; that representative's vertices are all at the
blank star, so it has no port, and its output star, and every variant of it, has no ray. -/
theorem Fixtures.blankBystanderSelected_holds : Fixtures.blankBystanderSelected := by
  intro b ρ₀ ρ₁ _ E ⟨rep, _, _, hcov, hvar⟩
  obtain ⟨hcs, hnoport⟩ := calBystander_single (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁)
    (g := rowTable calIdOne)
  obtain ⟨o, ho⟩ := hcov _ hcs fun q _ => (hnoport q).elim
  refine ⟨o, ?_⟩
  -- the representative's vertices are all at the bystander
  have hst : (rep o).VertexStars [4 * 1] := (ho.vertexStars_iff _).mp
    ⟨fun _ => List.mem_singleton.mpr rfl, fun k hk => ⟨⟨0, Nat.one_pos⟩,
      (List.mem_singleton.mp hk).symm⟩⟩
  have noPort : (rep o).Port → False := fun q => by
    have e := (rep o).rayRef_starAt q.1 q.2
    rw [List.mem_singleton.mp (hst.1 q.1), rayRef_calBystander_union] at e
    cases e
  obtain ⟨u, π, -, -⟩ := hvar o
  have hzero : ((rep o).outputStar u (cutSites (.negAtom b) (2, []) (3, []))).1 = 0 := by
    show ((rep o).freePorts.map _).length = 0
    rw [List.length_map,
      @eq_nil_of_forall_not_mem _ (rep o).freePorts fun q _ => noPort q]
    rfl
  rw [hzero] at π
  exact Nat.le_zero.mp (fin_le_of_injective π.forward fun x y h => by
    rw [← π.leftInv x, ← π.leftInv y, h])

end TranscendentalSyntax.MLL.CaseTyped
