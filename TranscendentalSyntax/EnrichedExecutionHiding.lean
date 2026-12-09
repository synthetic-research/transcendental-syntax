import TranscendentalSyntax.EnrichedExecutionLabels

/-!
# Enriched execution: hiding's interface (M2 of hiding adequacy)

What the paper's proof of hiding adequacy (Theorem `thm:HA`) reads off `Hide_A(X)` in its Step 0,
its contraction (Lemmas 2.2 and 2.3) and its expansion (Lemma 2.4), on HAP's representation R2 of
`EnrichedExecution`: the values form the library's raw constellation, with a label at each star
index and position, and diagrams are the library's diagrams over the values, with value-dual edges.
In `Hide_A(X) ⊎ W` the residual of a class `κ` of `X` for `A` is at index `2·natCode κ`.

- **The residual lookups.** The star of `Hide_A(X)` at a class's code is the class's chosen
  residual, values and labels (`EnrichedObject.hide_values_natCode`,
  `EnrichedObject.hide_label_natCode`), and an index carries a star exactly when it is a class's
  code (`EnrichedObject.hide_values_isSome_iff`, by `EnrichedObject.hideOccurrences_natCode`). The
  rays there are the free ports of the chosen presentation (`EnrichedObject.hideRay`, through
  `EnrichedObject.hideRayAt`, `EnrichedObject.hide_ray_count` and `EnrichedObject.hide_ray_lt`), at
  their places in `freePortOrder` (`EnrichedObject.hideRay_position`), with the residual's value,
  the free port's ray under the chosen principal solution (`EnrichedObject.hideRay_value`), and the
  label of `X` at the free port (`EnrichedObject.hideRay_label`). The same holds at `2·natCode κ` in
  `Hide_A(X) ⊎ W` (`EnrichedObject.union_hide_values_natCode`,
  `EnrichedObject.union_hide_label_natCode`, `EnrichedObject.unionHideRay`,
  `EnrichedObject.unionHideRay_position`, `EnrichedObject.unionHideRay_value`,
  `EnrichedObject.unionHideRay_label`), whose stars are at twice a code or at an odd index over a
  star of `W` (`EnrichedObject.union_hide_values_isSome_iff`).
- **Objective values and (W1).** A residual value is a plain instance of the value of `X` at its
  free port, and its label is the label of `X` there
  (`EnrichedClass.Presentation.residual_plainInstance`): the raw presentation renames the values,
  and principal solutions are plain. So residual values are objective when the values are
  (`EnrichedClass.Presentation.residual_objective`), and instances of their labels with the same
  head colour under (W1) (`EnrichedClass.Presentation.residual_labelled`, by
  `Term.headColour_subst_of_plain`). Hiding keeps both (`EnrichedObject.hide_objective`,
  `EnrichedObject.hide_wellLabelled`, by `EnrichedObject.hide_ray_residual`), and with
  `hide_supportObjective`, `Hide_{A′}(X)` meets HA's hypotheses when `X` does
  (`EnrichedObject.hidingHypotheses_hide`).
- **The obligations.** `O(Hide_A(X) ⊎ W) = O(X ⊎ W)` (`EnrichedObject.obligation_hide_union_iff`).
- **Step 0.** When no colour of `A` occurs in `W`, a ray of `X ⊎ W` with a colour of `A` in its value
  or its label is at an even index (`EnrichedObject.union_even_of_hasSelectedColour`,
  `EnrichedObject.union_even_of_hasSelectedColour_label`), and so is a ray of a diagram over
  `X ⊎ W` with one (`EnrichedObject.union_even_of_hasSelectedColour_diagram`): an edge dual for `A`
  joins two stars of `X`. HAP's design cites a lemma `Avoids.not_dual`, which did not exist: it is
  `EnrichedObject.Avoids.not_dual`.
- **No edge dual for `A` over `Hide_A(X) ⊎ W`.** At a free port of a diagram saturated for `A`, the
  label is dual for `A` to no obligation and to nothing without a colour of `A`
  (`EnrichedObject.not_dual_portLabel`); a presentation of a class is saturated
  (`EnrichedClass.Presentation.saturatedAt`). So a label of `Hide_A(X)` is dual for `A` to no
  obligation of `X` (`EnrichedObject.hide_label_not_dual`). A label of `X ⊎ W` is an obligation of
  `X` or has no colour of `A` (`EnrichedObject.union_label_obligation_or`). Hence no two labels of
  `Hide_A(X) ⊎ W` are dual for `A` (`EnrichedObject.hide_union_label_not_dual`), nor, through the
  edge lemma `edgeValueLabel`, two values (`EnrichedObject.hide_union_value_not_dual`).
- **At the free ports of a representative, in `X ⊎ W`.** The label of `X` at a free port of a
  diagram saturated for `A` is dual for `A` to no label of `X ⊎ W`
  (`EnrichedObject.portLabel_not_dual_union`), and the value of `X ⊎ W` there to no value
  (`EnrichedObject.freePort_value_not_dual_union`). The expansion moves the edges of a diagram `δ′`
  over `Hide_A(X) ⊎ W` to these ports, so these lemmas say directly that the moved edges are not
  dual for `A`. The values' form over `Hide_A(X) ⊎ W` says it too: a link for `B` between instances
  that is not dual for `A` leaves the rays it instantiates not dual for `A`
  (`Dual.not_dual_of_subst`), and the residual values instantiate the values at the free ports.
- **Example `ex:enriched`(1).** The interface applies to `ι(Ψ)` hiding `c` against `ι(T)`
  (`EnrichedExample.hide_module_hidingHypotheses`, `EnrichedExample.module_dualEdgeEven`,
  `EnrichedExample.hide_module_edgesNotDual`).
- **The targets**, each proved by the theorem of the same name in lower case:
  `EnrichedObject.HideStarAtCode`, `EnrichedObject.HideStarsAtCodes`, `EnrichedObject.HideRays`,
  `EnrichedObject.UnionHideRays`, `EnrichedObject.UnionHideStars`,
  `EnrichedObject.ResidualPlainInstance`, `EnrichedObject.HideObjective`,
  `EnrichedObject.HideWellLabelled`, `EnrichedObject.HideHidingHypotheses`,
  `EnrichedObject.HideUnionObligations`, `EnrichedObject.UnionDualEdgeEven`,
  `EnrichedObject.UnionDualLabelsEven`, `EnrichedObject.HideUnionLabelsNotDual` and
  `EnrichedObject.HideUnionEdgesNotDual`.

**Source contract.** The lookups read Def `hiding`'s `L′` ("one labelled star for each class in
`Cl_A(X)`, its residual, read off a fixed representative with a fixed order on its free ports")
where the contraction (Lemma 2.3) puts the vertex of an `A`-component and reattaches its edges, and
where the expansion (Lemma 2.4) attaches the copy of a representative. Objective values and (W1) for
`Hide_A(X)` let the edge lemmas of `EnrichedExecutionLabels` read the edges over `Hide_A(X) ⊎ W`
in both lemmas. The obligations give both lemmas' saturation ("the same obligations:
`O(Hide_A(X) ⊎ W) = O(X ⊎ W)`"). Step 0 is the proof's Step 0, and the last two items are the
expansion's "`δ′` has no `A`-edge".

**Hypotheses.** Of HA's hypotheses (`HidingHypotheses`), the results use:
- the lookups, the residual as a plain instance, the obligations, `not_dual_portLabel` and
  `Dual.not_dual_of_subst`: none;
- `hide_objective`: objective values of `X`; `hide_wellLabelled`: (W1) for `X`;
  `hidingHypotheses_hide`: objective values, (W1) and objective templates for `X`;
- Step 0: `W` avoiding `A`, only its values for the diagrams' form and its labels for the labels';
- `hide_union_label_not_dual` and `portLabel_not_dual_union`: `W` avoiding `A`, its labels only;
- `hide_union_value_not_dual`, the edges' form and `freePort_value_not_dual_union`: objective values
  and (W1) for `X`, and `W` avoiding `A`, its values only.

None uses `OpClosed A`, `OpClosed B`, `A ⊆ B`, or the context's objective values, (W1) or
objective templates.

**Not claimed.** The contraction and the expansion themselves (M3 and M4). That no edge of a
diagram over `Hide_A(X) ⊎ W` has a colour of `A` at an end: that needs `OpClosed A` and objective
values on both sides, as `B`-dual objective rays have opposite colours
(`ObjectiveRay.dual_prefix`). In the example, the classes of `ι(Ψ)` for `c`, or that
`Hide_c(ι(Ψ))` is the hand-computed `Exh_c(Ψ)`.

**Choices.** As for HAP's targets, each target quantifies over the unification hypothesis `hMGU`,
the objects and the selections; the bijections of rays are definitions (`hideRay`,
`unionHideRay`), and the targets state that one exists. A ray's free port is named by its place in
`freePortOrder`: the backward image of the free port is the ray's position. Step 0 concludes that
the two star indices are even, the stars of `X`.

**`Classical.choice`.** Hiding chooses a presentation of each class
(`EnrichedClass.chosenPresentation`) and places the residuals by `RawConstellation.ofFamily`; classes
depend on it through the library's `SourceDiagram.correct2022`, and residuals through its order of
the free ports (`DiagramOver.freePortList`). So every result about `hide`, a class or a residual
depends on it. The others do not: `Term.headColour_subst_of_plain`,
`EnrichedObject.Avoids.not_dual`, Step 0 (`EnrichedObject.union_even_of_hasSelectedColour`,
`EnrichedObject.union_even_of_hasSelectedColour_label`,
`EnrichedObject.union_even_of_hasSelectedColour_diagram`, and the targets
`EnrichedObject.UnionDualEdgeEven` and `EnrichedObject.UnionDualLabelsEven` with their proofs),
`EnrichedObject.not_dual_portLabel`, `EnrichedObject.union_label_obligation_or`,
`EnrichedObject.portLabel_not_dual_union`, `EnrichedObject.freePort_value_not_dual_union`,
`Dual.not_dual_of_subst` and `EnrichedExample.module_dualEdgeEven`.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the results are original (M2 of hiding
adequacy, #58 records 7540076431 and 7541654458).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The targets -/

namespace EnrichedObject

/-- **Target: the star of `Hide_A(X)` at a class's code is the class's chosen residual**, its
values and its labels. This is Def `hiding`'s `L′`, "one labelled star for each class in
`Cl_A(X)`, its residual, read off a fixed representative with a fixed order on its free ports",
where the contraction (Lemma 2.3) puts the vertex that replaces an `A`-component. -/
def HideStarAtCode : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (X : EnrichedObject σ)
    (A : Bool → Nat → Prop) (κ : EnrichedClass X A),
    (X.hide hMGU A).values κ.val.val.natCode = some (κ.chosenPresentation hMGU).residual.values ∧
      ∀ pos : Nat, (X.hide hMGU A).label κ.val.val.natCode pos =
        (κ.chosenPresentation hMGU).residual.labelAt pos

/-- **Target: the stars of `Hide_A(X)` are at the classes' codes**: an index carries a star exactly
when it is the code of a class. So every vertex of a diagram over `Hide_A(X)` is at a class's
residual, which the expansion (Lemma 2.4) replaces by a copy of the class's representative. -/
def HideStarsAtCodes : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (X : EnrichedObject σ)
    (A : Bool → Nat → Prop) (k : Nat),
    ((X.hide hMGU A).values k).isSome ↔ ∃ κ : EnrichedClass X A, κ.val.val.natCode = k

/-- **Target: the rays of `Hide_A(X)` at a class's code are the free ports of its chosen
presentation**, by a bijection that sends the ray at a position to the free port at that place in
`freePortOrder`. The ray's value is the residual's value there, the free port's ray under the
chosen principal solution; its label is the label of `X` at the free port. These are the
positions at which the contraction (Lemma 2.3) reattaches the edges of a component, and from which
the expansion (Lemma 2.4) attaches them to the copy of the representative. -/
def HideRays : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (X : EnrichedObject σ)
    (A : Bool → Nat → Prop) (κ : EnrichedClass X A),
    ∃ F : IndexBijection (IndexedRay (X.hide hMGU A).values κ.val.val.natCode)
        {p : RayPort (κ.chosenPresentation hMGU).diagram.graph //
          FreePort (κ.chosenPresentation hMGU).diagram p},
      ∀ r, ((κ.chosenPresentation hMGU).diagram.freePortOrder.backward (F.forward r)).val =
          r.index.val ∧
        r.value = ((κ.chosenPresentation hMGU).solution.actualisation (F.forward r)).toSource
          (ScopeCode.forFin _) ∧
        (X.hide hMGU A).label κ.val.val.natCode r.index.val =
          X.portLabel (κ.chosenPresentation hMGU).diagram (F.forward r).val

/-- **Target: the same in `Hide_A(X) ⊎ W`**, where the class's residual is at `2·natCode κ`: the
form in which the contraction and the expansion read it. -/
def UnionHideRays : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A : Bool → Nat → Prop) (κ : EnrichedClass X A),
    ∃ F : IndexBijection
        (IndexedRay ((X.hide hMGU A).union W).values (2 * κ.val.val.natCode))
        {p : RayPort (κ.chosenPresentation hMGU).diagram.graph //
          FreePort (κ.chosenPresentation hMGU).diagram p},
      ∀ r, ((κ.chosenPresentation hMGU).diagram.freePortOrder.backward (F.forward r)).val =
          r.index.val ∧
        r.value = ((κ.chosenPresentation hMGU).solution.actualisation (F.forward r)).toSource
          (ScopeCode.forFin _) ∧
        ((X.hide hMGU A).union W).label (2 * κ.val.val.natCode) r.index.val =
          X.portLabel (κ.chosenPresentation hMGU).diagram (F.forward r).val

/-- **Target: the stars of `Hide_A(X) ⊎ W`**: an index carries a star exactly when it is twice a
class's code, or odd and at a star of `W`. The expansion's two kinds of block: copies of
representatives, and single stars of `W`. -/
def UnionHideStars : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A : Bool → Nat → Prop) (k : Nat),
    (((X.hide hMGU A).union W).values k).isSome ↔
      (∃ κ : EnrichedClass X A, k = 2 * κ.val.val.natCode) ∨
        ∃ i, k = 2 * i + 1 ∧ (W.values i).isSome

/-- **Target: a residual value is a plain instance of the value of `X` at its free port, and its
label is the label of `X` there.** The values of a residual are "values under a principal solution"
(Def `enriched-execution`), and principal solutions have plain values. This is what the expansion's
correctness (Lemma 2.4, by Fact F2) and the edge reading compare. -/
def ResidualPlainInstance : Prop :=
  ∀ (X : EnrichedObject σ) (B : Bool → Nat → Prop) (κ : EnrichedClass X B) (P : κ.Presentation)
    (k : Fin P.residual.size),
    ∃ r : IndexedRay X.values
        (P.diagram.diagram.presentation.map.vertex (P.diagram.freePortOrder.forward k).val.vertex),
      r.index.val = (P.diagram.freePortOrder.forward k).val.position ∧
        P.residual.label k = X.label
          (P.diagram.diagram.presentation.map.vertex (P.diagram.freePortOrder.forward k).val.vertex)
          r.index.val ∧
        ∃ μ : Nat → Term σ, (∀ x, PlainTerm (μ x)) ∧ P.residual.value k = Term.subst μ r.value

/-- **Target: hiding keeps objective values**: a residual value is a plain instance of an
objective value. So the edge lemmas of `EnrichedExecutionLabels` apply over `Hide_A(X) ⊎ W`. -/
def HideObjective : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (X : EnrichedObject σ)
    (A : Bool → Nat → Prop), X.values.Objective → (X.hide hMGU A).values.Objective

/-- **Target: hiding keeps (W1)**: each residual value is an instance of its label, with the same
colour at the head. -/
def HideWellLabelled : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (X : EnrichedObject σ)
    (A : Bool → Nat → Prop), X.WellLabelled → (X.hide hMGU A).WellLabelled

/-- **Target: `Hide_{A′}(X)` meets the hypotheses of hiding adequacy when `X` does**, with the
same context and selections: objective values, (W1) and objective templates. -/
def HideHidingHypotheses : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A' A B : Bool → Nat → Prop),
    HidingHypotheses X W A B → HidingHypotheses (X.hide hMGU A') W A B

/-- **Target: `O(Hide_A(X) ⊎ W) = O(X ⊎ W)`**, the equality of obligations by which the
contraction and the expansion keep saturation. -/
def HideUnionObligations : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A : Bool → Nat → Prop) (t : Term σ),
    ((X.hide hMGU A).union W).Obligation t ↔ (X.union W).Obligation t

/-- **Target, Step 0 of the proof: an edge dual for `A` of a diagram over `X ⊎ W` joins two stars
of `X`**, at even indices, when no colour of `A` occurs in `W`: "duality for `A` needs a colour of
`A` at both ends". Read on the values, the library's diagrams. -/
def UnionDualEdgeEven : Prop :=
  ∀ (X W : EnrichedObject σ) (A B : Bool → Nat → Prop)
    (δ : DiagramOver (quotientOfRaw (X.union W).values) B) (e : Fin δ.graph.edgeCount),
    W.Avoids A →
      Dual A (δ.diagram.presentation.map.edge e).left.value
        (δ.diagram.presentation.map.edge e).right.value →
      (δ.diagram.presentation.map.edge e).source % 2 = 0 ∧
        (δ.diagram.presentation.map.edge e).target % 2 = 0

/-- **Target: Step 0 on labels**: two labels of `X ⊎ W` dual for `A` are at stars of `X`. -/
def UnionDualLabelsEven : Prop :=
  ∀ (X W : EnrichedObject σ) (A : Bool → Nat → Prop) {i j : Nat}
    (r : IndexedRay (X.union W).values i) (s : IndexedRay (X.union W).values j),
    W.Avoids A → Dual A ((X.union W).label i r.index.val) ((X.union W).label j s.index.val) →
      i % 2 = 0 ∧ j % 2 = 0

/-- **Target: no two labels of `Hide_A(X) ⊎ W` are dual for `A`**, when no colour of `A` occurs in
`W`. The expansion's "`δ′` has no `A`-edge", on labels: a residual label is the label of `X` at a
free port of an `A`-class, which is `A`-saturated against `O(X)`, and the other label is a label of
`X` or of `W`, which has no colour of `A`. -/
def HideUnionLabelsNotDual : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A : Bool → Nat → Prop) {i j : Nat}
    (r : IndexedRay ((X.hide hMGU A).union W).values i)
    (s : IndexedRay ((X.hide hMGU A).union W).values j),
    W.Avoids A →
      ¬ Dual A (((X.hide hMGU A).union W).label i r.index.val)
        (((X.hide hMGU A).union W).label j s.index.val)

/-- **Target: no edge of a diagram over `Hide_A(X) ⊎ W` is dual for `A`**, on the values, the
library's diagrams, for `X` with objective values meeting (W1): through the edge lemma
`edgeValueLabel`, value duality would give label duality. -/
def HideUnionEdgesNotDual : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop)
    (δ : DiagramOver (quotientOfRaw ((X.hide hMGU A).union W).values) B)
    (e : Fin δ.graph.edgeCount),
    X.values.Objective → X.WellLabelled → W.Avoids A →
      ¬ Dual A (δ.diagram.presentation.map.edge e).left.value
        (δ.diagram.presentation.map.edge e).right.value

end EnrichedObject

/-! ## The residual lookups -/

namespace EnrichedObject

variable (X : EnrichedObject σ) (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The star of `Hide_A(X)` at a class's code is its chosen residual's values**: the class placed
there is the class, as codes are injective (`EnrichedClass.natCode_injective`). -/
theorem hide_values_natCode {A : Bool → Nat → Prop} (κ : EnrichedClass X A) :
    (X.hide hMGU A).values κ.val.val.natCode =
      some (κ.chosenPresentation hMGU).residual.values := by
  have hk : ∃ κ' : EnrichedClass X A, κ'.val.val.natCode = κ.val.val.natCode := ⟨κ, rfl⟩
  have hv : (X.hide hMGU A).values κ.val.val.natCode =
      some ((Classical.choose hk).chosenPresentation hMGU).residual.values :=
    dite_eq_left hk
  rw [hv, EnrichedClass.natCode_injective (X := X) (B := A) (Classical.choose_spec hk)]

/-- **The labels of `Hide_A(X)` at a class's code are its chosen residual's.** -/
theorem hide_label_natCode {A : Bool → Nat → Prop} (κ : EnrichedClass X A) (pos : Nat) :
    (X.hide hMGU A).label κ.val.val.natCode pos =
      (κ.chosenPresentation hMGU).residual.labelAt pos := by
  have hk : ∃ κ' : EnrichedClass X A, κ'.val.val.natCode = κ.val.val.natCode := ⟨κ, rfl⟩
  have hl : (X.hide hMGU A).label κ.val.val.natCode pos =
      ((Classical.choose hk).chosenPresentation hMGU).residual.labelAt pos :=
    dite_eq_left hk
  rw [hl, EnrichedClass.natCode_injective (X := X) (B := A) (Classical.choose_spec hk)]

theorem hideStarAtCode : HideStarAtCode (σ := σ) := fun hMGU X _ κ =>
  ⟨X.hide_values_natCode hMGU κ, X.hide_label_natCode hMGU κ⟩

/-- **An occurrence of `Hide_A(X)` is at the code of its class** (`hideOccurrences`). -/
theorem hideOccurrences_natCode (A : Bool → Nat → Prop) (o : (X.hide hMGU A).values.Occurrence) :
    ((X.hideOccurrences hMGU A).forward o).val.val.natCode = o.val :=
  RawConstellation.ofFamilyIndex_code (code := fun κ : EnrichedClass X A => κ.val.val.natCode)
    (star := fun κ => (κ.chosenPresentation hMGU).residual.values) o

/-- **An index of `Hide_A(X)` carries a star exactly when it is the code of a class.** -/
theorem hide_values_isSome_iff (A : Bool → Nat → Prop) (k : Nat) :
    ((X.hide hMGU A).values k).isSome ↔ ∃ κ : EnrichedClass X A, κ.val.val.natCode = k := by
  constructor
  · intro h
    exact ⟨_, X.hideOccurrences_natCode hMGU A ⟨k, h⟩⟩
  · rintro ⟨κ, rfl⟩
    rw [X.hide_values_natCode hMGU κ]
    rfl

theorem hideStarsAtCodes : HideStarsAtCodes (σ := σ) := fun hMGU X A k =>
  X.hide_values_isSome_iff hMGU A k

variable {X hMGU}

/-- The star of a ray of `Hide_A(X)` at a class's code has the residual's number of rays. -/
theorem hide_ray_count {A : Bool → Nat → Prop} {κ : EnrichedClass X A}
    (r : IndexedRay (X.hide hMGU A).values κ.val.val.natCode) :
    r.count = (κ.chosenPresentation hMGU).residual.size :=
  (congrArg Sigma.fst (Option.some.inj ((X.hide_values_natCode hMGU κ).symm.trans r.found))).symm

/-- The position of a ray of `Hide_A(X)` at a class's code is a position of the residual, so a
place in `freePortOrder`. -/
theorem hide_ray_lt {A : Bool → Nat → Prop} {κ : EnrichedClass X A}
    (r : IndexedRay (X.hide hMGU A).values κ.val.val.natCode) :
    r.index.val < (κ.chosenPresentation hMGU).residual.size :=
  Nat.lt_of_lt_of_eq r.index.isLt (hide_ray_count r)

variable (X hMGU)

/-- **The ray of `Hide_A(X)` at a class's code and a position of its residual.** -/
noncomputable def hideRayAt {A : Bool → Nat → Prop} (κ : EnrichedClass X A)
    (k : Fin (κ.chosenPresentation hMGU).residual.size) :
    IndexedRay (X.hide hMGU A).values κ.val.val.natCode where
  count := (κ.chosenPresentation hMGU).residual.size
  star := (κ.chosenPresentation hMGU).residual.value
  found := X.hide_values_natCode hMGU κ
  index := k

/-- **The rays of `Hide_A(X)` at a class's code are the free ports of its chosen presentation**:
the ray at a position goes to the free port at that place in `freePortOrder`. -/
noncomputable def hideRay {A : Bool → Nat → Prop} (κ : EnrichedClass X A) :
    IndexBijection (IndexedRay (X.hide hMGU A).values κ.val.val.natCode)
      {p : RayPort (κ.chosenPresentation hMGU).diagram.graph //
        FreePort (κ.chosenPresentation hMGU).diagram p} where
  forward r := (κ.chosenPresentation hMGU).diagram.freePortOrder.forward
    ⟨r.index.val, hide_ray_lt r⟩
  backward p := X.hideRayAt hMGU κ ((κ.chosenPresentation hMGU).diagram.freePortOrder.backward p)
  leftInv r := IndexedRay.ext_position (congrArg Fin.val
    ((κ.chosenPresentation hMGU).diagram.freePortOrder.leftInv ⟨r.index.val, hide_ray_lt r⟩))
  rightInv p := (κ.chosenPresentation hMGU).diagram.freePortOrder.rightInv p

variable {X hMGU}

/-- The free port of a ray is at the ray's position in `freePortOrder`. -/
theorem hideRay_position {A : Bool → Nat → Prop} {κ : EnrichedClass X A}
    (r : IndexedRay (X.hide hMGU A).values κ.val.val.natCode) :
    ((κ.chosenPresentation hMGU).diagram.freePortOrder.backward
      ((X.hideRay hMGU κ).forward r)).val = r.index.val :=
  congrArg Fin.val
    ((κ.chosenPresentation hMGU).diagram.freePortOrder.leftInv ⟨r.index.val, hide_ray_lt r⟩)

/-- **The value of a ray of `Hide_A(X)` at a class's code is the residual's value at its free
port**: the free port's ray under the chosen principal solution. -/
theorem hideRay_value {A : Bool → Nat → Prop} {κ : EnrichedClass X A}
    (r : IndexedRay (X.hide hMGU A).values κ.val.val.natCode) :
    r.value = ((κ.chosenPresentation hMGU).solution.actualisation
      ((X.hideRay hMGU κ).forward r)).toSource (ScopeCode.forFin _) :=
  IndexedRay.value_eq_of_position r (X.hideRayAt hMGU κ ⟨r.index.val, hide_ray_lt r⟩) rfl

/-- **The label of a ray of `Hide_A(X)` at a class's code is the label of `X` at its free
port.** -/
theorem hideRay_label {A : Bool → Nat → Prop} {κ : EnrichedClass X A}
    (r : IndexedRay (X.hide hMGU A).values κ.val.val.natCode) :
    (X.hide hMGU A).label κ.val.val.natCode r.index.val =
      X.portLabel (κ.chosenPresentation hMGU).diagram ((X.hideRay hMGU κ).forward r).val := by
  rw [X.hide_label_natCode hMGU κ, LabelledStar.labelAt, dite_eq_left (hide_ray_lt r)]
  rfl

theorem hideRays : HideRays (σ := σ) := fun hMGU X _ κ =>
  ⟨X.hideRay hMGU κ, fun r => ⟨hideRay_position r, hideRay_value r, hideRay_label r⟩⟩

variable (X hMGU)

/-- **The rays of `Hide_A(X) ⊎ W` at twice a class's code are the free ports of its chosen
presentation**: the rays of `Hide_A(X)` at the code (`unionRayEven`), then `hideRay`. -/
noncomputable def unionHideRay (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    (κ : EnrichedClass X A) :
    IndexBijection (IndexedRay ((X.hide hMGU A).union W).values (2 * κ.val.val.natCode))
      {p : RayPort (κ.chosenPresentation hMGU).diagram.graph //
        FreePort (κ.chosenPresentation hMGU).diagram p} :=
  ((X.hide hMGU A).unionRayEven W κ.val.val.natCode).symm.trans (X.hideRay hMGU κ)

variable {X hMGU}

/-- The free port of a ray of the union is at the ray's position in `freePortOrder`. -/
theorem unionHideRay_position {W : EnrichedObject σ} {A : Bool → Nat → Prop}
    {κ : EnrichedClass X A}
    (r : IndexedRay ((X.hide hMGU A).union W).values (2 * κ.val.val.natCode)) :
    ((κ.chosenPresentation hMGU).diagram.freePortOrder.backward
      ((X.unionHideRay hMGU W κ).forward r)).val = r.index.val :=
  hideRay_position (((X.hide hMGU A).unionRayEven W _).backward r)

/-- **Its value is the residual's value at its free port.** -/
theorem unionHideRay_value {W : EnrichedObject σ} {A : Bool → Nat → Prop}
    {κ : EnrichedClass X A}
    (r : IndexedRay ((X.hide hMGU A).union W).values (2 * κ.val.val.natCode)) :
    r.value = ((κ.chosenPresentation hMGU).solution.actualisation
      ((X.unionHideRay hMGU W κ).forward r)).toSource (ScopeCode.forFin _) :=
  hideRay_value (((X.hide hMGU A).unionRayEven W _).backward r)

/-- **Its label is the label of `X` at its free port.** -/
theorem unionHideRay_label {W : EnrichedObject σ} {A : Bool → Nat → Prop}
    {κ : EnrichedClass X A}
    (r : IndexedRay ((X.hide hMGU A).union W).values (2 * κ.val.val.natCode)) :
    ((X.hide hMGU A).union W).label (2 * κ.val.val.natCode) r.index.val =
      X.portLabel (κ.chosenPresentation hMGU).diagram ((X.unionHideRay hMGU W κ).forward r).val := by
  rw [(X.hide hMGU A).union_label_even W κ.val.val.natCode r.index.val]
  exact hideRay_label (((X.hide hMGU A).unionRayEven W _).backward r)

theorem unionHideRays : UnionHideRays (σ := σ) := fun hMGU X W _ κ =>
  ⟨X.unionHideRay hMGU W κ,
    fun r => ⟨unionHideRay_position r, unionHideRay_value r, unionHideRay_label r⟩⟩

variable (X hMGU)

/-- **The star of `Hide_A(X) ⊎ W` at twice a class's code is its chosen residual's values.** -/
theorem union_hide_values_natCode (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    (κ : EnrichedClass X A) :
    ((X.hide hMGU A).union W).values (2 * κ.val.val.natCode) =
      some (κ.chosenPresentation hMGU).residual.values :=
  ((X.hide hMGU A).values.disjointUnion_even W.values _).trans (X.hide_values_natCode hMGU κ)

/-- **Its labels are the residual's.** -/
theorem union_hide_label_natCode (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    (κ : EnrichedClass X A) (pos : Nat) :
    ((X.hide hMGU A).union W).label (2 * κ.val.val.natCode) pos =
      (κ.chosenPresentation hMGU).residual.labelAt pos :=
  ((X.hide hMGU A).union_label_even W _ pos).trans (X.hide_label_natCode hMGU κ pos)

/-- **An index of `Hide_A(X) ⊎ W` carries a star exactly when it is twice a class's code, or odd
and at a star of `W`.** -/
theorem union_hide_values_isSome_iff (W : EnrichedObject σ) (A : Bool → Nat → Prop) (k : Nat) :
    (((X.hide hMGU A).union W).values k).isSome ↔
      (∃ κ : EnrichedClass X A, k = 2 * κ.val.val.natCode) ∨
        ∃ i, k = 2 * i + 1 ∧ (W.values i).isSome := by
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have h' : ((X.hide hMGU A).values (k / 2)).isSome := by
        rw [← RawConstellation.disjointUnion_of_even (X.hide hMGU A).values W.values hk]
        exact h
      obtain ⟨κ, hκ⟩ := (X.hide_values_isSome_iff hMGU A (k / 2)).mp h'
      exact Or.inl ⟨κ, by omega⟩
    · have h' : (W.values (k / 2)).isSome := by
        rw [← RawConstellation.disjointUnion_of_odd (X.hide hMGU A).values W.values hk]
        exact h
      exact Or.inr ⟨k / 2, by omega, h'⟩
  · rintro (⟨κ, rfl⟩ | ⟨i, rfl, h⟩)
    · rw [X.union_hide_values_natCode hMGU W κ]
      rfl
    · change ((X.hide hMGU A).values.disjointUnion W.values (2 * i + 1)).isSome = true
      rw [RawConstellation.disjointUnion_odd]
      exact h

theorem unionHideStars : UnionHideStars (σ := σ) := fun hMGU X W A k =>
  X.union_hide_values_isSome_iff hMGU W A k

end EnrichedObject

/-! ## Objective values and (W1) -/

/-- **A plain substitution keeps the colour at the head**: it keeps every head, and puts a plain
term, which has no colour at its head, at a variable. -/
theorem Term.headColour_subst_of_plain {μ : Nat → Term σ} (hμ : ∀ x, PlainTerm (μ x))
    (t : Term σ) : (Term.subst μ t).headColour = t.headColour := by
  cases t with
  | var x => exact (hμ x).headColour_eq_none
  | app head args => cases head <;> rfl

namespace EnrichedClass

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop} {κ : EnrichedClass X B}

/-- **A presentation of a class is saturated**, as its class is. -/
theorem Presentation.saturatedAt (P : κ.Presentation) : X.SaturatedAt B P.diagram := by
  have h := κ.property.1
  rw [← P.represents] at h
  exact (X.saturated_sourceDiagramOf B P.diagram).mp h

/-- **A residual value is a plain instance of the value of `X` at its free port, and its label is
the label of `X` there.** The value is the ray of the raw presentation at the free port, a renaming
of the value of `X` there (`quotientOfRaw_eq_rename_at`), under the principal solution, whose terms
are plain (`DiagramOver.PrincipalProblemSolution.plain_substitution`), as in the library's
`RayInjectiveCorrectSaturatedDiagram.Presentation.output_toSource`. -/
theorem Presentation.residual_plainInstance (P : κ.Presentation) (k : Fin P.residual.size) :
    ∃ r : IndexedRay X.values
        (P.diagram.diagram.presentation.map.vertex (P.diagram.freePortOrder.forward k).val.vertex),
      r.index.val = (P.diagram.freePortOrder.forward k).val.position ∧
        P.residual.label k = X.label
          (P.diagram.diagram.presentation.map.vertex (P.diagram.freePortOrder.forward k).val.vertex)
          r.index.val ∧
        ∃ μ : Nat → Term σ, (∀ x, PlainTerm (μ x)) ∧ P.residual.value k = Term.subst μ r.value := by
  obtain ⟨r, hr⟩ := P.diagram.rayAt_of_portAvailable (R := X.values) rfl
    (P.diagram.freePortOrder.forward k).property.1
  obtain ⟨ρ, hρ⟩ := quotientOfRaw_eq_rename_at P.diagram.identifies.symm
    (P.diagram.diagram.presentation.map.vertex (P.diagram.freePortOrder.forward k).val.vertex)
  refine ⟨r, hr, by rw [hr]; rfl, fun x => (P.solution.substitution
      (P.diagram.freePortOrder.forward k).val.vertex (ρ.forward x)).toSource (ScopeCode.forFin _),
    fun _ => PlainScopedTerm.toSource _ (P.solution.plain_substitution _ _), ?_⟩
  change (ScopedTerm.subst P.solution.substitution
      (P.diagram.freeRayTerm (P.diagram.freePortOrder.forward k))).toSource (ScopeCode.forFin _) = _
  rw [DiagramOver.freeRayTerm_eq_rayTermOn, SourceDualDescent.toSource_subst_fromTerm]
  unfold DiagramOver.rayTermOn
  rw [← hr, RawConstellation.rayTermAt_rename hρ r, Term.subst_rename]

/-- **A residual value is objective**, for objective values: a plain instance of an objective
value (`ObjectiveRay.subst_plain`). -/
theorem Presentation.residual_objective (P : κ.Presentation) (hobj : X.values.Objective)
    (k : Fin P.residual.size) : ObjectiveRay (P.residual.value k) := by
  obtain ⟨r, -, -, μ, hμ, heq⟩ := P.residual_plainInstance k
  rw [heq]
  exact (hobj r).subst_plain hμ

/-- **A residual value is an instance of its label with the same colour at the head**, for values
meeting (W1): an instance of the value of `X` at the free port, itself an instance of its label,
and a plain instance keeps the head (`Term.headColour_subst_of_plain`). -/
theorem Presentation.residual_labelled (P : κ.Presentation) (hwl : X.WellLabelled)
    (k : Fin P.residual.size) : LabelledRay (P.residual.value k) (P.residual.label k) := by
  obtain ⟨r, -, hl, μ, hμ, heq⟩ := P.residual_plainInstance k
  obtain ⟨hh, ν, hν⟩ := hwl r
  rw [heq, hl]
  exact ⟨(Term.headColour_subst_of_plain hμ r.value).trans hh, fun x => Term.subst μ (ν x),
    (SourceDualDescent.subst_subst μ ν _).symm.trans (congrArg (Term.subst μ) hν)⟩

end EnrichedClass

namespace EnrichedObject

theorem residualPlainInstance : ResidualPlainInstance (σ := σ) := fun _ _ _ P k =>
  P.residual_plainInstance k

variable {X : EnrichedObject σ} {hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)}

/-- **A ray of `Hide_A(X)` is at a position of a class's chosen residual**, at the class's code,
with the residual's value and label there. -/
theorem hide_ray_residual {A : Bool → Nat → Prop} {k : Nat}
    (r : IndexedRay (X.hide hMGU A).values k) :
    ∃ (κ : EnrichedClass X A) (j : Fin (κ.chosenPresentation hMGU).residual.size),
      κ.val.val.natCode = k ∧ r.value = (κ.chosenPresentation hMGU).residual.value j ∧
        (X.hide hMGU A).label k r.index.val = (κ.chosenPresentation hMGU).residual.label j := by
  obtain ⟨κ, rfl⟩ := (X.hide_values_isSome_iff hMGU A k).mp (by rw [r.found]; rfl)
  exact ⟨κ, ⟨r.index.val, hide_ray_lt r⟩, rfl, hideRay_value r, hideRay_label r⟩

variable (X hMGU)

/-- **Hiding keeps objective values** (`EnrichedClass.Presentation.residual_objective`). -/
theorem hide_objective (A : Bool → Nat → Prop) (hobj : X.values.Objective) :
    (X.hide hMGU A).values.Objective := by
  intro k r
  obtain ⟨κ, j, -, hv, -⟩ := hide_ray_residual r
  rw [hv]
  exact (κ.chosenPresentation hMGU).residual_objective hobj j

/-- **Hiding keeps (W1)** (`EnrichedClass.Presentation.residual_labelled`). -/
theorem hide_wellLabelled (A : Bool → Nat → Prop) (hwl : X.WellLabelled) :
    (X.hide hMGU A).WellLabelled := by
  intro k r
  obtain ⟨κ, j, -, hv, hl⟩ := hide_ray_residual r
  rw [hv, hl]
  exact (κ.chosenPresentation hMGU).residual_labelled hwl j

/-- **`Hide_{A′}(X)` meets the hypotheses of hiding adequacy when `X` does**: objective values,
(W1), and objective templates (`hide_supportObjective`); the rest is about the context and the
selections. -/
theorem hidingHypotheses_hide {W : EnrichedObject σ} {A' A B : Bool → Nat → Prop}
    (h : HidingHypotheses X W A B) : HidingHypotheses (X.hide hMGU A') W A B :=
  ⟨X.hide_objective hMGU A' h.objective, X.hide_wellLabelled hMGU A' h.wellLabelled,
    X.hide_supportObjective hMGU A' h.objective h.wellLabelled h.supportObjective,
    h.contextObjective, h.contextWellLabelled, h.contextSupportObjective, h.opClosed_left,
    h.opClosed_right, h.subset, h.avoids⟩

theorem hideObjective : HideObjective (σ := σ) := fun hMGU X A =>
  X.hide_objective hMGU A

theorem hideWellLabelled : HideWellLabelled (σ := σ) := fun hMGU X A =>
  X.hide_wellLabelled hMGU A

theorem hideHidingHypotheses : HideHidingHypotheses (σ := σ) := fun hMGU X _ _ _ _ =>
  X.hidingHypotheses_hide hMGU

/-! ## The obligations of the union -/

/-- **`O(Hide_A(X) ⊎ W) = O(X ⊎ W)`**: the obligations of a union are its sides'
(`obligation_union_iff`), and hiding keeps them (`obligation_hide_iff`). -/
theorem obligation_hide_union_iff (W : EnrichedObject σ) (A : Bool → Nat → Prop) {t : Term σ} :
    ((X.hide hMGU A).union W).Obligation t ↔ (X.union W).Obligation t := by
  rw [obligation_union_iff, obligation_union_iff, X.obligation_hide_iff hMGU A]

theorem hideUnionObligations : HideUnionObligations (σ := σ) := fun hMGU X W A _ =>
  X.obligation_hide_union_iff hMGU W A

/-! ## Step 0 -/

/-- **A ray of an object in which no colour of `A` occurs is dual for `A` to nothing**, by its
value or by its label, on either side: duality for `A` needs a colour of `A` at both ends (`Dual`'s
first two conjuncts). HAP's design cites this as `Avoids.not_dual`. -/
theorem Avoids.not_dual {W : EnrichedObject σ} {A : Bool → Nat → Prop} (hW : W.Avoids A)
    {i : Nat} (r : IndexedRay W.values i) (t : Term σ) :
    ¬ Dual A r.value t ∧ ¬ Dual A t r.value ∧ ¬ Dual A (W.label i r.index.val) t ∧
      ¬ Dual A t (W.label i r.index.val) :=
  ⟨fun h => (hW.1 r).1 h.1, fun h => (hW.1 r).1 h.2.1, fun h => (hW.1 r).2 h.1,
    fun h => (hW.1 r).2 h.2.1⟩

/-- **A ray of `X ⊎ W` whose value has a colour of `A` is at a star of `X`**, an even index, when
no colour of `A` occurs in `W`. -/
theorem union_even_of_hasSelectedColour (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    (hW : W.Avoids A) {k : Nat} (r : IndexedRay (X.union W).values k)
    (h : HasSelectedColour A r.value) : k % 2 = 0 := by
  rcases X.union_ray_cases W r with ⟨hk, -⟩ | ⟨-, r', hv, -⟩
  · exact hk
  · rw [← hv] at h
    exact ((hW.1 r').1 h).elim

/-- **So is one whose label has a colour of `A`.** -/
theorem union_even_of_hasSelectedColour_label (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    (hW : W.Avoids A) {k : Nat} (r : IndexedRay (X.union W).values k)
    (h : HasSelectedColour A ((X.union W).label k r.index.val)) : k % 2 = 0 := by
  rcases X.union_ray_cases W r with ⟨hk, -⟩ | ⟨hk, r', -, hi⟩
  · exact hk
  · rw [X.union_label_of_odd W hk, ← hi] at h
    exact ((hW.1 r').2 h).elim

/-- **A ray of a diagram over `X ⊎ W` with a colour of `A` is at a star of `X`**: the rays of the
diagram's raw presentation are the values renamed (`valueDiagram_ray`), and renaming keeps colours
(`hasSelectedColour_rename`). -/
theorem union_even_of_hasSelectedColour_diagram (W : EnrichedObject σ) {A B : Bool → Nat → Prop}
    (hW : W.Avoids A) (δ : DiagramOver (quotientOfRaw (X.union W).values) B) {k : Nat}
    (r : IndexedRay δ.raw k) (h : HasSelectedColour A r.value) : k % 2 = 0 := by
  obtain ⟨ρ, hρ⟩ := (X.union W).valueDiagram_ray δ k
  rw [hρ r, hasSelectedColour_rename] at h
  refine X.union_even_of_hasSelectedColour W hW (r.across (shape_of_quotientOfRaw_eq δ.identifies)) ?_
  rw [← RawConstellation.rayTermAt_eq]
  exact h

theorem unionDualEdgeEven : UnionDualEdgeEven (σ := σ) := fun X W _ _ δ _ hW h =>
  ⟨X.union_even_of_hasSelectedColour_diagram W hW δ _ h.1,
    X.union_even_of_hasSelectedColour_diagram W hW δ _ h.2.1⟩

theorem unionDualLabelsEven : UnionDualLabelsEven (σ := σ) := fun X W _ _ _ r s hW h =>
  ⟨X.union_even_of_hasSelectedColour_label W hW r h.1,
    X.union_even_of_hasSelectedColour_label W hW s h.2.1⟩

/-! ## No edge dual for `A` over `Hide_A(X) ⊎ W` -/

/-- **At a free port of a diagram saturated for `A`, the label is dual for `A` to no obligation,
and to nothing without a colour of `A`.** -/
theorem not_dual_portLabel {A : Bool → Nat → Prop} {δ : DiagramOver (quotientOfRaw X.values) A}
    (hδ : X.SaturatedAt A δ) {p : RayPort δ.graph} (hp : FreePort δ p) {t : Term σ}
    (ht : X.Obligation t ∨ ¬ HasSelectedColour A t) : ¬ Dual A (X.portLabel δ p) t :=
  fun h => ht.elim (fun ho => hδ p hp t ho h) fun hc => hc h.2.1

/-- **A label of `X ⊎ W` is an obligation of `X`, or has no colour of `A`**, when no colour of `A`
occurs in `W`. -/
theorem union_label_obligation_or (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    (hW : W.Avoids A) {j : Nat} (s : IndexedRay (X.union W).values j) :
    X.Obligation ((X.union W).label j s.index.val) ∨
      ¬ HasSelectedColour A ((X.union W).label j s.index.val) := by
  rcases X.union_ray_cases W s with ⟨hj, s', -, hi⟩ | ⟨hj, s', -, hi⟩
  · rw [X.union_label_of_even W hj, ← hi]
    exact Or.inl (Or.inl ⟨_, s', rfl⟩)
  · rw [X.union_label_of_odd W hj, ← hi]
    exact Or.inr (hW.1 s').2

variable {X hMGU}

/-- **A label of `Hide_A(X)` is dual for `A` to no obligation of `X`, and to nothing without a
colour of `A`**: it is the label of `X` at a free port of the chosen presentation of an `A`-class
(`hide_ray_residual`), which is saturated for `A` against `O(X)`. -/
theorem hide_label_not_dual {A : Bool → Nat → Prop} {k : Nat}
    (r : IndexedRay (X.hide hMGU A).values k) {t : Term σ}
    (ht : X.Obligation t ∨ ¬ HasSelectedColour A t) :
    ¬ Dual A ((X.hide hMGU A).label k r.index.val) t := by
  obtain ⟨κ, j, rfl, -, hl⟩ := hide_ray_residual r
  rw [hl]
  exact X.not_dual_portLabel (κ.chosenPresentation hMGU).saturatedAt
    ((κ.chosenPresentation hMGU).diagram.freePortOrder.forward j).property ht

variable (X hMGU)

/-- **No two labels of `Hide_A(X) ⊎ W` are dual for `A`**, when no colour of `A` occurs in `W`:
the first is a label of `W`, with no colour of `A`, or a residual label (`hide_label_not_dual`),
and the second is a label of `X` (`isLabel_of_isLabel_hide`) or of `W`
(`union_label_obligation_or`). -/
theorem hide_union_label_not_dual (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    (hW : W.Avoids A) {i j : Nat} (r : IndexedRay ((X.hide hMGU A).union W).values i)
    (s : IndexedRay ((X.hide hMGU A).union W).values j) :
    ¬ Dual A (((X.hide hMGU A).union W).label i r.index.val)
      (((X.hide hMGU A).union W).label j s.index.val) := by
  have ht := ((X.hide hMGU A).union_label_obligation_or W hW s).imp_left
    (X.obligation_hide_iff hMGU A).mp
  rcases (X.hide hMGU A).union_ray_cases W r with ⟨hi, r', -, hri⟩ | ⟨hi, r', -, hri⟩
  · rw [(X.hide hMGU A).union_label_of_even W hi r.index.val, ← hri]
    exact hide_label_not_dual r' ht
  · rw [(X.hide hMGU A).union_label_of_odd W hi r.index.val, ← hri]
    exact (hW.not_dual r' _).2.2.1

theorem hideUnionLabelsNotDual : HideUnionLabelsNotDual (σ := σ) := fun hMGU X W _ _ _ r s hW =>
  X.hide_union_label_not_dual hMGU W hW r s

/-- **No two values of `Hide_A(X) ⊎ W` are dual for `A`**, for `X` with objective values meeting
(W1), when no colour of `A` occurs in `W`: a value of `W` has no colour of `A`, and two dual
residual values have dual labels (`edgeValueLabel`, as hiding keeps objective values and (W1)),
which `hide_label_not_dual` excludes. -/
theorem hide_union_value_not_dual (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A) {i j : Nat}
    (r : IndexedRay ((X.hide hMGU A).union W).values i)
    (s : IndexedRay ((X.hide hMGU A).union W).values j) : ¬ Dual A r.value s.value := by
  intro h
  rcases (X.hide hMGU A).union_ray_cases W r with ⟨-, r', hrv, -⟩ | ⟨-, r', hrv, -⟩
  · rcases (X.hide hMGU A).union_ray_cases W s with ⟨-, s', hsv, -⟩ | ⟨-, s', hsv, -⟩
    · rw [← hrv, ← hsv] at h
      exact hide_label_not_dual r'
        (Or.inl (Or.inl (X.isLabel_of_isLabel_hide hMGU A ⟨_, s', rfl⟩)))
        ((X.hide hMGU A).edgeValueLabel A (X.hide_objective hMGU A hobj)
          (X.hide_wellLabelled hMGU A hwl) r' s' h)
    · rw [← hsv] at h
      exact (hW.not_dual s' _).2.1 h
  · rw [← hrv] at h
    exact (hW.not_dual r' _).1 h

/-- The edges of a diagram over `Hide_A(X) ⊎ W` join renamed values (`valueDiagram_ray`), and
duality is invariant under renaming (`dual_rename_iff`). -/
theorem hideUnionEdgesNotDual : HideUnionEdgesNotDual (σ := σ) := by
  intro hMGU X W A B δ e hobj hwl hW h
  have hs := shape_of_quotientOfRaw_eq δ.identifies
  obtain ⟨ρ₁, h₁⟩ := ((X.hide hMGU A).union W).valueDiagram_ray δ
    (δ.diagram.presentation.map.edge e).source
  obtain ⟨ρ₂, h₂⟩ := ((X.hide hMGU A).union W).valueDiagram_ray δ
    (δ.diagram.presentation.map.edge e).target
  rw [h₁, h₂, dual_rename_iff] at h
  apply X.hide_union_value_not_dual hMGU W hobj hwl hW
    ((δ.diagram.presentation.map.edge e).left.across hs)
    ((δ.diagram.presentation.map.edge e).right.across hs)
  rw [← RawConstellation.rayTermAt_eq ((δ.diagram.presentation.map.edge e).left.across hs),
    ← RawConstellation.rayTermAt_eq ((δ.diagram.presentation.map.edge e).right.across hs)]
  exact h

/-! ### At the free ports of a representative, in `X ⊎ W`

The expansion (Lemma 2.4) attaches an edge of a diagram `δ′` over `Hide_A(X) ⊎ W` at a residual to
the corresponding free port of a copy of the class's representative, over `X ⊎ W`, where the label
is the same and the value is the value of `X`, of which the residual value is an instance. The two
lemmas below say directly that the moved edge is not dual for `A`; the values' form above says it
too, through `Dual.not_dual_of_subst`. -/

variable {X}

/-- **At a free port of a diagram saturated for `A`, the label of `X` is dual for `A` to no label of
`X ⊎ W`**, when no colour of `A` occurs in `W`. -/
theorem portLabel_not_dual_union (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    {δ : DiagramOver (quotientOfRaw X.values) A} (hδ : X.SaturatedAt A δ) {p : RayPort δ.graph}
    (hp : FreePort δ p) (hW : W.Avoids A) {j : Nat} (s : IndexedRay (X.union W).values j) :
    ¬ Dual A (X.portLabel δ p) ((X.union W).label j s.index.val) :=
  X.not_dual_portLabel hδ hp (X.union_label_obligation_or W hW s)

/-- **And the value of `X ⊎ W` there is dual for `A` to no value of `X ⊎ W`**, for `X` with
objective values meeting (W1): value duality with a value of `X` would give label duality
(`edgeValueLabel`), and a value of `W` has no colour of `A`. -/
theorem freePort_value_not_dual_union (W : EnrichedObject σ) {A : Bool → Nat → Prop}
    (hobj : X.values.Objective) (hwl : X.WellLabelled)
    {δ : DiagramOver (quotientOfRaw X.values) A} (hδ : X.SaturatedAt A δ) {p : RayPort δ.graph}
    (hp : FreePort δ p) (hW : W.Avoids A)
    (r : IndexedRay (X.union W).values (2 * δ.diagram.presentation.map.vertex p.vertex))
    (hr : r.index.val = p.position) {j : Nat} (s : IndexedRay (X.union W).values j) :
    ¬ Dual A r.value s.value := by
  intro h
  rcases X.union_ray_cases W s with ⟨-, s', hsv, -⟩ | ⟨-, s', hsv, -⟩
  · rw [← hsv] at h
    have hl : Dual A (X.portLabel δ p) (X.label (j / 2) s'.index.val) := by
      have h' := X.edgeValueLabel A hobj hwl ((X.unionRayEven W _).backward r) s' h
      unfold portLabel
      rw [← hr]
      exact h'
    exact X.not_dual_portLabel hδ hp (Or.inl (Or.inl ⟨_, s', rfl⟩)) hl
  · rw [← hsv] at h
    exact (hW.not_dual s' _).2.1 h

end EnrichedObject

/-- **A link for `B` between instances that is not dual for `A` leaves the rays it instantiates
not dual for `A`.** Duality for `A` asks of a link for `B` only a colour of `A` at both ends, as the
unification conjunct of `Dual` does not read the selection, and an instance keeps every colour
(`HasSelectedColour.subst`). So "`δ′` has no `A`-edge" on the values of `Hide_A(X) ⊎ W`
(`EnrichedObject.hideUnionEdgesNotDual`) reaches the edges that the expansion moves to the free
ports of the representatives, whose values the residual values instantiate. -/
theorem Dual.not_dual_of_subst {A B : Bool → Nat → Prop} {r s : Term σ} {μ ν : Nat → Term σ}
    (hB : Dual B (Term.subst μ r) (Term.subst ν s))
    (hA : ¬ Dual A (Term.subst μ r) (Term.subst ν s)) : ¬ Dual A r s :=
  fun h => hA ⟨h.1.subst μ, h.2.1.subst ν, hB.2.2⟩

/-! ## Example `ex:enriched`(1)

The interface applies to the paper's example: `ι(Ψ)`, for `Ψ = [−c(X), +e(X)] + [+c(a)]`, hides `c`
against `ι(T)`, `T = [−e(b)] + [d]` (`EnrichedExample.module_hidingHypotheses`). -/

namespace EnrichedExample

/-- **`Hide_c(ι(Ψ))` meets the hypotheses of hiding adequacy against `ι(T)`**, as `ι(Ψ)` does. -/
theorem hide_module_hidingHypotheses
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    HidingHypotheses ((EnrichedObject.embed module).hide hMGU privateC)
      (EnrichedObject.embed context) privateC all :=
  (EnrichedObject.embed module).hidingHypotheses_hide hMGU module_hidingHypotheses

/-- **Step 0 on the example**: an edge dual for `c` of a diagram over `ι(Ψ) ⊎ ι(T)` joins two stars
of `ι(Ψ)`. -/
theorem module_dualEdgeEven
    (δ : DiagramOver (quotientOfRaw ((EnrichedObject.embed module).union
      (EnrichedObject.embed context)).values) all) (e : Fin δ.graph.edgeCount)
    (h : Dual privateC (δ.diagram.presentation.map.edge e).left.value
      (δ.diagram.presentation.map.edge e).right.value) :
    (δ.diagram.presentation.map.edge e).source % 2 = 0 ∧
      (δ.diagram.presentation.map.edge e).target % 2 = 0 :=
  EnrichedObject.unionDualEdgeEven _ _ _ _ δ e context_avoids h

/-- **No edge of a diagram over `Hide_c(ι(Ψ)) ⊎ ι(T)` is dual for `c`.** -/
theorem hide_module_edgesNotDual
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (δ : DiagramOver (quotientOfRaw (((EnrichedObject.embed module).hide hMGU privateC).union
      (EnrichedObject.embed context)).values) all) (e : Fin δ.graph.edgeCount) :
    ¬ Dual privateC (δ.diagram.presentation.map.edge e).left.value
      (δ.diagram.presentation.map.edge e).right.value :=
  EnrichedObject.hideUnionEdgesNotDual hMGU _ _ _ _ δ e module_hidingHypotheses.objective
    module_hidingHypotheses.wellLabelled context_avoids

end EnrichedExample

end TranscendentalSyntax.SourceStellar
