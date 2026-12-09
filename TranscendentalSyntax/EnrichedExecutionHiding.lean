import TranscendentalSyntax.EnrichedExecutionLabels

/-!
# Enriched execution: hiding's interface (M2 of hiding adequacy)

What the contraction and the expansion of the paper's proof of hiding adequacy (Theorem `thm:HA`,
Lemmas 2.2 to 2.4) read off `Hide_A(X)`, on HAP's representation R2 of `EnrichedExecution`. This
step states the targets; the proofs follow.

- **The targets**, each to be proved by the theorem of the same name in lower case:
  `EnrichedObject.HideStarAtCode`, `EnrichedObject.HideStarsAtCodes`, `EnrichedObject.HideRays`,
  `EnrichedObject.UnionHideRays`, `EnrichedObject.UnionHideStars`,
  `EnrichedObject.ResidualPlainInstance`, `EnrichedObject.HideObjective`,
  `EnrichedObject.HideWellLabelled`, `EnrichedObject.HideHidingHypotheses`,
  `EnrichedObject.HideUnionObligations`, `EnrichedObject.UnionDualEdgeEven`,
  `EnrichedObject.UnionDualLabelsEven`, `EnrichedObject.HideUnionLabelsNotDual` and
  `EnrichedObject.HideUnionEdgesNotDual`.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the results are original (#58 records
7540076431 and 7541654458).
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

end TranscendentalSyntax.SourceStellar
