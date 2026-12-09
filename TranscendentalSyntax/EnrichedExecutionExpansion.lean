import TranscendentalSyntax.BlockExpansion
import TranscendentalSyntax.EnrichedExecutionHiding

/-!
# Enriched execution: the expansion (M4 of hiding adequacy)

The expansion of the paper's proof of hiding adequacy (Theorem `thm:HA`, Lemma 2.4), on HAP's
representation R2 of `EnrichedExecution`. A diagram `δ′` over `Hide_A(X) ⊎ W` for `B` is expanded
into one over `X ⊎ W` for `B` along blocks (`BlockExpansion`): at the residual of a class `κ` of
`X` for `A`, at index `2·natCode κ`, a copy of `κ`'s chosen presentation, moved onto the even
indices of `X ⊎ W` and from `A` to `B`; at a star of `W`, at an odd index, the one-vertex diagram
on it.

This file states the targets; their proofs follow.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Blocks of stars -/

-- A local copy of `IndexBijection.finCast` (`StagedExecutionExpansion`).
/-- The positions of two stars with as many rays, matched by `Fin.cast`. -/
private def finCastLocal {n m : Nat} (h : n = m) : IndexBijection (Fin n) (Fin m) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  leftInv _ := rfl
  rightInv _ := rfl

-- A local copy of `RawStar.ray_cast` (`StagedExecutionExpansion`).
/-- Equal stars have equal rays at matched positions. -/
private theorem rayCastLocal {s t : RawStar σ} (h : s = t) (k : Fin s.1) :
    t.2 (Fin.cast (congrArg Sigma.fst h) k) = s.2 k := by
  subst h
  rfl

namespace StarBlock

variable {Φ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A block for a star is a block for an equal star**: the same diagram, solution and
permutation, with the positions matched by `Fin.cast`. -/
def cast {s t : RawStar σ} (h : t = s) (b : StarBlock Φ S s) : StarBlock Φ S t where
  diagram := b.diagram
  rayInjective := b.rayInjective
  solution := b.solution
  port := (finCastLocal (congrArg Sigma.fst h)).trans b.port
  permutation := b.permutation
  value k := (congrArg (Term.rename b.permutation.forward) (rayCastLocal h k)).symm.trans
    (b.value _)

variable (S) in
/-- **The one-vertex block of a star** (`PresentedDiagram.single`): its positions are the free
ports (`PresentedDiagram.singleFreePorts`), with no edge to solve
(`DiagramOver.PrincipalProblemSolution.ofNoEdges`) and the identity permutation. -/
noncomputable def single (o : Φ.Occurrence) : StarBlock Φ S (Φ.starAt o) where
  diagram := PresentedDiagram.single S o
  rayInjective := DiagramOver.single_rayInjective o
  solution := DiagramOver.PrincipalProblemSolution.ofNoEdges _ rfl
  port := PresentedDiagram.singleFreePorts S o
  permutation := VariablePermutation.identity
  value k := by
    let D := presentedDiagramOver (PresentedDiagram.single S o)
    let q := (PresentedDiagram.singleFreePorts S o).forward k
    have hray : D.freeRayTerm q = ScopedTerm.fromTerm q.val.vertex ((Φ.starAt o).2 k) :=
      DiagramOver.freeRayTerm_witness (δ := D) ⟨q.val, Φ.rayAt o k, rfl, q.property⟩
    show Term.rename id ((Φ.starAt o).2 k) = ScopedTerm.toSource (ScopeCode.forFin _)
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges D rfl).actualisation q)
    refine Eq.trans ?_ (congrArg (ScopedTerm.toSource (ScopeCode.forFin _))
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation D rfl q).trans hray)).symm
    refine Eq.trans ?_ (ScopedTerm.toSource_fromTerm _ _ _).symm
    exact congrArg (fun f => Term.rename f _) (funext fun x => by show x = 1 * x + 0; omega)

end StarBlock

/-! ## Port maps for a larger selection -/

namespace PresentedDiagram.PortMap

variable {R R' : RawConstellation σ} {S S' S'' : Bool → Nat → Prop} {δ : PresentedDiagram R S}

/-- **A port map for a larger selection**: the same labels, and each edge for the larger
selection (`DependencyEdge.mono`), with the same rays. -/
def mono (m : δ.PortMap R' S') (h : ∀ p f, S' p f → S'' p f) : δ.PortMap R' S'' where
  map :=
    { vertex := m.map.vertex
      vertexDefined := m.map.vertexDefined
      edge := fun e => (m.map.edge e).mono h
      preservesSource := m.map.preservesSource
      preservesTarget := m.map.preservesTarget }
  shape := m.shape
  left_index := m.left_index
  right_index := m.right_index

end PresentedDiagram.PortMap

/-! ## Presentations of classes -/

namespace EnrichedClass

variable {X : EnrichedObject σ} {B : Bool → Nat → Prop} (κ : EnrichedClass X B)

/-- **A diagram in a class is ray-injective**, as the class is. -/
theorem rayInjective_of_class {δ : DiagramOver (quotientOfRaw X.values) B}
    (h : sourceDiagramOf δ = κ.val.val) : DiagramRayInjective δ := by
  have hr := κ.val.property
  rw [← h] at hr
  exact hr

/-- **And saturated relative to the obligations.** -/
theorem saturatedAt_of_class {δ : DiagramOver (quotientOfRaw X.values) B}
    (h : sourceDiagramOf δ = κ.val.val) : X.SaturatedAt B δ := by
  have hs := κ.property.1
  rw [← h] at hs
  exact (X.saturated_sourceDiagramOf B δ).mp hs

/-- **And correct.** -/
theorem correct_of_class {δ : DiagramOver (quotientOfRaw X.values) B}
    (h : sourceDiagramOf δ = κ.val.val) : δ.correct2022 := by
  have hc := κ.property.2
  rw [← h] at hc
  exact hc

end EnrichedClass

/-! ## The blocks of the expansion -/

namespace HidingExpansion

section Copies

variable (X W : EnrichedObject σ) {A B : Bool → Nat → Prop} (hAB : ∀ p f, A p f → B p f)
  {κ : EnrichedClass X A}

/-- **A presentation of a class of `X` for `A`, moved** onto the even indices of `X ⊎ W` and to
`B`: presented on the values of `X` (`DiagramOver.onRaw`), relabelled from `i` to `2i`
(`PresentedDiagram.relabelMap`), each edge for `B` (`PresentedDiagram.PortMap.mono`). The same
graph, rays and positions. -/
noncomputable def copyMap (P : κ.Presentation) : P.diagram.onRaw.PortMap (X.union W).values B :=
  (P.diagram.onRaw.relabelMap (fun i => 2 * i)
    fun _ => X.values.disjointUnion_even W.values _).mono hAB

/-- **The copy of a presentation, a block for its residual**: the moved presentation
(`copyMap`), with the presentation's principal solution transported onto the values of `X`
(`DiagramOver.PrincipalProblemSolution.transport`), and the residual's positions at the free
ports in `freePortOrder`. Its output there is the residual's value itself
(`DiagramOver.PrincipalProblemSolution.transport_actualisation`), so the permutation is the
identity. -/
noncomputable def copyBlock (P : κ.Presentation) :
    StarBlock (X.union W).values B P.residual.values where
  diagram := (copyMap X W hAB P).diagram
  rayInjective := (copyMap X W hAB P).rayInjective_iff.mpr
    (P.diagram.transport_rayInjective (P.diagram.represent rfl)
      (κ.rayInjective_of_class P.represents))
  solution := (copyMap X W hAB P).principalProblemSolution (fun _ _ => Iff.rfl)
    (P.solution.transport (P.diagram.represent rfl))
  port := P.diagram.freePortOrder.trans ((P.diagram.transportFreePortBijection
    (P.diagram.represent rfl)).trans (copyMap X W hAB P).freePortBijection.symm)
  permutation := VariablePermutation.identity
  value k := by
    let m := copyMap X W hAB P
    let q := (P.diagram.transportFreePortBijection (P.diagram.represent rfl)).forward
      (P.diagram.freePortOrder.forward k)
    have hq : (presentedDiagramOver m.diagram).freeRayTerm (m.freePortBijection.backward q) =
        (presentedDiagramOver P.diagram.onRaw).freeRayTerm q :=
      m.freeRayTerm q.val q.property (m.freePortBijection.backward q).property
        fun r hr => ⟨r.relabel (X.values.disjointUnion_even W.values _), hr, rfl⟩
    refine (Term.rename_id _).trans ?_
    show (P.solution.actualisation (P.diagram.freePortOrder.forward k)).toSource _ =
      (ScopedTerm.subst (P.solution.transport (P.diagram.represent rfl)).substitution
        ((presentedDiagramOver m.diagram).freeRayTerm (m.freePortBijection.backward q))).toSource _
    rw [hq]
    exact congrArg (ScopedTerm.toSource _)
      (DiagramOver.PrincipalProblemSolution.transport_actualisation (P.diagram.represent rfl)
        P.solution (P.diagram.freePortOrder.forward k)).symm

end Copies

section Blocks

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}

/-- **The class at an even index of `Hide_A(X) ⊎ W`**: the class whose code is half the index
(`EnrichedObject.hideOccurrences`). -/
noncomputable def hiddenClass (o : ((X.hide hMGU A).union W).values.Occurrence)
    (h : o.val % 2 = 0) : EnrichedClass X A :=
  (X.hideOccurrences hMGU A).forward ⟨o.val / 2, by
    have ho := o.property
    rwa [show ((X.hide hMGU A).union W).values o.val = (X.hide hMGU A).values (o.val / 2) from
      RawConstellation.disjointUnion_of_even _ _ h] at ho⟩

/-- Its code is half the index (`EnrichedObject.hideOccurrences_natCode`). -/
theorem two_mul_hiddenClass_natCode (o : ((X.hide hMGU A).union W).values.Occurrence)
    (h : o.val % 2 = 0) : 2 * (hiddenClass X W hMGU o h).val.val.natCode = o.val := by
  rw [show (hiddenClass X W hMGU o h).val.val.natCode = o.val / 2 from
    X.hideOccurrences_natCode hMGU A _]
  omega

/-- **The star there is the class's residual** (`EnrichedObject.union_hide_values_natCode`). -/
theorem starAt_even (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 0) :
    ((X.hide hMGU A).union W).values.starAt o =
      ((hiddenClass X W hMGU o h).chosenPresentation hMGU).residual.values := by
  have hv : ((X.hide hMGU A).union W).values o.val =
      some ((hiddenClass X W hMGU o h).chosenPresentation hMGU).residual.values := by
    rw [← two_mul_hiddenClass_natCode X W hMGU o h]
    exact X.union_hide_values_natCode hMGU W _
  exact Option.get_of_eq_some _ hv

/-- **The occurrence of `X ⊎ W` at an odd index of `Hide_A(X) ⊎ W`**: the same index, at the same
star of `W`. -/
def contextOcc (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 1) :
    (X.union W).values.Occurrence :=
  ⟨o.val, by
    have ho := o.property
    rwa [show ((X.hide hMGU A).union W).values o.val = (X.union W).values o.val from
      ((X.hide hMGU A).values.disjointUnion_of_odd W.values h).trans
        (X.values.disjointUnion_of_odd W.values h).symm] at ho⟩

/-- **The star there is `W`'s**, in both unions. -/
theorem starAt_odd (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 1) :
    ((X.hide hMGU A).union W).values.starAt o = (X.union W).values.starAt (contextOcc X W hMGU o h) :=
  Option.some.inj ((Option.some_get o.property).trans
    ((((X.hide hMGU A).values.disjointUnion_of_odd W.values h).trans
      (X.values.disjointUnion_of_odd W.values h).symm).trans (Option.some_get _).symm))

variable (hAB : ∀ p f, A p f → B p f)

/-- **The blocks of the expansion** (Lemma 2.4): at the residual of a class `κ`, at index
`2·natCode κ`, the copy of `κ`'s chosen presentation (`copyBlock`); at a star of `W`, at an odd
index, the one-vertex block of that star (`StarBlock.single`). -/
noncomputable def block (o : ((X.hide hMGU A).union W).values.Occurrence) :
    StarBlock (X.union W).values B (((X.hide hMGU A).union W).values.starAt o) :=
  if h : o.val % 2 = 0 then
    (copyBlock X W hAB ((hiddenClass X W hMGU o h).chosenPresentation hMGU)).cast
      (starAt_even X W hMGU o h)
  else
    (StarBlock.single B (contextOcc X W hMGU o (by omega))).cast
      (starAt_odd X W hMGU o (by omega))

/-- **The expansion** `exp(δ′)` of a ray-injective diagram `δ′` over `Hide_A(X) ⊎ W` for `B`
(Lemma 2.4): `δ′` expanded along the blocks (`BlockExpansion.expanded`), a diagram over `X ⊎ W`
for `B`. -/
noncomputable def expansion (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)) : PresentedDiagram (X.union W).values B :=
  BlockExpansion.expanded (block X W hMGU hAB) δ hi

end Blocks

/-! ## The targets -/

/-- **Target, the blocks attach at the residual's positions** (Lemma 2.4: a copy of `δ_κ` replaces
the vertex at the residual of `κ`, attached at its free ports in the residual's order). Every block
has the identity permutation, and its output at the free port of each position is the star's ray
there: at a residual, the residual's value, the chosen presentation's own output (M2's
`unionHideRay_value`). The label of `X ⊎ W` at that free port is the label of `Hide_A(X) ⊎ W` at
the position: at a residual, the label of `X` at the representative's free port (M2's
`unionHideRay_label`); at a star of `W`, the label of `W`. -/
def BlocksAttach : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (o : ((X.hide hMGU A).union W).values.Occurrence),
    (block X W hMGU hAB o).permutation = VariablePermutation.identity ∧
      (∀ k, ((block X W hMGU hAB o).solution.actualisation
          ((block X W hMGU hAB o).port.forward k)).toSource (ScopeCode.forFin _) =
        (((X.hide hMGU A).union W).values.starAt o).2 k) ∧
      ∀ k, (X.union W).label ((block X W hMGU hAB o).diagram.presentation.map.vertex
          ((block X W hMGU hAB o).port.forward k).val.vertex)
          ((block X W hMGU hAB o).port.forward k).val.position =
        ((X.hide hMGU A).union W).label o.val k.val

/-- **Target, the copies at the residuals** (Lemma 2.4's "inserted copies" of `δ_κ`). At index
`2·natCode κ`, the block is `κ`'s chosen presentation, moved onto the even indices of `X ⊎ W` and
from `A` to `B` (`copyMap`), and its free port for the position of a ray is where M2's
`unionHideRay` reads that ray from the presentation: the same vertex and position. -/
def CopiesAtResiduals : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (o : ((X.hide hMGU A).union W).values.Occurrence) (κ : EnrichedClass X A),
    o.val = 2 * κ.val.val.natCode →
      (block X W hMGU hAB o).diagram = (copyMap X W hAB (κ.chosenPresentation hMGU)).diagram ∧
        ∀ (r : IndexedRay ((X.hide hMGU A).union W).values (2 * κ.val.val.natCode))
          (k : Fin (((X.hide hMGU A).union W).values.starAt o).1), k.val = r.index.val →
          ((block X W hMGU hAB o).port.forward k).val.vertex.val =
              ((X.unionHideRay hMGU W κ).forward r).val.vertex.val ∧
            ((block X W hMGU hAB o).port.forward k).val.position =
              ((X.unionHideRay hMGU W κ).forward r).val.position

/-- **Target, the single vertices at the context** (Lemma 2.4: "the single vertices at stars of
`W`"). At an odd index, the block is the one-vertex diagram on the star of `W` there, at the same
index of `X ⊎ W`. -/
def SinglesAtContext : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (o : ((X.hide hMGU A).union W).values.Occurrence) (h : o.val % 2 = 1),
    (block X W hMGU hAB o).diagram = PresentedDiagram.single B (contextOcc X W hMGU o h)

/-- **Target, the expansion is a correct diagram** (Lemma 2.4: "Its expansion is correct, with the
same residual, by Fact F2"): `exp(δ′)` is a ray-injective diagram over `X ⊎ W` for `B`, correct
when `δ′` is. -/
def ExpansionCorrect : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)),
    DiagramRayInjective (presentedDiagramOver (expansion X W hMGU hAB δ hi)) ∧
      ((presentedDiagramOver δ).correct2022 →
        (presentedDiagramOver (expansion X W hMGU hAB δ hi)).correct2022)

/-- **Target, the free ports and their labels** (Lemma 2.4: `exp(δ′)` "has the same free ports
with the same labels, since every internal port of a copy of `δ_κ` is used"). Along the bijection
of the free ports (`BlockExpansion.freePorts`), the label of `X ⊎ W` at a free port of `exp(δ′)` is
the label of `Hide_A(X) ⊎ W` at the free port of `δ′`. -/
def ExpansionFreePortLabels : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (p : {p // FreePort (presentedDiagramOver δ) p}),
    (X.union W).portLabel (presentedDiagramOver (expansion X W hMGU hAB δ hi))
        ((BlockExpansion.freePorts (block X W hMGU hAB) δ hi).forward p).val =
      ((X.hide hMGU A).union W).portLabel (presentedDiagramOver δ) p.val

/-- **Target, saturation** (Lemma 2.4: "The obligations are equal, so `exp(δ′)` is saturated").
When `δ′` is saturated for `B` relative to `O(Hide_A(X) ⊎ W)`, `exp(δ′)` is saturated for `B`
relative to `O(X ⊎ W)`, in the enriched sense: labels at free ports against obligations. -/
def ExpansionSaturated : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)),
    ((X.hide hMGU A).union W).SaturatedAt B (presentedDiagramOver δ) →
      (X.union W).SaturatedAt B (presentedDiagramOver (expansion X W hMGU hAB δ hi))

/-- **Target, the residual** (Lemma 2.4: "with the same residual"). For any principal solutions,
the labelled residual of `exp(δ′)` is isomorphic to that of `δ′`, labels read in `X ⊎ W` and in
`Hide_A(X) ⊎ W`; so their values, the entries, are one star up to α and reindexing. -/
def ExpansionResidual : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (u : (presentedDiagramOver δ).PrincipalProblemSolution)
    (v : (presentedDiagramOver (expansion X W hMGU hAB δ hi)).PrincipalProblemSolution),
    ((presentedDiagramOver (expansion X W hMGU hAB δ hi)).labelledResidual
        (X.union W).label v).Iso
      ((presentedDiagramOver δ).labelledResidual ((X.hide hMGU A).union W).label u) ∧
    (Quotient.mk _ ((presentedDiagramOver (expansion X W hMGU hAB δ hi)).labelledResidual
        (X.union W).label v).values : UnorderedAlphaStar σ) =
      Quotient.mk _ ((presentedDiagramOver δ).labelledResidual
        ((X.hide hMGU A).union W).label u).values

/-- **Target, the map on classes** (Lemma 2.4: "An isomorphism of diagrams over `Hide_A(X) ⊎ W`
preserves the indices of stars, so it extends by the identity on the copies, and `exp` is well
defined on classes"; and part 1's "preserves entries and labelled entries"). A map
`Cl_B(Hide_A(X) ⊎ W) → Cl_B(X ⊎ W)` that sends a class to the class of the expansion of any of its
diagrams presented on the values, and keeps entries and labelled entries in both directions, as
`HidingExpansionSurjective` asks of its map. That it is onto is M5's. -/
def ExpansionClassMap : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f),
    ∃ f : EnrichedClass ((X.hide hMGU A).union W) B → EnrichedClass (X.union W) B,
      (∀ κ (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
          (hi : DiagramRayInjective (presentedDiagramOver δ)),
          sourceDiagramOf (presentedDiagramOver δ) = κ.val.val →
            sourceDiagramOf (presentedDiagramOver (expansion X W hMGU hAB δ hi)) = (f κ).val.val) ∧
        (∀ κ s, (f κ).HasEntry s ↔ κ.HasEntry s) ∧
        ∀ κ s, (f κ).HasLabelledEntry s ↔ κ.HasLabelledEntry s

/-- **Target, the `A`-edges of the expansion** (Lemma 2.4: "Moreover `δ′` has no `A`-edge"). An
edge of `exp(δ′)` is dual for `A`, on the values, exactly when it is an edge of a block, that is,
of an inserted copy of a chosen presentation: the links, the edges of `δ′` moved to the copies'
free ports, are not. For `X` with objective values meeting (W1), and `W` avoiding `A`. -/
def ExpansionAEdges : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)),
    X.values.Objective → X.WellLabelled → W.Avoids A →
      ∀ e, (presentedDiagramOver (expansion X W hMGU hAB δ hi)).PartEdge A e ↔
        ∃ v f, e = (BlockExpansion.gluing (block X W hMGU hAB) δ hi).embedEdge v f

/-- **Target, the `A`-components of the expansion** (Lemma 2.4: "So the `A`-components of
`exp(δ′)` are the inserted copies and the single vertices at stars of `W`"). Two vertices of
`exp(δ′)` are in one `A`-component (`DiagramOver.partOf`) exactly when they lie in one block
(`Gluing.vertexPart`). For `X` with objective values meeting (W1), and `W` avoiding `A`. -/
def ExpansionAComponents : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f)
    (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)),
    X.values.Objective → X.WellLabelled → W.Avoids A →
      ∀ u w, (presentedDiagramOver (expansion X W hMGU hAB δ hi)).partOf A u =
          (presentedDiagramOver (expansion X W hMGU hAB δ hi)).partOf A w ↔
        (BlockExpansion.gluing (block X W hMGU hAB) δ hi).vertexPart u =
          (BlockExpansion.gluing (block X W hMGU hAB) δ hi).vertexPart w

end HidingExpansion

end TranscendentalSyntax.SourceStellar
