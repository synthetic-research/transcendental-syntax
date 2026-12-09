import TranscendentalSyntax.EnrichedExecutionContraction
import TranscendentalSyntax.EnrichedExecutionExpansion

/-!
# Enriched execution: the round trip and HA(1) (M5 of hiding adequacy)

The end of part 1 of the paper's proof of hiding adequacy (Theorem `thm:HA`), on HAP's
representation R2 of `EnrichedExecution`: the expansion of the contraction of a diagram is
isomorphic to it, so the expansion on classes (`HidingExpansion.expansionClass`) is onto, and HA(1)
holds for that map.

This first version states the targets; the proofs follow.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Larger selections -/

namespace PresentedDiagram

variable {R : RawConstellation σ} {S₀ S₁ : Bool → Nat → Prop}

/-- **The port map of a diagram to a larger selection**: the same labels, and each edge for the
larger selection (`DependencyEdge.mono`), with the same rays. -/
def monoMap (δ : PresentedDiagram R S₀) (h : ∀ p f, S₀ p f → S₁ p f) : δ.PortMap R S₁ where
  map :=
    { vertex := δ.presentation.map.vertex
      vertexDefined := δ.presentation.map.vertexDefined
      edge := fun e => (δ.presentation.map.edge e).mono h
      preservesSource := δ.presentation.map.preservesSource
      preservesTarget := δ.presentation.map.preservesTarget }
  shape _ := rfl
  left_index _ := rfl
  right_index _ := rfl

/-- **A diagram for `S₀` is one for any larger selection `S₁`** (`monoMap`): the same graph,
labels and rays. -/
def mono (δ : PresentedDiagram R S₀) (h : ∀ p f, S₀ p f → S₁ p f) : PresentedDiagram R S₁ :=
  (δ.monoMap h).diagram

end PresentedDiagram

namespace Gluing

variable {Φ : RawConstellation σ} {S₀ S₁ S : Bool → Nat → Prop}

/-- **A gluing whose parts are for `S₀` is one whose parts are for any `S₁` between `S₀` and
`S`**: the parts moved to `S₁` (`PresentedDiagram.mono`), and the same links, with the same proofs
that the skeleton is connected and that the ends of the links are free and distinct, since the
parts keep their graphs, labels and rays. -/
def widen (G : Gluing Φ S₀ S) (h01 : ∀ p f, S₀ p f → S₁ p f) (h1S : ∀ p f, S₁ p f → S p f) :
    Gluing Φ S₁ S where
  mono := h1S
  parts := G.parts
  part i := (G.part i).mono h01
  links := G.links
  linkSource := G.linkSource
  linkTarget := G.linkTarget
  sourceVertex := G.sourceVertex
  targetVertex := G.targetVertex
  link := G.link
  link_source := G.link_source
  link_target := G.link_target
  skeleton_connected := G.skeleton_connected
  ends_free := G.ends_free
  ends_distinct := G.ends_distinct

end Gluing

/-! ## The class of the contraction -/

namespace HidingRoundTrip

variable {X W : EnrichedObject σ} {A B : Bool → Nat → Prop}
  {δ : PresentedDiagram (X.union W).values B}

/-- **The class of `con(δ)`** (`HidingContraction.con`), a ray-injective
(`HidingContraction.con_rayInjective`), saturated (`HidingContraction.con_saturated`) and correct
(`HidingContraction.con_correct`) diagram over `Hide_A(X) ⊎ W` for `B`: the class that
`HidingContraction.contractionClasses` builds. -/
noncomputable def conClass (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (H : HidingContraction.ComponentHypotheses X W A B δ) (hWobj : W.values.Objective) :
    EnrichedClass ((X.hide hMGU A).union W) B :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (HidingContraction.con hMGU H hWobj)),
      HidingContraction.con_rayInjective hMGU H hWobj⟩,
    HidingContraction.con_saturated hMGU H hWobj, HidingContraction.con_correct hMGU H hWobj⟩

end HidingRoundTrip

/-! ## The targets -/

namespace HidingRoundTrip

/-- **Target, the widening.** A gluing whose parts are for `S₀` is one whose parts are for any `S₁`
between `S₀` and `S` (`Gluing.widen`): its parts are the parts moved to `S₁`
(`PresentedDiagram.mono`), its links end where they did, and it glues to the same diagram. No step
of the paper's proof, which compares diagrams, not the selections of their parts: the bridge that
lets the `A`-decomposition of `δ`, with its parts for `A`, be compared with the expansion's gluing,
whose parts are for `B`. -/
def GluingWidening : Prop :=
  ∀ (Φ : RawConstellation σ) (S₀ S₁ S : Bool → Nat → Prop) (G : Gluing Φ S₀ S)
    (h01 : ∀ p f, S₀ p f → S₁ p f) (h1S : ∀ p f, S₁ p f → S p f),
    (G.widen h01 h1S).glued = G.glued ∧
      (∀ i, (G.widen h01 h1S).part i = (G.part i).mono h01) ∧
      ∀ j b, (G.widen h01 h1S).linkEnd j b = G.linkEnd j b

/-- **Target, the expansion of the contraction and the decomposition are isomorphic gluings** (the
Expansion's "`exp(con(δ)) ≅ δ` through the inverses of the `φ_β`", part by part and link by link).
For a ray-injective, correct diagram `δ` over `X ⊎ W` for `B`, saturated against `O(X ⊎ W)`, under
Lemma 2.2's hypotheses (`HidingContraction.ComponentHypotheses`), and with the values of `W`
objective: the expansion of `con(δ)` (`BlockExpansion.gluing` along `HidingExpansion.block`) and
the `A`-decomposition of `δ` widened to `B` (`Gluing.widen`) are isomorphic gluings, by the identity
on the parts (`con(δ)` has a vertex per `A`-component) and on the links (it has an edge per
link). -/
def ContractionGluingIsomorphism : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B)
    (H : HidingContraction.ComponentHypotheses X W A B δ) (hWobj : W.values.Objective),
    ∃ I : GluingIsomorphism
        (BlockExpansion.gluing (HidingExpansion.block X W hMGU H.subset)
          (HidingContraction.con hMGU H hWobj) (HidingContraction.con_rayInjective hMGU H hWobj))
        (((HidingContraction.hidingParts A δ).decompose H.subset H.rayInjective).widen H.subset
          fun _ _ h => h),
      (∀ k, (I.part.forward k).val = k.val) ∧ ∀ j, (I.link.forward j).val = j.val

/-- **Target, the round trip on diagrams** (the Expansion's "`exp(con(δ)) ≅ δ`"): under the
hypotheses of `ContractionGluingIsomorphism`, the expansion of `con(δ)` is isomorphic to `δ`. -/
def ExpansionContraction : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B)
    (H : HidingContraction.ComponentHypotheses X W A B δ) (hWobj : W.values.Objective),
    Nonempty (DiagramOverIsomorphism
      (presentedDiagramOver (HidingExpansion.expansion X W hMGU H.subset
        (HidingContraction.con hMGU H hWobj) (HidingContraction.con_rayInjective hMGU H hWobj)))
      (presentedDiagramOver δ))

/-- **Target, the round trip on classes** (part 1's "every class in `U` contracts to a class in `S`
whose expansion is isomorphic to it", per representative, as T1's `StagedRoundTrip`): under the
hypotheses of `ContractionGluingIsomorphism`, the expansion on classes
(`HidingExpansion.expansionClass`) sends the class of `con(δ)` (`conClass`) back to the class `d`
that `δ` presents. -/
def RoundTrip : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B)
    (H : HidingContraction.ComponentHypotheses X W A B δ) (hWobj : W.values.Objective)
    (d : EnrichedClass (X.union W) B),
    sourceDiagramOf (presentedDiagramOver δ) = d.val.val →
      HidingExpansion.expansionClass X W hMGU H.subset (conClass hMGU H hWobj) = d

/-- **Target, the expansion on classes is onto** (part 1's "and it is onto"; the Expansion's "It is
onto, since `exp(con(δ)) ≅ δ`"): for `X` with objective values meeting (W1), `A` closed under `op`
and contained in `B`, and `W` avoiding `A` with objective values, every class of `U = Cl_B(X ⊎ W)`
is the expansion of a class of `S = Cl_B(Hide_A(X) ⊎ W)`. -/
def ExpansionClassOnto : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f),
    X.values.Objective → X.WellLabelled → OpClosed A → W.Avoids A → W.values.Objective →
      Function.Surjective (HidingExpansion.expansionClass X W hMGU hAB)

end HidingRoundTrip

/-- **HA(1), named** (target): under HA's hypotheses, the expansion on classes,
`HidingExpansion.expansionClass`, keeps entries and labelled entries in both directions and is onto:
"Expansion induces a map `exp : S → U` that preserves entries and labelled entries, and it is onto"
(Theorem `thm:HA`(1)). The existential `HidingExpansionSurjective` asks for some such map. -/
def HidingExpansionClassSurjective : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop} (hyp : HidingHypotheses X W A B),
    (∀ κ s, (HidingExpansion.expansionClass X W hMGU hyp.subset κ).HasEntry s ↔ κ.HasEntry s) ∧
      (∀ κ s, (HidingExpansion.expansionClass X W hMGU hyp.subset κ).HasLabelledEntry s ↔
        κ.HasLabelledEntry s) ∧
      Function.Surjective (HidingExpansion.expansionClass X W hMGU hyp.subset)

/-! ## The widening -/

/-- **Presented diagrams with the same graph and maps are equal**: the same counts, and at each
index the same source, target, label and edge (the proofs of connectedness and of simple ray links
are irrelevant). -/
theorem PresentedDiagram.ext {R : RawConstellation σ} {S : Bool → Nat → Prop}
    {δ ε : PresentedDiagram R S}
    (hv : δ.presentation.graph.vertexCount = ε.presentation.graph.vertexCount)
    (he : δ.presentation.graph.edgeCount = ε.presentation.graph.edgeCount)
    (hsource : ∀ e, (δ.presentation.graph.source e).val =
      (ε.presentation.graph.source (Fin.cast he e)).val)
    (htarget : ∀ e, (δ.presentation.graph.target e).val =
      (ε.presentation.graph.target (Fin.cast he e)).val)
    (hlabel : ∀ v, δ.presentation.map.vertex v = ε.presentation.map.vertex (Fin.cast hv v))
    (hedge : ∀ e, δ.presentation.map.edge e = ε.presentation.map.edge (Fin.cast he e)) :
    δ = ε := by
  obtain ⟨⟨⟨vc, ec, s, t⟩, ⟨l, ld, d, ds, dt⟩⟩, c, r⟩ := δ
  obtain ⟨⟨⟨vc', ec', s', t'⟩, ⟨l', ld', d', ds', dt'⟩⟩, c', r'⟩ := ε
  dsimp only at hv he
  subst hv he
  have hs : s = s' := funext fun e => Fin.ext (hsource e)
  have ht : t = t' := funext fun e => Fin.ext (htarget e)
  have hl : l = l' := funext hlabel
  have hd : d = d' := funext hedge
  subst hs ht hl hd
  rfl

namespace Gluing

variable {Φ : RawConstellation σ} {S₀ S₁ S : Bool → Nat → Prop} (G : Gluing Φ S₀ S)
  (h01 : ∀ p f, S₀ p f → S₁ p f) (h1S : ∀ p f, S₁ p f → S p f)

/-- **The widened gluing glues to the same diagram.** The parts keep their graphs, labels and
rays, and an edge of a part moved to `S₁` and then to `S` is the edge moved to `S`, as
`DependencyEdge.mono` changes only the proof of duality. The equation is not `rfl`: the glued
graph's sources, targets and edges match on whether an edge is a part's or a link, and the two
matches are only equal case by case (`PresentedDiagram.ext`). -/
theorem widen_glued : (G.widen h01 h1S).glued = G.glued := by
  have hsource : ∀ x : G.Edge, (G.widen h01 h1S).edgeSource x = G.edgeSource x := by
    rintro (⟨i, f⟩ | j) <;> rfl
  have htarget : ∀ x : G.Edge, (G.widen h01 h1S).edgeTarget x = G.edgeTarget x := by
    rintro (⟨i, f⟩ | j) <;> rfl
  have hedge : ∀ x : G.Edge, (G.widen h01 h1S).edgeLink x = G.edgeLink x := by
    rintro (⟨i, f⟩ | j) <;> rfl
  exact PresentedDiagram.ext rfl rfl
    (fun e => congrArg (fun x => (G.vertexNumbering.backward x).val)
      (hsource (G.edgeNumbering.forward e)))
    (fun e => congrArg (fun x => (G.vertexNumbering.backward x).val)
      (htarget (G.edgeNumbering.forward e)))
    (fun _ => rfl) (fun e => hedge (G.edgeNumbering.forward e))

/-- The same, over a constellation that `Φ` presents. -/
theorem widen_diagramOver {Ψ : Constellation σ} (hΨ : quotientOfRaw Φ = Ψ) :
    (G.widen h01 h1S).diagramOver hΨ = G.diagramOver hΨ :=
  congrArg (fun γ => (⟨Φ, hΨ, γ⟩ : DiagramOver Ψ S)) (G.widen_glued h01 h1S)

/-- Its parts are the parts, moved to `S₁`. -/
theorem widen_part (i : Fin G.parts) : (G.widen h01 h1S).part i = (G.part i).mono h01 :=
  rfl

/-- Its links end where they did. -/
theorem widen_linkEnd (j : Fin G.links) (b : Bool) :
    (G.widen h01 h1S).linkEnd j b = G.linkEnd j b :=
  rfl

end Gluing

/-- **Isomorphic diagrams for `S₀` are isomorphic for a larger selection**, by the same bijections
(`PresentedDiagram.PortMap.isomorphism`, along `PresentedDiagram.monoMap`). -/
def DiagramOverIsomorphism.mono {R : RawConstellation σ} {S₀ S₁ : Bool → Nat → Prop}
    {δ ε : PresentedDiagram R S₀}
    (φ : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε))
    (h : ∀ p f, S₀ p f → S₁ p f) :
    DiagramOverIsomorphism (presentedDiagramOver (δ.mono h)) (presentedDiagramOver (ε.mono h)) :=
  (δ.monoMap h).isomorphism φ (ε.monoMap h) φ.starLabel

/-- **The widened decomposition glues back to the diagram**: it glues to the decomposition's
diagram (`Gluing.widen_diagramOver`), which is isomorphic to the diagram
(`DiagramOver.PartPredicate.decompose_isomorphism`). -/
noncomputable def DiagramOver.PartPredicate.widen_decompose_isomorphism {Ψ : Constellation σ}
    {S₀ S₁ S : Bool → Nat → Prop} {δ : DiagramOver Ψ S} (P : δ.PartPredicate S₀)
    (mono : ∀ p f, S₀ p f → S p f) (hi : DiagramRayInjective δ) (h01 : ∀ p f, S₀ p f → S₁ p f)
    (h1S : ∀ p f, S₁ p f → S p f) :
    DiagramOverIsomorphism (((P.decompose mono hi).widen h01 h1S).diagramOver δ.identifies) δ :=
  (DiagramOverIsomorphism.ofEq ((P.decompose mono hi).widen_diagramOver h01 h1S
    δ.identifies)).trans (P.decompose_isomorphism mono hi)

theorem HidingRoundTrip.gluingWidening : HidingRoundTrip.GluingWidening (σ := σ) :=
  fun _ _ _ _ G h01 h1S => ⟨G.widen_glued h01 h1S, G.widen_part h01 h1S, G.widen_linkEnd h01 h1S⟩

end TranscendentalSyntax.SourceStellar
