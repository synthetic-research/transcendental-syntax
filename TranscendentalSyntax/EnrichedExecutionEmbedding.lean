import TranscendentalSyntax.EnrichedExecutionLabels

/-!
# Enriched execution: the embedding of constellations (Prop `embedding`)

The paper's Prop `embedding` says that for every constellation `Φ` and selection `B`,
`Ex_B(ι(Φ))` and `Ex_B(Φ)` have the same diagrams, classes and residual values, that the labels
of the residuals are their templates, and, since `ι(Φ ⊎ Φ′) = ι(Φ) ⊎ ι(Φ′)`, that
`Ex(ι(Ψ) ⊎ ι(T)) = Ex(Ψ ⊎ T)`. This module states it, on the paper's reading of
`EnrichedExecutionLabels` and on HAP's representation R2 of `EnrichedExecution`.

- **Diagrams.** The label constellation of `ι(Φ)` is `Φ`
  (`EnrichedObject.EmbedLabelConstellation`), so a diagram over `ι(Φ)` is one over `Φ` with the
  same raw presentation and diagram (`DiagramOver.retarget`), with the library's correctness and
  saturation (`EnrichedObject.EmbedDiagrams`).
- **Saturation.** The enriched saturation of `ι(Φ)` is the library's
  (`EnrichedObject.EmbedSaturation`).
- **Classes and entries.** The classes of `ι(Φ)` are the library's, with the same entries, on
  both readings (`EnrichedObject.EmbedClasses`, `EnrichedObject.EmbedLabelClasses`,
  `EnrichedObject.EmbedEntries`), and the labels of the residuals are their templates
  (`EnrichedObject.EmbedResidualLabels`).
- **Unions.** `ι(Φ ⊎ Φ′) = ι(Φ) ⊎ ι(Φ′)` (`EnrichedObject.EmbedUnion`), so the execution of the
  union of two embeddings is the library's execution of the union
  (`EnrichedObject.EmbedUnionExecution`).

**Not claimed.** The targets are statements here.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the targets are original (#58 records
7527128604 and 7540076431).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- **A diagram over an equal constellation**: the same raw presentation and the same diagram. -/
def DiagramOver.retarget {Ψ Ψ' : Constellation σ} {A : Bool → Nat → Prop} (h : Ψ = Ψ')
    (δ : DiagramOver Ψ A) : DiagramOver Ψ' A where
  raw := δ.raw
  identifies := δ.identifies.trans h
  diagram := δ.diagram

namespace EnrichedObject

/-- **Target: the label constellation of `ι(Φ)` is `Φ`.** -/
def EmbedLabelConstellation : Prop :=
  ∀ Φ : RawConstellation σ, (embed Φ).labelConstellation = Φ

/-- **Target: the paper's diagrams over `ι(Φ)` are the library's diagrams over `Φ`**, with the
same raw presentation and diagram (`DiagramOver.retarget`), and with the library's correctness
and saturation. -/
def EmbedDiagrams : Prop :=
  ∀ (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (h : quotientOfRaw (embed Φ).labelConstellation = quotientOfRaw Φ)
    (δ : (embed Φ).LabelDiagram B),
    ((embed Φ).LabelCorrectAt δ ↔ (δ.retarget h).correct2022) ∧
      ∀ hi : DiagramRayInjective (δ.retarget h),
        ((embed Φ).LabelSaturatedAt B δ ↔
          RayInjectiveSaturated (⟨sourceDiagramOf (δ.retarget h), hi⟩ :
            RayInjectiveDiagram (quotientOfRaw Φ) B))

/-- **Target: the enriched saturation of `ι(Φ)` is the library's.** -/
def EmbedSaturation : Prop :=
  ∀ (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (δ : DiagramOver (quotientOfRaw Φ) B)
    (hi : DiagramRayInjective δ),
    (embed Φ).SaturatedAt B δ ↔
      RayInjectiveSaturated (⟨sourceDiagramOf δ, hi⟩ : RayInjectiveDiagram (quotientOfRaw Φ) B)

/-- **Target: the classes of `ι(Φ)` are the library's, with the same entries**: the same
underlying class, and a class has an entry exactly when a presentation of the library's class has
it as output star, which is the library's entry at the class. -/
def EmbedClasses : Prop :=
  ∀ (Φ : RawConstellation σ) (B : Bool → Nat → Prop),
    ∃ F : IndexBijection (EnrichedClass (embed Φ) B)
        (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B),
      ∀ κ : EnrichedClass (embed Φ) B, (F.forward κ).val = κ.val ∧
        (∀ s, κ.HasEntry s ↔ ∃ P : (F.forward κ).Presentation, P.outputStar = s) ∧
        ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) s,
          κ.HasEntry s ↔ rayInjectiveExecution hMGU (F.forward κ) = s

/-- **Target: the paper's classes of `ι(Φ)` are the library's, with the same entries**: a class
and its image have the same representatives, up to `DiagramOver.retarget`. -/
def EmbedLabelClasses : Prop :=
  ∀ (Φ : RawConstellation σ) (B : Bool → Nat → Prop),
    ∃ F : IndexBijection (LabelClass (embed Φ) B)
        (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B),
      ∀ c : LabelClass (embed Φ) B,
        (∀ s, c.HasEntry s ↔ ∃ P : (F.forward c).Presentation, P.outputStar = s) ∧
        ∀ (h : quotientOfRaw (embed Φ).labelConstellation = quotientOfRaw Φ)
          (δ : (embed Φ).LabelDiagram B),
          sourceDiagramOf δ = c.val.val ↔ sourceDiagramOf (δ.retarget h) = (F.forward c).val.val

/-- **Target: `ι(Φ)` and `Φ` have the same set of entries**, on both readings. -/
def EmbedEntries : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (s : UnorderedAlphaStar σ),
    ((embed Φ).Entries B s ↔ rayInjectiveExecutionEntries hMGU Φ B s) ∧
      ((embed Φ).LabelEntries B s ↔ rayInjectiveExecutionEntries hMGU Φ B s)

/-- **Target: the labels of the residuals of `ι(Φ)` are their templates**: the label at a free
port is the ray of `Φ` there, and the residual's value an instance of it. -/
def EmbedResidualLabels : Prop :=
  ∀ (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (κ : EnrichedClass (embed Φ) B)
    (P : κ.Presentation) (k : Fin P.residual.size),
    ∃ r : IndexedRay Φ
        (P.diagram.diagram.presentation.map.vertex (P.diagram.freePortOrder.forward k).val.vertex),
      r.index.val = (P.diagram.freePortOrder.forward k).val.position ∧
        P.residual.label k = r.value ∧ ∃ μ : Nat → Term σ, Term.subst μ r.value = P.residual.value k

/-- **Target: `ι(Φ ⊎ Φ′) = ι(Φ) ⊎ ι(Φ′)`.** -/
def EmbedUnion : Prop :=
  ∀ Φ Φ' : RawConstellation σ, embed (Φ.disjointUnion Φ') = (embed Φ).union (embed Φ')

/-- **Target: `Ex(ι(Ψ) ⊎ ι(T)) = Ex(Ψ ⊎ T)`**: the classes of the union of two embeddings are
the library's classes over the union, with the same entries, on both readings, and the sets of
entries agree. -/
def EmbedUnionExecution : Prop :=
  ∀ (Ψ T : RawConstellation σ) (B : Bool → Nat → Prop),
    (∃ F : IndexBijection (EnrichedClass ((embed Ψ).union (embed T)) B)
        (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ.disjointUnion T)) B),
      ∀ κ s, κ.HasEntry s ↔ ∃ P : (F.forward κ).Presentation, P.outputStar = s) ∧
    (∃ F : IndexBijection (LabelClass ((embed Ψ).union (embed T)) B)
        (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ.disjointUnion T)) B),
      ∀ c s, c.HasEntry s ↔ ∃ P : (F.forward c).Presentation, P.outputStar = s) ∧
    ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) s,
      (((embed Ψ).union (embed T)).Entries B s ↔
          rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion T) B s) ∧
        (((embed Ψ).union (embed T)).LabelEntries B s ↔
          rayInjectiveExecutionEntries hMGU (Ψ.disjointUnion T) B s)

end EnrichedObject

end TranscendentalSyntax.SourceStellar
