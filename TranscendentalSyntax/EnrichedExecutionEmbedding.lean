import TranscendentalSyntax.EnrichedExecutionLabels

/-!
# Enriched execution: the embedding of constellations (Prop `embedding`)

The paper's Prop `embedding` says that for every constellation `Φ` and selection `B`,
`Ex_B(ι(Φ))` and `Ex_B(Φ)` have the same diagrams, classes and residual values, that the labels
of the residuals are their templates, and, since `ι(Φ ⊎ Φ′) = ι(Φ) ⊎ ι(Φ′)`, that
`Ex(ι(Ψ) ⊎ ι(T)) = Ex(Ψ ⊎ T)`. This module proves it for every raw constellation, on the
paper's reading of `EnrichedExecutionLabels` and on HAP's representation R2 of
`EnrichedExecution`.

- **Retargeting.** A diagram over a constellation is one over any equal constellation, with the
  same raw presentation and diagram (`DiagramOver.retarget`), and corresponds to it by the
  identity (`DiagramOverCorrespondence.ofRetarget`). Classes follow (`SourceDiagram.retarget`,
  `SourceDiagram.retarget_retarget`, `SourceDiagram.rayInjective_retarget`), and so do residuals
  (`DiagramOver.labelledResidualOn_retarget`).
- **Diagrams.** The label constellation of `ι(Φ)` is `Φ`
  (`EnrichedObject.labelConstellation_embed`), so a diagram over `ι(Φ)` on the paper's reading
  is one over `Φ`, with the library's correctness and saturation (`EnrichedObject.embedDiagrams`,
  by `EnrichedObject.correspondenceKeeps`).
- **Saturation.** The enriched saturation of `ι(Φ)` is the library's
  (`EnrichedObject.embedSaturation`): the obligations of `ι(Φ)` are the rays of `Φ`, and a free
  port whose ray is dual to one of them is a linkable port, which the library's criterion
  excludes (`rayInjectiveSaturated_iff_freePort_not_linkable`).
- **Classes and entries.** The classes of `ι(Φ)` are the library's, by the identity on
  underlying classes, with the same entries (`EnrichedObject.embedClassBijection`,
  `EnrichedObject.embedClasses`); with unification, each has one entry, the library's execution
  at its class. The paper's classes are the library's too, by retargeting
  (`EnrichedObject.embedLabelClassBijection`, `EnrichedObject.embedLabelClasses`). The sets of
  entries agree on both readings (`EnrichedObject.embedEntries`), and the labels of the residuals
  are their templates, of which the values are instances (`EnrichedObject.embedResidualLabels`).
- **Unions.** `ι(Φ ⊎ Φ′) = ι(Φ) ⊎ ι(Φ′)` (`EnrichedObject.embed_disjointUnion`), so the
  execution of the union of two embeddings is the library's execution of the union
  (`EnrichedObject.embedUnionExecution`).
- **The targets**, each proved by the theorem of the same name in lower case:
  `EnrichedObject.EmbedLabelConstellation`, `EnrichedObject.EmbedDiagrams`,
  `EnrichedObject.EmbedSaturation`, `EnrichedObject.EmbedClasses`,
  `EnrichedObject.EmbedLabelClasses`, `EnrichedObject.EmbedEntries`,
  `EnrichedObject.EmbedResidualLabels`, `EnrichedObject.EmbedUnion` and
  `EnrichedObject.EmbedUnionExecution`.

**Hypotheses.** None on `Φ`. The paper's `Φ` is objective (Def `def:rays`), but no result here
uses it: the label constellation of `ι(Φ)` is `Φ` itself, so its diagrams are the library's
without the edge lemmas of `EnrichedExecutionLabels`, which need objectivity and (W1) to compare
labels with values. The results about the library's execution take its unification hypothesis
`hMGU`, as `rayInjectiveExecution` does.

**Choices.** The classes of `ι(Φ)` and the library's are subtypes of one type of classes, cut out
by equivalent conditions, so their bijection is the identity on underlying classes. The paper's
classes are classes over the label constellation, so theirs retargets. A presentation of the
paper's reads its equations on `Φ`, the library's on a raw presentation, which renames `Φ` at
each star index; principal solutions are carried through these renamings
(`ScopedEquation.PrincipalFamilySolution.renameLocal`,
`ScopedEquation.PrincipalFamilySolution.unrenameLocal`).

**Not claimed.** That the types of classes are equal: they are in bijection. Nothing about
hiding adequacy.

**`Classical.choice`.** The label constellation (`EnrichedObject.labelConstellation_embed`,
`EnrichedObject.quotient_labelConstellation_embed`), the union
(`EnrichedObject.embed_disjointUnion`), the retargeting of diagrams and classes, and the
statements `EnrichedObject.EmbedLabelConstellation`, `EnrichedObject.EmbedDiagrams`,
`EnrichedObject.EmbedSaturation` and `EnrichedObject.EmbedUnion` do not depend on it. The rest
does: saturation through the library's criterion
(`rayInjectiveSaturated_iff_freePort_not_linkable`), so `EnrichedObject.embedSaturation` and
`EnrichedObject.embedDiagrams`; classes through `EnrichedClass` and the library's
`SourceDiagram.correct2022`; and residuals through the library's order of the free ports
(`DiagramOver.freePortList`).

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the results are original (#58 records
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

/-! ## Retargeting -/

section Retarget

variable {Ψ Ψ' : Constellation σ} {A : Bool → Nat → Prop}

/-- An isomorphism of diagrams is one of their retargets. -/
def DiagramOverIsomorphism.retarget (h : Ψ = Ψ') {δ ε : DiagramOver Ψ A}
    (i : DiagramOverIsomorphism δ ε) : DiagramOverIsomorphism (δ.retarget h) (ε.retarget h) where
  vertex := i.vertex
  edge := i.edge
  starLabel := i.starLabel
  rayLink := i.rayLink

/-- **A diagram corresponds to its retarget**, by the identity. -/
def DiagramOverCorrespondence.ofRetarget (h : Ψ = Ψ') (δ : DiagramOver Ψ A) :
    DiagramOverCorrespondence δ (δ.retarget h) where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel _ := rfl
  rayLink _ := SameUndirectedLink.refl _ _

/-- **A class over an equal constellation**: the class of the retargeted representatives. -/
def SourceDiagram.retarget (h : Ψ = Ψ') : SourceDiagram Ψ A → SourceDiagram Ψ' A :=
  Quotient.lift (fun δ => sourceDiagramOf (δ.retarget h)) fun _ _ ⟨i⟩ =>
    sourceDiagram_eq_of_iso (i.retarget h)

/-- Retargeting back gives the class back. -/
theorem SourceDiagram.retarget_retarget (h : Ψ = Ψ') (d : SourceDiagram Ψ A) :
    SourceDiagram.retarget h.symm (SourceDiagram.retarget h d) = d :=
  Quotient.inductionOn d fun _ => rfl

/-- Retargeting keeps ray-injectivity. -/
theorem SourceDiagram.rayInjective_retarget (h : Ψ = Ψ') (d : SourceDiagram Ψ A) :
    (SourceDiagram.retarget h d).rayInjective ↔ d.rayInjective :=
  Quotient.inductionOn d fun _ => Iff.rfl

/-- Retargeting keeps the residual read on any `R`. -/
theorem DiagramOver.labelledResidualOn_retarget (h : Ψ = Ψ') (δ : DiagramOver Ψ A)
    (R : RawConstellation σ) (label : Nat → Nat → Term σ)
    (u : ScopedEquation.PrincipalFamilySolution (δ.equationOn R)) :
    (δ.retarget h).labelledResidualOn R label u = δ.labelledResidualOn R label u := by
  subst h
  rfl

end Retarget

/-! ## The targets -/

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

/-! ## The proofs -/

namespace EnrichedObject

/-- **The label constellation of `ι(Φ)` is `Φ`.** -/
theorem labelConstellation_embed (Φ : RawConstellation σ) : (embed Φ).labelConstellation = Φ := by
  funext i
  change (Φ i).map (fun s => (⟨s.1, fun k => Φ.rayTermAt i k.val⟩ : RawStar σ)) = Φ i
  cases h : Φ i with
  | none => rfl
  | some s =>
      obtain ⟨n, star⟩ := s
      change some (⟨n, fun k => Φ.rayTermAt i k.val⟩ : RawStar σ) = some ⟨n, star⟩
      congr 2
      funext k
      unfold RawConstellation.rayTermAt
      rw [h]
      dsimp only
      rw [dite_eq_left k.isLt]

theorem embedLabelConstellation : EmbedLabelConstellation (σ := σ) :=
  labelConstellation_embed

/-- The label constellation of `ι(Φ)` presents `Φ`'s constellation. -/
theorem quotient_labelConstellation_embed (Φ : RawConstellation σ) :
    quotientOfRaw (embed Φ).labelConstellation = quotientOfRaw Φ :=
  congrArg quotientOfRaw (labelConstellation_embed Φ)

/-- **The enriched saturation of `ι(Φ)` is the library's**, with no hypothesis on `Φ`. -/
theorem embedSaturation : EmbedSaturation (σ := σ) := by
  intro Φ B δ hi
  rw [rayInjectiveSaturated_iff_freePort_not_linkable δ hi]
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  have hsh : ∀ i, (Φ i).map Sigma.fst = (δ.raw i).map Sigma.fst :=
    shape_of_quotientOfRaw_eq δ.identifies.symm
  have hsh' : ∀ i, (δ.raw i).map Sigma.fst = (Φ i).map Sigma.fst :=
    shape_of_quotientOfRaw_eq δ.identifies
  have key : (∃ t, (embed Φ).Obligation t ∧
      Dual B (Φ.rayTermAt (δ.diagram.presentation.map.vertex p.vertex) p.position) t) ↔
      δ.Linkable p := by
    constructor
    · rintro ⟨t, ⟨j, r, hr⟩ | hsup, hd⟩
      · obtain ⟨x, hx⟩ := δ.rawRayAtAvailablePort p hp.1
        obtain ⟨ρ₁, hρ₁⟩ := quotientOfRaw_eq_rename_at δ.identifies.symm
          (δ.diagram.presentation.map.vertex p.vertex)
        obtain ⟨ρ₂, hρ₂⟩ := quotientOfRaw_eq_rename_at δ.identifies.symm j
        have hxv := IndexedRay.value_eq_rename hρ₁ x
        have hyv := IndexedRay.value_eq_rename hρ₂ (r.across hsh)
        have hrv : r.value = Φ.rayTermAt j r.index.val :=
          (RawConstellation.rayTermAt_eq (Φ := Φ) r).symm
        have ht : t = r.value := hr.symm.trans hrv.symm
        have hdual : Dual B x.value (r.across hsh).value := by
          rw [hxv, hyv, dual_rename_iff, hx]
          change Dual B _ (Φ.rayTermAt j r.index.val)
          rw [← hrv, ← ht]
          exact hd
        exact ⟨true, ⟨_, _, x, r.across hsh, hdual⟩, rfl, hx⟩
      · exact hsup.elim
    · rintro ⟨out, d, hd, hk⟩
      obtain ⟨ρ₁, hρ₁⟩ := quotientOfRaw_eq_rename_at δ.identifies.symm d.source
      obtain ⟨ρ₂, hρ₂⟩ := quotientOfRaw_eq_rename_at δ.identifies.symm d.target
      have hdual := d.dual
      rw [IndexedRay.value_eq_rename hρ₁ d.left, IndexedRay.value_eq_rename hρ₂ d.right,
        dual_rename_iff] at hdual
      cases out with
      | true =>
          change d.source = _ at hd
          change d.left.index.val = _ at hk
          refine ⟨Φ.rayTermAt d.target d.right.index.val,
            Or.inl ⟨d.target, d.right.across hsh', rfl⟩, ?_⟩
          rw [← hd, ← hk]
          exact hdual
      | false =>
          change d.target = _ at hd
          change d.right.index.val = _ at hk
          refine ⟨Φ.rayTermAt d.source d.left.index.val,
            Or.inl ⟨d.source, d.left.across hsh', rfl⟩, ?_⟩
          rw [← hd, ← hk]
          exact hdual.symm
  exact ⟨fun h hl => (key.mpr hl).elim fun t ⟨ho, hd⟩ => h t ho hd,
    fun h t ho hd => h (key.mp ⟨t, ho, hd⟩)⟩

/-- **The paper's diagrams over `ι(Φ)` are the library's diagrams over `Φ`**, with the library's
correctness and saturation, and no hypothesis on `Φ`: a diagram corresponds to its retarget
(`correspondenceKeeps`), and the enriched saturation of `ι(Φ)` is the library's
(`embedSaturation`). -/
theorem embedDiagrams : EmbedDiagrams (σ := σ) := by
  intro Φ B h δ
  have keeps := (embed Φ).correspondenceKeeps B δ (δ.retarget h)
    (DiagramOverCorrespondence.ofRetarget h δ)
  exact ⟨keeps.2.2.2.1, fun hi => keeps.2.2.2.2.trans (embedSaturation Φ B (δ.retarget h) hi)⟩

/-- The enriched saturation of a class of `ι(Φ)` is the library's. -/
theorem saturated_embed_iff (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (d : RayInjectiveDiagram (quotientOfRaw Φ) B) :
    (embed Φ).Saturated B d.val ↔ RayInjectiveSaturated d := by
  obtain ⟨dv, hdv⟩ := d
  induction dv using Quotient.inductionOn with
  | h δ => exact embedSaturation Φ B δ hdv

/-- **The classes of `ι(Φ)` are the library's classes over `Φ`**: the same ray-injective classes,
saturated and correct. -/
def embedClassBijection (Φ : RawConstellation σ) (B : Bool → Nat → Prop) :
    IndexBijection (EnrichedClass (embed Φ) B)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) where
  forward κ := ⟨κ.val, (saturated_embed_iff Φ B κ.val).mp κ.property.1, κ.property.2⟩
  backward d := ⟨d.val, (saturated_embed_iff Φ B d.val).mpr d.property.1, d.property.2⟩
  leftInv _ := rfl
  rightInv _ := rfl

/-- **The classes of `ι(Φ)` are the library's, with the same entries** (`EmbedClasses`), with no
hypothesis on `Φ`: a presentation of a class of `ι(Φ)` is one of the library's class, and its
residual's values are its output star. -/
theorem embedClasses : EmbedClasses (σ := σ) := by
  intro Φ B
  refine ⟨embedClassBijection Φ B, fun κ => ⟨rfl, fun s => ⟨?_, ?_⟩, fun hMGU s => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨P, hP⟩
    exact ⟨⟨P.diagram, P.represents, P.solution⟩, hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨⟨P.diagram, P.represents, P.solution⟩, hP⟩
  · rintro ⟨P, hP⟩
    exact (rayInjectiveExecution_eq hMGU
      (d := (embedClassBijection Φ B).forward κ) ⟨P.diagram, P.represents, P.solution⟩).trans hP
  · intro h
    let Q := ((embedClassBijection Φ B).forward κ).chosenPresentation hMGU
    exact ⟨⟨Q.diagram, Q.represents, Q.solution⟩, h⟩

/-- The correctness of a class of the paper's diagrams over `ι(Φ)` is the library's. -/
theorem labelCorrect_embed_iff (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (d : SourceDiagram (quotientOfRaw (embed Φ).labelConstellation) B) :
    (embed Φ).LabelCorrect B d ↔
      (SourceDiagram.retarget (quotient_labelConstellation_embed Φ) d).correct2022 :=
  Quotient.inductionOn d fun δ => (embedDiagrams Φ B _ δ).1

/-- The saturation of a class of the paper's diagrams over `ι(Φ)` is the library's. -/
theorem labelSaturated_embed_iff (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (d : RayInjectiveDiagram (quotientOfRaw (embed Φ).labelConstellation) B) :
    (embed Φ).LabelSaturated B d.val ↔
      RayInjectiveSaturated (⟨SourceDiagram.retarget (quotient_labelConstellation_embed Φ) d.val,
        (SourceDiagram.rayInjective_retarget _ d.val).mpr d.property⟩ :
          RayInjectiveDiagram (quotientOfRaw Φ) B) := by
  obtain ⟨dv, hdv⟩ := d
  induction dv using Quotient.inductionOn with
  | h δ => exact (embedDiagrams Φ B _ δ).2 hdv

/-- **The paper's classes over `ι(Φ)` are the library's classes over `Φ`**, by retargeting
(`SourceDiagram.retarget`). -/
def embedLabelClassBijection (Φ : RawConstellation σ) (B : Bool → Nat → Prop) :
    IndexBijection (LabelClass (embed Φ) B)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) where
  forward c := ⟨⟨SourceDiagram.retarget (quotient_labelConstellation_embed Φ) c.val.val,
      (SourceDiagram.rayInjective_retarget _ c.val.val).mpr c.val.property⟩,
    (labelSaturated_embed_iff Φ B c.val).mp c.property.1,
    (labelCorrect_embed_iff Φ B c.val.val).mp c.property.2⟩
  backward d :=
    ⟨⟨SourceDiagram.retarget (quotient_labelConstellation_embed Φ).symm d.val.val,
      (SourceDiagram.rayInjective_retarget _ d.val.val).mpr d.val.property⟩,
    (labelSaturated_embed_iff Φ B _).mpr (by
      have e : (⟨SourceDiagram.retarget (quotient_labelConstellation_embed Φ)
          (SourceDiagram.retarget (quotient_labelConstellation_embed Φ).symm d.val.val),
          (SourceDiagram.rayInjective_retarget _ _).mpr
            ((SourceDiagram.rayInjective_retarget _ d.val.val).mpr d.val.property)⟩ :
            RayInjectiveDiagram (quotientOfRaw Φ) B) = d.val :=
        Subtype.ext (SourceDiagram.retarget_retarget _ d.val.val)
      rw [e]
      exact d.property.1),
    (labelCorrect_embed_iff Φ B _).mpr (by
      rw [SourceDiagram.retarget_retarget]
      exact d.property.2)⟩
  leftInv c := Subtype.ext (Subtype.ext (SourceDiagram.retarget_retarget _ c.val.val))
  rightInv d := Subtype.ext (Subtype.ext (SourceDiagram.retarget_retarget _ d.val.val))

/-- **The paper's classes over `ι(Φ)` are the library's, with the same entries**
(`EmbedLabelClasses`), with no hypothesis on `Φ`. A presentation of a class over `ι(Φ)` is
retargeted, its principal solution read through the renaming of the raw presentation at each
vertex (`ScopedEquation.PrincipalFamilySolution.renameLocal`), and conversely; the residual's
values are the output star. -/
theorem embedLabelClasses : EmbedLabelClasses (σ := σ) := by
  intro Φ B
  have hL := quotient_labelConstellation_embed Φ
  refine ⟨embedLabelClassBijection Φ B, fun c => ⟨fun s => ⟨?_, ?_⟩, fun h δ => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨P, hP⟩
    obtain ⟨ν, hray, hν⟩ :=
      P.diagram.equationOn_renameLocal (R := Φ) (R' := P.diagram.raw) hL.symm P.diagram.identifies
    let u' : (P.diagram.retarget hL).PrincipalProblemSolution :=
      ((P.solution.renameLocal ν).ofEq fun e => (hν e).symm).ofEq
        fun e => P.diagram.equationOn_raw e
    have hres : (P.diagram.retarget hL).labelledResidual (embed Φ).label u' = P.residual :=
      (DiagramOver.labelledResidual_eq_labelledResidualOn _ _ u').trans
        ((DiagramOver.labelledResidualOn_retarget hL P.diagram _ _ _).trans
          (P.diagram.labelledResidualOn_rename (embed Φ).label ν hray P.solution
            (u'.ofEq fun e => (P.diagram.equationOn_raw e).symm) fun v x => by
              change _ = P.solution.substitution v ((ν v).backward ((ν v).forward x))
              rw [(ν v).leftInv]).symm)
    refine ⟨⟨P.diagram.retarget hL, ?_, u'⟩, ?_⟩
    · change sourceDiagramOf (P.diagram.retarget hL) = SourceDiagram.retarget hL c.val.val
      rw [← P.represents]
      rfl
    · rw [← hP, ← hres]
      rfl
  · rintro ⟨P, hP⟩
    obtain ⟨ν, hray, hν⟩ :=
      P.diagram.equationOn_renameLocal (R := Φ) (R' := P.diagram.raw) rfl P.diagram.identifies
    let u'' : ScopedEquation.PrincipalFamilySolution
        ((P.diagram.retarget hL.symm).equationOn (embed Φ).values) :=
      (P.solution.ofEq fun e => (P.diagram.equationOn_raw e).symm.trans (hν e)).unrenameLocal ν
    have hres : (P.diagram.retarget hL.symm).labelledResidualOn (embed Φ).values (embed Φ).label
        u'' = P.diagram.labelledResidual (embed Φ).label P.solution :=
      (DiagramOver.labelledResidualOn_retarget hL.symm P.diagram _ _ u'').trans
        ((P.diagram.labelledResidualOn_rename (embed Φ).label ν hray u''
          (P.solution.ofEq fun e => (P.diagram.equationOn_raw e).symm) fun _ _ => rfl).trans
          (DiagramOver.labelledResidual_eq_labelledResidualOn _ _ P.solution).symm)
    refine ⟨⟨P.diagram.retarget hL.symm, ?_, u''⟩, ?_⟩
    · have h1 : sourceDiagramOf P.diagram = SourceDiagram.retarget hL c.val.val := P.represents
      change SourceDiagram.retarget hL.symm (sourceDiagramOf P.diagram) = c.val.val
      rw [h1, SourceDiagram.retarget_retarget]
    · rw [← hP]
      change Quotient.mk _ ((P.diagram.retarget hL.symm).labelledResidualOn (embed Φ).values
        (embed Φ).label u'').values = _
      rw [hres]
      rfl
  · intro hδ
    change sourceDiagramOf (δ.retarget h) = SourceDiagram.retarget hL c.val.val
    rw [← hδ]
    rfl
  · intro hδ
    have h2 := congrArg (SourceDiagram.retarget hL.symm) hδ
    change SourceDiagram.retarget hL.symm (SourceDiagram.retarget h (sourceDiagramOf δ)) =
      SourceDiagram.retarget hL.symm (SourceDiagram.retarget hL c.val.val) at h2
    rwa [SourceDiagram.retarget_retarget, SourceDiagram.retarget_retarget] at h2

/-- **`ι(Φ)` and `Φ` have the same entries** (`EmbedEntries`), on both readings, with no
hypothesis on `Φ`, by the class bijections (`embedClasses`, `embedLabelClasses`). -/
theorem embedEntries : EmbedEntries (σ := σ) := by
  intro hMGU Φ B s
  obtain ⟨F, hF⟩ := embedClasses Φ B
  obtain ⟨G, hG⟩ := embedLabelClasses Φ B
  have hlib : ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B,
      (∃ P : d.Presentation, P.outputStar = s) ↔ rayInjectiveExecution hMGU d = s :=
    fun d => ⟨fun ⟨P, hP⟩ => (rayInjectiveExecution_eq hMGU P).trans hP,
      fun h => ⟨d.chosenPresentation hMGU, h⟩⟩
  refine ⟨⟨fun ⟨κ, hκ⟩ => ⟨F.forward κ, ((hF κ).2.2 hMGU s).mp hκ⟩, fun ⟨d, hd⟩ => ?_⟩,
    ⟨fun ⟨c, hc⟩ => ⟨G.forward c, (hlib _).mp (((hG c).1 s).mp hc)⟩, fun ⟨d, hd⟩ => ?_⟩⟩
  · refine ⟨F.backward d, ((hF _).2.2 hMGU s).mpr ?_⟩
    rw [F.rightInv]
    exact hd
  · refine ⟨G.backward d, ((hG _).1 s).mpr ?_⟩
    rw [G.rightInv]
    exact (hlib d).mpr hd

/-- **The labels of the residuals of `ι(Φ)` are their templates** (`EmbedResidualLabels`), with no
hypothesis on `Φ`: the label at a free port is the ray of `Φ` there, and the value is the ray of
the raw presentation, a renaming of it, under the principal solution. -/
theorem embedResidualLabels : EmbedResidualLabels (σ := σ) := by
  intro Φ B κ P k
  obtain ⟨r, hr⟩ := P.diagram.rayAt_of_portAvailable (R := Φ) rfl
    (P.diagram.freePortOrder.forward k).property.1
  refine ⟨r, hr, ?_, ?_⟩
  · change Φ.rayTermAt _ _ = r.value
    rw [← hr]
    exact RawConstellation.rayTermAt_eq r
  · obtain ⟨ρ, hρ⟩ := quotientOfRaw_eq_rename_at P.diagram.identifies.symm
      (P.diagram.diagram.presentation.map.vertex (P.diagram.freePortOrder.forward k).val.vertex)
    refine ⟨fun x => (P.solution.substitution (P.diagram.freePortOrder.forward k).val.vertex
      (ρ.forward x)).toSource (ScopeCode.forFin _), ?_⟩
    change _ = (ScopedTerm.subst P.solution.substitution
      (P.diagram.freeRayTerm (P.diagram.freePortOrder.forward k))).toSource (ScopeCode.forFin _)
    rw [DiagramOver.freeRayTerm_eq_rayTermOn, SourceDualDescent.toSource_subst_fromTerm]
    unfold DiagramOver.rayTermOn
    rw [← hr, RawConstellation.rayTermAt_rename hρ r, Term.subst_rename]
    rfl

/-- **`ι(Φ ⊎ Φ′) = ι(Φ) ⊎ ι(Φ′)`.** The union places the rays of `Φ` at even indices and those of
`Φ′` at odd ones, so the ray of the union at a position is the ray of the part there; both
supports are empty. -/
theorem embed_disjointUnion (Φ Φ' : RawConstellation σ) :
    embed (Φ.disjointUnion Φ') = (embed Φ).union (embed Φ') := by
  unfold embed EnrichedObject.union
  congr 1
  · funext k pos
    unfold RawConstellation.rayTermAt RawConstellation.disjointUnion
    cases Nat.decEq (k % 2) 0 with
    | isTrue h => rw [ite_eq_left h, ite_eq_left h]
    | isFalse h => rw [ite_eq_right h, ite_eq_right h]
  · funext t
    exact propext ⟨False.elim, fun h => h.elim id id⟩

theorem embedUnion : EmbedUnion (σ := σ) :=
  embed_disjointUnion

/-- **`Ex(ι(Ψ) ⊎ ι(T)) = Ex(Ψ ⊎ T)`** (`EmbedUnionExecution`), with no hypothesis on `Ψ` or `T`:
the union of the embeddings is the embedding of the union (`embed_disjointUnion`). -/
theorem embedUnionExecution : EmbedUnionExecution (σ := σ) := by
  intro Ψ T B
  rw [← embed_disjointUnion]
  obtain ⟨F, hF⟩ := embedClasses (Ψ.disjointUnion T) B
  obtain ⟨G, hG⟩ := embedLabelClasses (Ψ.disjointUnion T) B
  exact ⟨⟨F, fun κ s => (hF κ).2.1 s⟩, ⟨G, fun c s => (hG c).1 s⟩,
    fun hMGU s => embedEntries hMGU (Ψ.disjointUnion T) B s⟩

end EnrichedObject

end TranscendentalSyntax.SourceStellar
