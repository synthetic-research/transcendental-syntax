import TranscendentalSyntax.TrackBTemplatePairClassification
import TranscendentalSyntax.PermissiveSaturation

/-!
# Track B1.0 — unbounded source-level edge bound for 2022 template simplicity

There are exactly two possible source-template-port link pairs in the
ground constellation. A 2022-style template-simple ray-link graph may
contain each unordered pair at most once. We prove this induces an
injection from all diagram edges into Bool and hence a global bound
of two edges, *without any finite graph catalogue supplied by a caller*.

The theorem is independent of the ES2020 ray-injective condition.
This is only the combinatorial bound; the saturation / output census
requires further quotient and correctness proofs.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- An edge uses the first of the two possible unordered template
    links, from source 0 to source 1. -/
private def firstTemplateLink
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) : Prop :=
  SameUndirectedLink
    (⟨0, 1⟩ : TemplateRayPort) ⟨1, 0⟩
    (δ.diagram.presentation.leftTemplatePort e)
    (δ.diagram.presentation.rightTemplatePort e)

/-- The remaining possible link, from source 0 to source 2. -/
private def secondTemplateLink
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) : Prop :=
  SameUndirectedLink
    (⟨0, 1⟩ : TemplateRayPort) ⟨2, 0⟩
    (δ.diagram.presentation.leftTemplatePort e)
    (δ.diagram.presentation.rightTemplatePort e)

private theorem either_template_link
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    firstTemplateLink δ e ∨ secondTemplateLink δ e :=
  ground_template_link_two_pairs δ e

/-- The source-indexed link **kind**, a total two-valued classification
    on arbitrary diagrams over the ground constellation. This is an
    analysis function, not a new execution or diagram quotient. -/
noncomputable def templateEdgeKind
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (e : Fin δ.diagram.presentation.graph.edgeCount) : Bool := by
  classical
  exact if firstTemplateLink δ e then true else false

private theorem edge_eq_of_same_template_pair
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleRayLinks δ.diagram.presentation)
    (e f : Fin δ.diagram.presentation.graph.edgeCount)
    (h : SameUndirectedLink
      (δ.diagram.presentation.leftTemplatePort e)
      (δ.diagram.presentation.rightTemplatePort e)
      (δ.diagram.presentation.leftTemplatePort f)
      (δ.diagram.presentation.rightTemplatePort f)) :
    e = f := by
  by_cases heq : e = f
  · exact heq
  · exact False.elim ((hs.2 e f heq) h)

/-- Template-simple diagrams cannot have two distinct links of the
    same kind. This is *not* occurrence-ray injectivity: a single
    occurrence port can still participate in the two distinct kinds. -/
theorem templateSimple_edgeKind_injective
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleRayLinks δ.diagram.presentation) :
    Function.Injective (templateEdgeKind δ) := by
  intro e f hkind
  classical
  by_cases he : firstTemplateLink δ e
  · by_cases hf : firstTemplateLink δ f
    · exact edge_eq_of_same_template_pair δ hs e f
        (SameUndirectedLink.trans (SameUndirectedLink.symm he) hf)
    · have hfalse := hkind
      simp [templateEdgeKind, he, hf] at hfalse
  · by_cases hf : firstTemplateLink δ f
    · have hfalse := hkind
      simp [templateEdgeKind, he, hf] at hfalse
    · have he2 : secondTemplateLink δ e := by
        rcases either_template_link δ e with h | h
        · exact False.elim (he h)
        · exact h
      have hf2 : secondTemplateLink δ f := by
        rcases either_template_link δ f with h | h
        · exact False.elim (hf h)
        · exact h
      exact edge_eq_of_same_template_pair δ hs e f
        (SameUndirectedLink.trans (SameUndirectedLink.symm he2) hf2)

private def boolToFinTwo (b : Bool) : Fin 2 :=
  if b then 1 else 0

private theorem boolToFinTwo_injective :
    Function.Injective boolToFinTwo := by
  intro x y h
  cases x <;> cases y <;> simp [boolToFinTwo] at h ⊢

/-- A global source-level cardinality bound in the 2022-style
    template-simple ground diagram fragment. No model enumerator
    or hypothesis that the diagram has at most three vertices is used. -/
theorem templateSimple_edgeCount_le_two
    (δ : DiagramOver (quotientOfRaw Φ) C)
    (hs : TemplateSimpleRayLinks δ.diagram.presentation) :
    δ.diagram.presentation.graph.edgeCount ≤ 2 := by
  by_cases hbound : δ.diagram.presentation.graph.edgeCount ≤ 2
  · exact hbound
  · have hthree : 3 ≤ δ.diagram.presentation.graph.edgeCount := by omega
    let pick : Fin 3 →
        Fin δ.diagram.presentation.graph.edgeCount :=
      fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hthree⟩
    have pickInj : Function.Injective pick := by
      intro i j h
      have hp : (pick i).val = (pick j).val :=
        congrArg
          (fun q : Fin δ.diagram.presentation.graph.edgeCount => q.val) h
      exact Fin.ext hp
    let compress : Fin 3 → Fin 2 :=
      fun i => boolToFinTwo (templateEdgeKind δ (pick i))
    have compressInj : Function.Injective compress := by
      intro i j h
      have hkind : templateEdgeKind δ (pick i) =
          templateEdgeKind δ (pick j) :=
        boolToFinTwo_injective h
      exact pickInj (templateSimple_edgeKind_injective δ hs hkind)
    exact False.elim (no_injection_fin_succ 2 compress compressInj)

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
