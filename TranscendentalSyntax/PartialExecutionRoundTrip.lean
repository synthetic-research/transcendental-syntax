import TranscendentalSyntax.PartialExecutionClasses
import TranscendentalSyntax.PartialExecutionContraction

/-!
# Expanding the contraction

Expanding the contraction of a diagram gives the diagram back, up to isomorphism
(#135, gate 5, core part 4d). The proofs of ES2022 Lemma 3.17 ("It is obvious that
`ϕ(ϕ⁻¹(δ)) = δ` and `ϕ⁻¹(ϕ(δ)) = δ`") and thesis Lemma 64.9 (`φ(φ⁻¹(δ)) = δ` and
`φ⁻¹(φ(δ)) = δ`) assert both round trips; this is the first, with `Φ′ = ∅`, for the
repaired version planned on #135.
- **One gluing up to isomorphism.** The expansion of the contraction and the
  decomposition of `δ` for `B` are isomorphic gluings
  (`contractionGluingIsomorphism`). They have the same parts and the same links:
  the expansion's part at a part of `δ` is its class's aligned diagram, which the
  part's isomorphism `contractionPartIso` carries onto the part, and the ends of
  each link go to the same ports, since the contraction numbers the ports at a part
  through that isomorphism (`contractionPort_forward`, `mapEnd_contraction`).
- **The round trip.** Isomorphic gluings glue to isomorphic diagrams
  (`GluingIsomorphism.glued`), and gluing the decomposition gives `δ` back
  (`DiagramOver.decompose_isomorphism`), so the expansion of the contraction is
  isomorphic to `δ` (`expansionContractionIsomorphism`), and in its class
  (`sourceDiagramOf_expandedDiagram_contraction`). The isomorphism sends a vertex
  of a part to the vertex of `δ` that the part's isomorphism gives
  (`expansionContractionIsomorphism_embed`), and each link to the link of `δ` it
  comes from (`expansionContractionIsomorphism_linkEdge`).
- **Every class is an expansion.** In the fragment of #184, every correct
  saturated class over `Φ` for `A ∪ B` is the class of the expansion of a correct
  saturated diagram over `Ex_B(Φ)`: the contraction of its representative on `Φ`
  (`exists_expandedDiagram_eq`). Neither separation (H1) nor normalisation (H2) is
  needed. With them, the expansion on classes is onto (`expansionClass_surjective`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for a
diagram presented on the raw `Φ`, in the fragment of #184 (`ContractionHypotheses`),
as in #186 and #187. The round trip is per representative. The contraction is
defined on representatives, not on classes: it depends on `δ` and on the
isomorphisms `contractionPartIso` chosen for its parts. A hand example on #135,
recorded in `PartialExecutionClasses` and not formalised, indicates that the
expansion on classes is not injective; then it has no two-sided inverse on
classes, and read on classes, `ϕ⁻¹(ϕ(δ)) = δ` fails. Being onto, it has right
inverses, chosen classically, but none of them is given by a contraction that
respects isomorphism. New mathematics: both sources assert
the round trips without proof.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The expansion of the contraction and the decomposition -/

section RoundTrip

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}
  {δ : PresentedDiagram Φ (fun p f => A p f ∨ B p f)} (h : ContractionHypotheses δ)

/-- The expansion of the contraction. -/
noncomputable abbrev contractionExpansion : Gluing Φ B (fun p f => A p f ∨ B p f) :=
  expansion hMGU (contraction hMGU h) (contraction_rayInjective hMGU h)

/-- The decomposition of `δ` for `B`, as a gluing over `Φ`. -/
noncomputable abbrev contractionDecomposition : Gluing Φ B (fun p f => A p f ∨ B p f) :=
  (presentedDiagramOver δ).decompose B (fun _ _ hb => Or.inr hb) h.rayInjective

/-- The part at an end of an edge of the contraction is the part at that end of the
link. -/
theorem endVertex_contraction (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    endVertex hMGU (contraction hMGU h) j b = linkEndPart j b := by
  cases b <;> rfl

/-- An end of a link of the decomposition is the end's part and its port there. -/
theorem linkEnd_contractionDecomposition (j : Fin ((presentedDiagramOver δ).links B).length)
    (b : Bool) :
    (contractionDecomposition h).linkEnd j b =
      (⟨linkEndPart j b, (linkEndLocal j b).vertex⟩, (linkEndLocal j b).position) := by
  cases b <;> rfl

/-- **An end of a link of the expansion of the contraction goes, along the parts'
isomorphisms, to that end of the link in the decomposition**: the expansion puts it
at the free port of the aligned diagram at its position, which the part's
isomorphism carries to the end's port, as the contraction numbers the ports through
it (`contractionPort_forward`). -/
theorem mapEnd_contraction (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    Gluing.mapEnd (G := contractionExpansion hMGU h) (G' := contractionDecomposition h)
        (IndexBijection.identity (Fin ((presentedDiagramOver δ).partCount B)))
        (contractionPartIso hMGU h) ((contractionExpansion hMGU h).linkEnd j b) =
      (contractionDecomposition h).linkEnd j b := by
  have key : ∀ (k k' : Fin ((presentedDiagramOver δ).partCount B)), k = k' →
      ∀ (z : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).1)
        (z' : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k')).1),
        z.val = z'.val →
        ((contractionPartIso hMGU h k).vertex.forward
            ((execPort hMGU (contractionOcc hMGU h k)).forward z).val.vertex).val =
          ((contractionPartIso hMGU h k').vertex.forward
            ((execPort hMGU (contractionOcc hMGU h k')).forward z').val.vertex).val ∧
        ((execPort hMGU (contractionOcc hMGU h k)).forward z).val.position =
          ((execPort hMGU (contractionOcc hMGU h k')).forward z').val.position := by
    intro k k' hk z z' hz
    subst hk
    obtain rfl : z = z' := Fin.ext hz
    exact ⟨rfl, rfl⟩
  have hend : mapRayPort (contractionPartIso hMGU h (linkEndPart j b)).vertex
      ((execPort hMGU (contractionOcc hMGU h (linkEndPart j b))).forward
        (linkEndPos hMGU h j b)).val = linkEndLocal j b :=
    congrArg Subtype.val ((contractionPort_forward hMGU h _ _).symm.trans
      ((contractionPort hMGU h _).rightInv _))
  obtain ⟨hv, hp⟩ := key _ _ (endVertex_contraction hMGU h j b)
    (endRay hMGU (contraction hMGU h) j b).position (linkEndPos hMGU h j b)
    ((endRay_index hMGU (contraction hMGU h) j b).trans
      (congrArg RayPort.position (contraction_port hMGU h j b)))
  refine (congrArg (Gluing.mapEnd (G := contractionExpansion hMGU h)
      (G' := contractionDecomposition h)
      (IndexBijection.identity (Fin ((presentedDiagramOver δ).partCount B)))
      (contractionPartIso hMGU h))
    (linkEnd_expansion hMGU (contraction hMGU h) j b)).trans
    ((Prod.ext (sigmaFin_ext (n := (contractionDecomposition h).vertexCount)
      (endVertex_contraction hMGU h j b) ?_) ?_).trans
      (linkEnd_contractionDecomposition h j b).symm)
  · exact hv.trans (congrArg (fun q => q.vertex.val) hend)
  · exact hp.trans (congrArg RayPort.position hend)

/-- **The expansion of the contraction and the decomposition of `δ` are isomorphic
gluings**: the same parts, each the aligned diagram of its class in the expansion,
carried onto the part by the part's isomorphism, and the same links. -/
noncomputable def contractionGluingIsomorphism :
    GluingIsomorphism (contractionExpansion hMGU h) (contractionDecomposition h) where
  part := IndexBijection.identity (Fin ((presentedDiagramOver δ).partCount B))
  partIso := contractionPartIso hMGU h
  link := IndexBijection.identity (Fin ((presentedDiagramOver δ).links B).length)
  linkEnd j := Or.inl ⟨mapEnd_contraction hMGU h j true, mapEnd_contraction hMGU h j false⟩

/-- **Expanding the contraction gives `δ` back**, up to isomorphism: the two gluings
are isomorphic (`GluingIsomorphism.glued`), and gluing the decomposition gives `δ`
(`DiagramOver.decompose_isomorphism`). -/
noncomputable def expansionContractionIsomorphism :
    DiagramOverIsomorphism
      (expandedDiagram hMGU (contraction hMGU h) (contraction_rayInjective hMGU h))
      (presentedDiagramOver δ) :=
  ((contractionGluingIsomorphism hMGU h).glued rfl).trans
    ((presentedDiagramOver δ).decompose_isomorphism B (fun _ _ hb => Or.inr hb) h.rayInjective)

/-- **So the expansion of the contraction is in `δ`'s class.** -/
theorem sourceDiagramOf_expandedDiagram_contraction :
    sourceDiagramOf (expandedDiagram hMGU (contraction hMGU h) (contraction_rayInjective hMGU h)) =
      sourceDiagramOf (presentedDiagramOver δ) :=
  sourceDiagram_eq_of_iso (expansionContractionIsomorphism hMGU h)

/-- **The round trip sends a vertex of a part to the vertex of `δ` that the part's
isomorphism gives.** -/
theorem expansionContractionIsomorphism_embed (k : Fin ((presentedDiagramOver δ).partCount B))
    (a : Fin ((contractionExpansion hMGU h).vertexCount k)) :
    (expansionContractionIsomorphism hMGU h).vertex.forward
        ((contractionExpansion hMGU h).embed k a) =
      (presentedDiagramOver δ).partVertex B k ((contractionPartIso hMGU h k).vertex.forward a) := by
  have h1 : (contractionGluingIsomorphism hMGU h).vertex.forward
      ((contractionExpansion hMGU h).embed k a) =
      (contractionDecomposition h).embed k ((contractionPartIso hMGU h k).vertex.forward a) := by
    show (contractionDecomposition h).vertexNumbering.backward
        ((contractionGluingIsomorphism hMGU h).vertexPairs.forward
          ((contractionExpansion hMGU h).vertexNumbering.forward
            ((contractionExpansion hMGU h).vertexNumbering.backward ⟨k, a⟩))) = _
    rw [(contractionExpansion hMGU h).vertexNumbering.rightInv]
    rfl
  have h2 : ((presentedDiagramOver δ).decompose_isomorphism B (fun _ _ hb => Or.inr hb)
      h.rayInjective).vertex.forward
        ((contractionDecomposition h).embed k ((contractionPartIso hMGU h k).vertex.forward a)) =
      (presentedDiagramOver δ).partVertex B k ((contractionPartIso hMGU h k).vertex.forward a) := by
    show (DiagramOver.partVertexBijection (δ := presentedDiagramOver δ) (S₀ := B)
        fun _ _ hb => Or.inr hb).forward
      ((contractionDecomposition h).vertexNumbering.forward
        ((contractionDecomposition h).vertexNumbering.backward
          ⟨k, (contractionPartIso hMGU h k).vertex.forward a⟩)) = _
    rw [(contractionDecomposition h).vertexNumbering.rightInv]
    rfl
  exact (congrArg _ h1).trans h2

/-- **The round trip sends each link of the expansion to the link of `δ` it comes
from.** -/
theorem expansionContractionIsomorphism_linkEdge
    (j : Fin ((presentedDiagramOver δ).links B).length) :
    (expansionContractionIsomorphism hMGU h).edge.forward
        ((contractionExpansion hMGU h).linkEdge j) =
      (presentedDiagramOver δ).linkAt B j := by
  have h1 : (contractionGluingIsomorphism hMGU h).edge.forward
      ((contractionExpansion hMGU h).linkEdge j) = (contractionDecomposition h).linkEdge j := by
    show (contractionDecomposition h).edgeNumbering.backward
        ((contractionGluingIsomorphism hMGU h).edgePairs.forward
          ((contractionExpansion hMGU h).edgeNumbering.forward
            ((contractionExpansion hMGU h).edgeNumbering.backward (.inr j)))) = _
    rw [(contractionExpansion hMGU h).edgeNumbering.rightInv]
    rfl
  have h2 : ((presentedDiagramOver δ).decompose_isomorphism B (fun _ _ hb => Or.inr hb)
      h.rayInjective).edge.forward ((contractionDecomposition h).linkEdge j) =
      (presentedDiagramOver δ).linkAt B j := by
    show (DiagramOver.partEdgeBijection (δ := presentedDiagramOver δ) (S₀ := B)
        fun _ _ hb => Or.inr hb).forward
      ((contractionDecomposition h).edgeNumbering.forward
        ((contractionDecomposition h).edgeNumbering.backward (.inr j))) = _
    rw [(contractionDecomposition h).edgeNumbering.rightInv]
    rfl
  exact (congrArg _ h1).trans h2

end RoundTrip

/-! ## Every class is an expansion -/

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **A class's representative on `Φ` satisfies the hypotheses of the contraction**,
in the fragment of #184. -/
theorem RayInjectiveCorrectSaturatedDiagram.onRaw_contractionHypotheses (hobj : Φ.Objective)
    (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) (fun p f => A p f ∨ B p f)) :
    ContractionHypotheses D.onRaw where
  rayInjective := D.onRaw_rayInjective
  correct := D.onRaw_correct
  saturated := D.onRaw_saturated
  objective := hobj
  opClosedA := hA
  opClosedB := hB
  disjoint := hdisj

/-- **Every correct saturated class over `Φ` for `A ∪ B` is the class of the
expansion of a correct saturated diagram over `Ex_B(Φ)`**, in the fragment of #184:
the contraction of its representative on `Φ` (`expansionContractionIsomorphism`).
Neither separation (H1) nor normalisation (H2) is needed. -/
theorem exists_expandedDiagram_eq (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (hdisj : ∀ p f, A p f → ¬ B p f)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) (fun p f => A p f ∨ B p f)) :
    ∃ (Δ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f))
      (hi : DiagramRayInjective (presentedDiagramOver Δ)),
      (presentedDiagramOver Δ).correct2022 ∧
        RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver Δ), hi⟩ :
          RayInjectiveDiagram _ (fun p f => A p f ∨ B p f)) ∧
        sourceDiagramOf (expandedDiagram hMGU Δ hi) = D.val.val := by
  have h := D.onRaw_contractionHypotheses hobj hA hB hdisj
  exact ⟨contraction hMGU h, contraction_rayInjective hMGU h, contraction_correct hMGU h,
    contraction_saturated hMGU h,
    (sourceDiagramOf_expandedDiagram_contraction hMGU h).trans D.onRaw_class⟩

/-- **The expansion on classes is onto**, under the fragment and hypotheses of #184
(`expansionClass`): a correct saturated class over `Φ` for `A ∪ B` is the expansion
class of its contraction's class. A hand example on #135 indicates that it is not
injective (`PartialExecutionClasses`). -/
theorem expansionClass_surjective (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (hdisj : ∀ p f, A p f → ¬ B p f) (hsep : Φ.Separated A B) (hnorm : Φ.Normalising B) :
    Function.Surjective (expansionClass hMGU hobj hA hB hdisj hsep hnorm) := by
  intro D
  have h := D.onRaw_contractionHypotheses hobj hA hB hdisj
  refine ⟨⟨⟨sourceDiagramOf (presentedDiagramOver (contraction hMGU h)),
    contraction_rayInjective hMGU h⟩, contraction_saturated hMGU h, contraction_correct hMGU h⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact (expansionClass_eq hMGU hobj hA hB hdisj hsep hnorm _ (contraction hMGU h) rfl
    (contraction_rayInjective hMGU h)).trans
    ((sourceDiagramOf_expandedDiagram_contraction hMGU h).trans D.onRaw_class)

end Classes

end TranscendentalSyntax.SourceStellar
