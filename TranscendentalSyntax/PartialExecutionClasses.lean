import TranscendentalSyntax.DiagramCodes
import TranscendentalSyntax.DiagramGluing
import TranscendentalSyntax.FusionFinPositions
import TranscendentalSyntax.PartialExecutionExpansion

/-!
# Isomorphic gluings and the expansion on classes

Isomorphism invariance for the correspondence behind partial execution, ES2022
Lemma 3.17 and thesis Lemma 64.9 (#135, gate 5, core part 4d):
- **Isomorphic gluings.** A bijection of the parts of two gluings over one raw
  constellation, an isomorphism of each part onto the corresponding one, and a
  bijection of the links matching their ends up to reversal
  (`GluingIsomorphism`) give an isomorphism of the glued diagrams
  (`GluingIsomorphism.glued`). The vertices and edges of the parts are matched
  part by part (`IndexBijection.sigmaFin`), and the links by the bijection.
- **The expansion.** Isomorphic ray-injective diagrams over `Ex_B(Φ)`, presented
  on its raw constellation, have isomorphic expansions (`expansionIsomorphism`):
  corresponding vertices are at one occurrence (`vertexOcc_iso`), so their parts
  are one aligned diagram, and corresponding ends of edges are at one position of
  one star, so at one free port of its class's aligned diagram
  (`execPort_congr`, `linkEnd_iso`).
- **On classes.** A class is presented on its raw constellation by a chosen
  representative, renamed onto it (`RayInjectiveCorrectSaturatedDiagram.onRaw`).
  Under the fragment and hypotheses of #184, a class over `Ex_B(Φ)` has an
  expansion class over `Φ` (`expansionClass`): the class of the expansion of any
  presentation of it on the raw `Ex_B(Φ)` (`expansionClass_eq`).
- **Not injective, by hand.** This module proves that the expansion is a map on
  classes, not that it is injective, and a hand example on #135 indicates it is
  not. A class for `B` can have an automorphism that swaps free rays, so two
  diagrams over `Ex_B(Φ)` that are not isomorphic can have isomorphic expansions:
  the 2-cycle of `[+b(x), −b(x), +a(y)]`, linked to a `d`-star and an `e`-star in
  either order. With a census of all classes with that entry on both sides, two
  against one, this would make Lemma 3.17 fail with multiplicities even under the
  hypotheses of #184, leaving only its set reading, ES2022 Def 2.27's
  `{⇓δ | δ ∈ CSatDiags_A(Φ)}`. Neither the example nor the census is formalised
  here.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, as in
#186. The isomorphisms are over one constellation and keep ray positions; that the
expansion commutes with other raw presentations of `Ex_B(Φ)`, which reindex its
occurrences or the rays of its stars (#155), is a separate matter. New mathematics: the proofs of Lemma 3.17 and Lemma 64.9 treat the expansion
as a map on diagrams, and do not check that it respects isomorphism. Not here: the
contraction on classes. The contraction numbers the ports at a vertex through an
isomorphism chosen between its part and its class's aligned diagram
(`contractionPartIso`), and nothing relates the choices for isomorphic diagrams, so
nothing here shows that isomorphic diagrams have isomorphic contractions.
Expanding the contraction gives the diagram back (`PartialExecutionRoundTrip`), and
a diagram over `Ex_B(Φ)` and its expansion have equal entries
(`PartialExecutionEntries`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Matching pairs and links -/

/-- A bijection of indices and bijections of the fibres, as `Fin`s, give a
bijection of the dependent pairs. -/
def IndexBijection.sigmaFin {I J : Type} {m : I → Nat} {n : J → Nat} (p : IndexBijection I J)
    (f : ∀ i, IndexBijection (Fin (m i)) (Fin (n (p.forward i)))) :
    IndexBijection (Σ i, Fin (m i)) (Σ j, Fin (n j)) where
  forward x := ⟨p.forward x.1, (f x.1).forward x.2⟩
  backward y := ⟨p.backward y.1,
    (f (p.backward y.1)).backward (Fin.cast (congrArg n (p.rightInv y.1)).symm y.2)⟩
  leftInv x := by
    obtain ⟨i, a⟩ := x
    have key : ∀ (k : I) (hk : k = i) (h : n (p.forward i) = n (p.forward k)),
        (⟨k, (f k).backward (Fin.cast h ((f i).forward a))⟩ : Σ i, Fin (m i)) = ⟨i, a⟩ := by
      intro k hk h
      subst hk
      exact congrArg (Sigma.mk k) ((f k).leftInv a)
    exact key _ (p.leftInv i) _
  rightInv y := by
    obtain ⟨j, b⟩ := y
    have key : ∀ (k : J) (hk : k = j) (h : n j = n k),
        (⟨k, Fin.cast h b⟩ : Σ j, Fin (n j)) = ⟨j, b⟩ := by
      intro k hk h
      subst hk
      rfl
    show (⟨p.forward (p.backward j), (f (p.backward j)).forward
      ((f (p.backward j)).backward (Fin.cast (congrArg n (p.rightInv j)).symm b))⟩ :
        Σ j, Fin (n j)) = ⟨j, b⟩
    rw [(f (p.backward j)).rightInv]
    exact key _ (p.rightInv j) _

/-- Two dependent pairs of `Fin`s with equal indices and equal values are equal. -/
theorem sigmaFin_ext {I : Type} {n : I → Nat} {i i' : I} {a : Fin (n i)} {a' : Fin (n i')}
    (hi : i = i') (ha : a.val = a'.val) : (⟨i, a⟩ : Σ i, Fin (n i)) = ⟨i', a'⟩ := by
  subst hi
  exact congrArg (Sigma.mk i) (Fin.ext ha)

/-- An injective map reflects undirected links. -/
theorem SameUndirectedLink.of_map {α β : Type} {f : α → β} (hf : Function.Injective f)
    {a b c d : α} (h : SameUndirectedLink (f a) (f b) (f c) (f d)) : SameUndirectedLink a b c d := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

/-- Equal diagrams are isomorphic. -/
def DiagramOverIsomorphism.ofEq {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A} (h : δ = ε) : DiagramOverIsomorphism δ ε :=
  h ▸ DiagramOverIsomorphism.refl δ

theorem DiagramOverIsomorphism.ofEq_vertex {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A} (h : δ = ε) (v : Fin δ.diagram.presentation.graph.vertexCount) :
    ((DiagramOverIsomorphism.ofEq h).vertex.forward v).val = v.val := by
  subst h
  rfl

/-! ## Isomorphic gluings -/

section Gluings

variable {Φ : RawConstellation σ} {S₀ S : Bool → Nat → Prop}

/-- A port of a part of a gluing, moved along a bijection of the parts and
isomorphisms of the parts. -/
def Gluing.mapEnd {G G' : Gluing Φ S₀ S} (part : IndexBijection (Fin G.parts) (Fin G'.parts))
    (partIso : ∀ i, DiagramOverIsomorphism (G.partOver rfl i) (G'.partOver rfl (part.forward i)))
    (x : G.Vertex × Nat) : G'.Vertex × Nat :=
  (⟨part.forward x.1.1, (partIso x.1.1).vertex.forward x.1.2⟩, x.2)

/-- An **isomorphism of gluings** over one raw constellation: a bijection of the
parts, an isomorphism of each part onto the corresponding one, and a bijection of
the links matching their ends, up to reversal. -/
structure GluingIsomorphism (G G' : Gluing Φ S₀ S) where
  part : IndexBijection (Fin G.parts) (Fin G'.parts)
  partIso : ∀ i, DiagramOverIsomorphism (G.partOver rfl i) (G'.partOver rfl (part.forward i))
  link : IndexBijection (Fin G.links) (Fin G'.links)
  linkEnd : ∀ j, SameUndirectedLink (Gluing.mapEnd part partIso (G.linkEnd j true))
    (Gluing.mapEnd part partIso (G.linkEnd j false)) (G'.linkEnd (link.forward j) true)
    (G'.linkEnd (link.forward j) false)

namespace GluingIsomorphism

variable {G G' : Gluing Φ S₀ S} (I : GluingIsomorphism G G')

/-- The vertices of the parts, matched part by part. -/
def vertexPairs : IndexBijection G.Vertex G'.Vertex :=
  IndexBijection.sigmaFin (m := G.vertexCount) (n := G'.vertexCount) I.part
    fun i => (I.partIso i).vertex

/-- The edges of the parts, matched part by part, and the links. -/
def edgePairs : IndexBijection G.Edge G'.Edge :=
  (IndexBijection.sigmaFin (m := G.edgeCount) (n := G'.edgeCount) I.part
    fun i => (I.partIso i).edge).sum I.link

/-- The glued vertices, matched. -/
def vertex : IndexBijection (Fin G.graph.vertexCount) (Fin G'.graph.vertexCount) :=
  G.vertexNumbering.trans (I.vertexPairs.trans G'.vertexNumbering.symm)

/-- The glued edges, matched. -/
def edge : IndexBijection (Fin G.graph.edgeCount) (Fin G'.graph.edgeCount) :=
  G.edgeNumbering.trans (I.edgePairs.trans G'.edgeNumbering.symm)

theorem portOf_mapRayPort (q : RayPort G.graph) :
    G'.portOf (mapRayPort I.vertex q) = (I.vertexPairs.forward (G.portOf q).1, (G.portOf q).2) := by
  show (G'.vertexNumbering.forward (G'.vertexNumbering.backward
    (I.vertexPairs.forward (G.vertexNumbering.forward q.vertex))), q.position) = _
  rw [G'.vertexNumbering.rightInv]
  rfl

/-- **The ends of matched edges match**, up to reversal: a part's edge by its
part's isomorphism, a link by the bijection of the links. -/
theorem edgeEnd_pairs (E : G.Edge) :
    SameUndirectedLink (I.vertexPairs.forward (G.edgeEnd E true).1, (G.edgeEnd E true).2)
      (I.vertexPairs.forward (G.edgeEnd E false).1, (G.edgeEnd E false).2)
      (G'.edgeEnd (I.edgePairs.forward E) true) (G'.edgeEnd (I.edgePairs.forward E) false) := by
  rcases E with ⟨i, f⟩ | j
  · exact SameUndirectedLink.map
      (fun q : RayPort (G'.part (I.part.forward i)).presentation.graph =>
        ((⟨I.part.forward i, q.vertex⟩ : G'.Vertex), q.position)) ((I.partIso i).rayLink f)
  · exact I.linkEnd j

theorem rayLink_glued (e : Fin G.graph.edgeCount) :
    SameUndirectedLink (mapRayPort I.vertex (G.presentation.leftPort e))
      (mapRayPort I.vertex (G.presentation.rightPort e))
      (G'.presentation.leftPort (I.edge.forward e)) (G'.presentation.rightPort (I.edge.forward e)) := by
  have he : G'.edgeNumbering.forward (I.edge.forward e) =
      I.edgePairs.forward (G.edgeNumbering.forward e) :=
    G'.edgeNumbering.rightInv (I.edgePairs.forward (G.edgeNumbering.forward e))
  have hl : G'.portOf (mapRayPort I.vertex (G.presentation.leftPort e)) =
      (I.vertexPairs.forward (G.edgeEnd (G.edgeNumbering.forward e) true).1,
        (G.edgeEnd (G.edgeNumbering.forward e) true).2) :=
    (I.portOf_mapRayPort _).trans (by rw [G.portOf_leftPort])
  have hr : G'.portOf (mapRayPort I.vertex (G.presentation.rightPort e)) =
      (I.vertexPairs.forward (G.edgeEnd (G.edgeNumbering.forward e) false).1,
        (G.edgeEnd (G.edgeNumbering.forward e) false).2) :=
    (I.portOf_mapRayPort _).trans (by rw [G.portOf_rightPort])
  have hl' : G'.portOf (G'.presentation.leftPort (I.edge.forward e)) =
      G'.edgeEnd (I.edgePairs.forward (G.edgeNumbering.forward e)) true :=
    (G'.portOf_leftPort _).trans (congrArg (fun E => G'.edgeEnd E true) he)
  have hr' : G'.portOf (G'.presentation.rightPort (I.edge.forward e)) =
      G'.edgeEnd (I.edgePairs.forward (G.edgeNumbering.forward e)) false :=
    (G'.portOf_rightPort _).trans (congrArg (fun E => G'.edgeEnd E false) he)
  refine SameUndirectedLink.of_map G'.portOf_injective ?_
  rw [hl, hr, hl', hr']
  exact I.edgeEnd_pairs _

/-- **Isomorphic gluings glue to isomorphic diagrams.** -/
def glued {Ψ : Constellation σ} (hΨ : quotientOfRaw Φ = Ψ) :
    DiagramOverIsomorphism (G.diagramOver hΨ) (G'.diagramOver hΨ) where
  vertex := I.vertex
  edge := I.edge
  starLabel v := by
    show G.vertexLabel (G.vertexNumbering.forward v) =
      G'.vertexLabel (G'.vertexNumbering.forward (G'.vertexNumbering.backward
        (I.vertexPairs.forward (G.vertexNumbering.forward v))))
    rw [G'.vertexNumbering.rightInv]
    generalize G.vertexNumbering.forward v = x
    obtain ⟨i, a⟩ := x
    exact (I.partIso i).starLabel a
  rayLink := I.rayLink_glued

end GluingIsomorphism

end Gluings

/-! ## Isomorphic diagrams have isomorphic expansions -/

section Expansion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- Equal positions of the stars at equal occurrences of the execution are one
free port: the same vertex and ray position. -/
theorem execPort_congr {o o' : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence} (ho : o = o')
    {k : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt o).1}
    {k' : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt o').1} (hk : k.val = k'.val) :
    ((execPort hMGU o).forward k).val.vertex.val = ((execPort hMGU o').forward k').val.vertex.val ∧
      ((execPort hMGU o).forward k).val.position = ((execPort hMGU o').forward k').val.position := by
  subst ho
  obtain rfl : k = k' := Fin.ext hk
  exact ⟨rfl, rfl⟩

/-- The port of an edge at an end is at the end's vertex. -/
theorem edgePort_vertex (δ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ B)
      (fun p f => A p f ∨ B p f)) (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).vertex =
      endVertex hMGU δ g b := by
  cases b <;> rfl

variable {δ δ' : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f)}
  (iso : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver δ'))

/-- **Corresponding vertices are at one occurrence.** -/
theorem vertexOcc_iso (v : Fin δ.presentation.graph.vertexCount) :
    vertexOcc hMGU δ v = vertexOcc hMGU δ' (iso.vertex.forward v) :=
  Subtype.ext (iso.starLabel v)

/-- So their parts are one aligned diagram. -/
theorem partOver_iso (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) (v : Fin δ.presentation.graph.vertexCount) :
    (expansion hMGU δ hi).partOver rfl v = (expansion hMGU δ' hi').partOver rfl (iso.vertex.forward v) := by
  show (⟨Φ, rfl, (execClass hMGU (vertexOcc hMGU δ v)).alignedDiagram hMGU⟩ :
      DiagramOver (quotientOfRaw Φ) B) =
    ⟨Φ, rfl, (execClass hMGU (vertexOcc hMGU δ' (iso.vertex.forward v))).alignedDiagram hMGU⟩
  rw [vertexOcc_iso hMGU iso v]

/-- The isomorphisms of the parts: identities. -/
noncomputable def expansionPartIso (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) (v : Fin δ.presentation.graph.vertexCount) :
    DiagramOverIsomorphism ((expansion hMGU δ hi).partOver rfl v)
      ((expansion hMGU δ' hi').partOver rfl (iso.vertex.forward v)) :=
  DiagramOverIsomorphism.ofEq (partOver_iso hMGU iso hi hi' v)

/-- **Corresponding ends of edges give corresponding ends of links**: one position
of one star is one free port of its class's aligned diagram. -/
theorem linkEnd_iso (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) (g : Fin δ.presentation.graph.edgeCount)
    (g' : Fin δ'.presentation.graph.edgeCount) (b b' : Bool)
    (h : mapRayPort iso.vertex (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)) =
      cond b' (δ'.presentation.leftPort g') (δ'.presentation.rightPort g')) :
    Gluing.mapEnd iso.vertex (expansionPartIso hMGU iso hi hi') ((expansion hMGU δ hi).linkEnd g b) =
      (expansion hMGU δ' hi').linkEnd g' b' := by
  have hv : iso.vertex.forward (endVertex hMGU δ g b) = endVertex hMGU δ' g' b' :=
    (congrArg iso.vertex.forward (edgePort_vertex hMGU δ g b).symm).trans
      ((congrArg RayPort.vertex h).trans (edgePort_vertex hMGU δ' g' b'))
  have hpos := congrArg RayPort.position h
  have ho : vertexOcc hMGU δ (endVertex hMGU δ g b) = vertexOcc hMGU δ' (endVertex hMGU δ' g' b') :=
    (vertexOcc_iso hMGU iso _).trans (congrArg (vertexOcc hMGU δ') hv)
  obtain ⟨hvert, hposn⟩ := execPort_congr hMGU ho (k := (endRay hMGU δ g b).position)
    (k' := (endRay hMGU δ' g' b').position)
    ((endRay_index hMGU δ g b).trans (hpos.trans (endRay_index hMGU δ' g' b').symm))
  refine (congrArg (Gluing.mapEnd (G := expansion hMGU δ hi) (G' := expansion hMGU δ' hi') iso.vertex
    (expansionPartIso hMGU iso hi hi')) (linkEnd_expansion hMGU δ g b)).trans
      (Eq.trans ?_ (linkEnd_expansion hMGU δ' g' b').symm)
  exact Prod.ext (sigmaFin_ext (n := (expansion hMGU δ' hi').vertexCount) hv
    ((DiagramOverIsomorphism.ofEq_vertex _ _).trans hvert)) hposn

/-- **The expansions of isomorphic diagrams are isomorphic gluings.** -/
noncomputable def expansionGluingIsomorphism (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) :
    GluingIsomorphism (expansion hMGU δ hi) (expansion hMGU δ' hi') where
  part := iso.vertex
  partIso := expansionPartIso hMGU iso hi hi'
  link := iso.edge
  linkEnd g := by
    rcases iso.rayLink g with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨linkEnd_iso hMGU iso hi hi' g _ true true h1,
        linkEnd_iso hMGU iso hi hi' g _ false false h2⟩
    · exact Or.inr ⟨linkEnd_iso hMGU iso hi hi' g _ true false h1,
        linkEnd_iso hMGU iso hi hi' g _ false true h2⟩

/-- **Isomorphic diagrams over `Ex_B(Φ)` have isomorphic expansions.** -/
noncomputable def expansionIsomorphism (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hi' : DiagramRayInjective (presentedDiagramOver δ')) :
    DiagramOverIsomorphism (expandedDiagram hMGU δ hi) (expandedDiagram hMGU δ' hi') :=
  (expansionGluingIsomorphism hMGU iso hi hi').glued rfl

end Expansion

/-! ## Classes on the raw constellation -/

section OnRaw

variable {R : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A class, presented on the raw constellation**: a chosen representative,
renamed onto it. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.onRaw
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) : PresentedDiagram R S :=
  D.val.val.rep.onRaw

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_class
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    sourceDiagramOf (presentedDiagramOver D.onRaw) = D.val.val :=
  (DiagramOver.onRaw_class _).trans (SourceDiagram.rep_class _)

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_rayInjective
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    DiagramRayInjective (presentedDiagramOver D.onRaw) := by
  have h := D.val.property
  rw [← D.onRaw_class] at h
  exact h

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_correct
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    (presentedDiagramOver D.onRaw).correct2022 := by
  have h := D.property.2
  rw [← D.onRaw_class] at h
  exact h

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_saturated
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver D.onRaw),
      D.onRaw_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw R) S) := by
  have h := D.property.1
  rwa [show D.val = ⟨sourceDiagramOf (presentedDiagramOver D.onRaw), D.onRaw_rayInjective⟩ from
    Subtype.ext D.onRaw_class.symm] at h

end OnRaw

/-! ## The expansion on classes -/

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **The expansion on classes**: the class of the expansion of the class's
presentation on the raw `Ex_B(Φ)`, correct and saturated under the fragment and
hypotheses of #184. -/
noncomputable def expansionClass (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (hdisj : ∀ p f, A p f → ¬ B p f) (hsep : Φ.Separated A B) (hnorm : Φ.Normalising B)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (rayInjectiveExecutionRaw hMGU Φ B))
      (fun p f => A p f ∨ B p f)) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) (fun p f => A p f ∨ B p f) :=
  ⟨⟨sourceDiagramOf (expandedDiagram hMGU D.onRaw D.onRaw_rayInjective),
      expandedDiagram_rayInjective hMGU D.onRaw D.onRaw_rayInjective⟩,
    expandedDiagram_saturated hMGU D.onRaw D.onRaw_rayInjective hobj hA hB hdisj hsep hnorm
      D.onRaw_saturated,
    expandedDiagram_correct hMGU D.onRaw D.onRaw_rayInjective D.onRaw_correct⟩

/-- **The expansion on classes does not depend on the representative**: it is the
class of the expansion of any presentation of the class on the raw `Ex_B(Φ)`. -/
theorem expansionClass_eq (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (hdisj : ∀ p f, A p f → ¬ B p f) (hsep : Φ.Separated A B) (hnorm : Φ.Normalising B)
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (rayInjectiveExecutionRaw hMGU Φ B))
      (fun p f => A p f ∨ B p f))
    (δ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f))
    (hδ : sourceDiagramOf (presentedDiagramOver δ) = D.val.val)
    (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    (expansionClass hMGU hobj hA hB hdisj hsep hnorm D).val.val =
      sourceDiagramOf (expandedDiagram hMGU δ hi) := by
  obtain ⟨iso⟩ := Quotient.exact (D.onRaw_class.trans hδ.symm)
  exact sourceDiagram_eq_of_iso (expansionIsomorphism hMGU iso D.onRaw_rayInjective hi)

end Classes

end TranscendentalSyntax.SourceStellar
