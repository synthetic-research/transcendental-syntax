import TranscendentalSyntax.PartialExecutionTreeComponents
import TranscendentalSyntax.PartialExecutionUnion

/-!
# Partial execution keeps multiplicities over tree components

ES2022 Lemma 3.17 states `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′) = Ex_{A∪B}(Φ ⊎ Φ′)`, and thesis Lemma 64.9
states it counting one entry for each producing class (§52.3), as the library's execution
does. #191 and #195 prove it as sets of entries, in #184's fragment under semantic
separation (H1′) and normalisation (H2). Counting classes it fails there (#192): #189's
expansion on classes is not injective, because a class for `B` can have an automorphism
that swaps two of its free rays, and two diagrams over `Ex_B(Φ)` that link those rays in
either order then have isomorphic expansions. This module shows that the expansion on
classes is injective when every component for `B` is a tree with unique partners (#202,
#207), so the lemma holds there counting classes (#135, comment 6361688848).
- **Isomorphisms keep the edges for a smaller selection.** An isomorphism of diagrams
  over one raw constellation sends the ends of an edge to the ends of its image and keeps
  its rays, up to reversal (`DiagramOverIsomorphism.ends`,
  `DiagramOverIsomorphism.edge_values`). So it keeps the edges whose rays are dual for
  `B` (`DiagramOverIsomorphism.partEdge_iff`) and the walks along them
  (`DiagramOverIsomorphism.pWalk`).
- **The links of an expansion are not for `B`** (`expansion_link_not_dual`): their ends
  are free ports of saturated diagrams for `B`, and a link for `B` there would make the
  port linkable (#185).
- **Isomorphic expansions come from isomorphic diagrams** (`isoOfExpansions`). Given an
  isomorphism of the expansions of two diagrams over `Ex_B(Φ)`:
  - it sends each part into one part, since the vertices of a part are joined by edges
    for `B` and the links are not (`vertexPart_expansionIso_embed`), so the parts, the vertices of
    the two diagrams, correspond (`expansionIsoVertices`), and so do the links, their edges
    (`expansionIsoEdges`);
  - corresponding parts are the aligned diagrams of classes with a star in common, and
    over tree components that makes them one class (`execClass_eq_of_label`, by #207's
    `TreeComponent.eq_componentClass`), at one star of the execution
    (`vertexOcc_expansionIsoPart`);
  - that aligned diagram uses each star once (`execClass_vertex_injective`, #207's forest
    lemma), so the isomorphism is the identity inside each part (`expansionIsoLocal_val`), and
    corresponding ends of links come from one position of one star of the execution
    (`expansionIso_port`, through #186's `execPort`).
- **The expansion on classes is injective** (`expansionClass_injective`), and onto by
  #190, so it is a bijection of the correct saturated classes
  (`expansionClassBijection`), with equal entries (#188).
- **Lemma 3.17 with `Φ′ = ∅`, counting classes**
  (`rayInjectiveExecutionRaw_expansion_ofTrees`): `Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)`
  are equivalent presentations, multiplicities included. So are `Ex_A(Ex_B(Φ))` and
  `Ex_{A∪B}(Φ)`, the step of Thm 3.18 (`rayInjectiveExecutionRaw_stages_ofTrees`).
- **With a second constellation `Φ′` that has no ray for `B`**
  (`rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees`): `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′)`
  and `Ex_{A∪B}(Φ ⊎ Φ′)` are equivalent presentations, through #195's first stage, with
  the tree hypotheses asked of the union.

**The hypotheses.** #184's fragment (objective rays, disjoint selections closed under
`op`), H1′, and, for `B`: a bound on the support, unique partners, renaming links, and
every component a tree. Normalisation (H2) follows from the middle three (#202). Of the
renaming links, the proof only uses that every diagram for `B` is correct
(`RawConstellation.DiagramsCorrect`): the versions named `…_of_diagramsCorrect` take that
instead, as the tests with cuts need (`ProofStructureTestCuts`), and the statements with
renaming links follow. The tree is what injectivity needs: unique partners and renaming
links make a component's class the only one at its stars only when the component is a tree
(#207's `loop_two_classes`), and with two copies of a star in one class an automorphism can
swap free rays, as in #192 (`PartialExecutionTreesExamples`, `Calibration`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. New
implementation mathematics: thesis Lemma 64.9 and Thm 64.10 count classes and fail in
general (#192); here they hold under the tree hypothesis, for these hypotheses. The union
version asks the tree hypotheses of `Φ ⊎ Φ′`; deriving them from `Φ`'s, when `Φ′` has no
ray for `B`, is not done here.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Isomorphisms keep the edges for a smaller selection -/

section Isomorphisms

variable {Φ : RawConstellation σ} {S S₀ : Bool → Nat → Prop} {δ ε : PresentedDiagram Φ S}
  (F : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε))

/-- **An isomorphism sends the ends of an edge to the ends of its image**, up to
reversal. -/
theorem DiagramOverIsomorphism.ends (e : Fin δ.presentation.graph.edgeCount) :
    (ε.presentation.graph.source (F.edge.forward e) =
        F.vertex.forward (δ.presentation.graph.source e) ∧
      ε.presentation.graph.target (F.edge.forward e) =
        F.vertex.forward (δ.presentation.graph.target e)) ∨
    (ε.presentation.graph.source (F.edge.forward e) =
        F.vertex.forward (δ.presentation.graph.target e) ∧
      ε.presentation.graph.target (F.edge.forward e) =
        F.vertex.forward (δ.presentation.graph.source e)) := by
  rcases F.rayLink e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(congrArg RayPort.vertex h1).symm, (congrArg RayPort.vertex h2).symm⟩
  · exact Or.inr ⟨(congrArg RayPort.vertex h2).symm, (congrArg RayPort.vertex h1).symm⟩

/-- Two rays of one raw constellation at one star and one position have one value. -/
private theorem value_eq_of_port {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j)
    (hij : i = j) (hpos : r.index.val = s.index.val) : r.value = s.value := by
  subst hij
  exact IndexedRay.value_eq_of_position r s hpos

/-- **An isomorphism keeps the rays of each edge**, up to reversal: corresponding
ports are at one star and one position. -/
theorem DiagramOverIsomorphism.edge_values (e : Fin δ.presentation.graph.edgeCount) :
    ((ε.presentation.map.edge (F.edge.forward e)).left.value =
        (δ.presentation.map.edge e).left.value ∧
      (ε.presentation.map.edge (F.edge.forward e)).right.value =
        (δ.presentation.map.edge e).right.value) ∨
    ((ε.presentation.map.edge (F.edge.forward e)).left.value =
        (δ.presentation.map.edge e).right.value ∧
      (ε.presentation.map.edge (F.edge.forward e)).right.value =
        (δ.presentation.map.edge e).left.value) := by
  have hs := δ.presentation.map.preservesSource e
  have ht := δ.presentation.map.preservesTarget e
  have hs' := ε.presentation.map.preservesSource (F.edge.forward e)
  have ht' := ε.presentation.map.preservesTarget (F.edge.forward e)
  have hlabel : ∀ v, ε.presentation.map.vertex (F.vertex.forward v) = δ.presentation.map.vertex v :=
    fun v => (F.starLabel v).symm
  rcases F.rayLink e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv1 : ε.presentation.graph.source (F.edge.forward e) =
        F.vertex.forward (δ.presentation.graph.source e) := (congrArg RayPort.vertex h1).symm
    have hv2 : ε.presentation.graph.target (F.edge.forward e) =
        F.vertex.forward (δ.presentation.graph.target e) := (congrArg RayPort.vertex h2).symm
    have hp1 : (ε.presentation.map.edge (F.edge.forward e)).left.index.val =
        (δ.presentation.map.edge e).left.index.val := (congrArg RayPort.position h1).symm
    have hp2 : (ε.presentation.map.edge (F.edge.forward e)).right.index.val =
        (δ.presentation.map.edge e).right.index.val := (congrArg RayPort.position h2).symm
    exact Or.inl ⟨value_eq_of_port _ _
        (hs'.trans ((congrArg ε.presentation.map.vertex hv1).trans ((hlabel _).trans hs.symm))) hp1,
      value_eq_of_port _ _
        (ht'.trans ((congrArg ε.presentation.map.vertex hv2).trans ((hlabel _).trans ht.symm))) hp2⟩
  · have hv1 : ε.presentation.graph.target (F.edge.forward e) =
        F.vertex.forward (δ.presentation.graph.source e) := (congrArg RayPort.vertex h1).symm
    have hv2 : ε.presentation.graph.source (F.edge.forward e) =
        F.vertex.forward (δ.presentation.graph.target e) := (congrArg RayPort.vertex h2).symm
    have hp1 : (ε.presentation.map.edge (F.edge.forward e)).right.index.val =
        (δ.presentation.map.edge e).left.index.val := (congrArg RayPort.position h1).symm
    have hp2 : (ε.presentation.map.edge (F.edge.forward e)).left.index.val =
        (δ.presentation.map.edge e).right.index.val := (congrArg RayPort.position h2).symm
    exact Or.inr ⟨value_eq_of_port _ _
        (hs'.trans ((congrArg ε.presentation.map.vertex hv2).trans ((hlabel _).trans ht.symm))) hp2,
      value_eq_of_port _ _
        (ht'.trans ((congrArg ε.presentation.map.vertex hv1).trans ((hlabel _).trans hs.symm))) hp1⟩

/-- **An isomorphism keeps the edges for `S₀`.** -/
theorem DiagramOverIsomorphism.partEdge_iff (e : Fin δ.presentation.graph.edgeCount) :
    (presentedDiagramOver δ).PartEdge S₀ e ↔
      (presentedDiagramOver ε).PartEdge S₀ (F.edge.forward e) := by
  show Dual S₀ (δ.presentation.map.edge e).left.value (δ.presentation.map.edge e).right.value ↔
    Dual S₀ (ε.presentation.map.edge (F.edge.forward e)).left.value
      (ε.presentation.map.edge (F.edge.forward e)).right.value
  rcases F.edge_values e with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr]
  · rw [hl, hr]
    exact ⟨Dual.symm, Dual.symm⟩

/-- **An isomorphism sends a walk along edges for `S₀` to one.** -/
theorem DiagramOverIsomorphism.pWalk {u w : Fin δ.presentation.graph.vertexCount}
    (p : δ.presentation.graph.PWalk ((presentedDiagramOver δ).PartEdge S₀) u w) :
    ε.presentation.graph.PWalk ((presentedDiagramOver ε).PartEdge S₀)
      (F.vertex.forward u) (F.vertex.forward w) := by
  induction p with
  | refl v => exact .refl _
  | @step e he u v w adj _ ih =>
      refine .step (F.edge.forward e) ((F.partEdge_iff e).mp he) ?_ ih
      rcases F.ends e with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases adj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(congrArg F.vertex.forward h1).trans hs.symm,
          (congrArg F.vertex.forward h2).trans ht.symm⟩
      · exact Or.inr ⟨(congrArg F.vertex.forward h1).trans ht.symm,
          (congrArg F.vertex.forward h2).trans hs.symm⟩
      · exact Or.inr ⟨(congrArg F.vertex.forward h1).trans ht.symm,
          (congrArg F.vertex.forward h2).trans hs.symm⟩
      · exact Or.inl ⟨(congrArg F.vertex.forward h1).trans hs.symm,
          (congrArg F.vertex.forward h2).trans ht.symm⟩

end Isomorphisms

/-! ## The links of an expansion are not for `B` -/

section Links

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}
  (δ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f))

/-- **No link of an expansion is a link for `B`**: its ends are free ports of
saturated diagrams for `B`, and a link for `B` at one would make it linkable. -/
theorem expansion_link_not_dual (hi : DiagramRayInjective (presentedDiagramOver δ))
    (g : Fin (expansion hMGU δ hi).links) :
    ¬ Dual B ((expansion hMGU δ hi).link g).left.value
      ((expansion hMGU δ hi).link g).right.value := by
  intro hd
  have hsat := (rayInjectiveSaturated_iff_not_linkable _
    ((vertexClass hMGU δ (endVertex hMGU δ g true)).aligned_rayInjective hMGU)).mp
    ((vertexClass hMGU δ (endVertex hMGU δ g true)).aligned_saturated hMGU)
  exact hsat (endPort hMGU δ g true).val (endPort hMGU δ g true).property.2
    ⟨true, ⟨_, _, endSource hMGU δ g true, endSource hMGU δ g false, hd⟩, rfl,
      endSource_index hMGU δ g true⟩

/-- **The port of a link of an expansion at an end**: the end's free port, in the
part at the end's vertex. -/
theorem expansion_linkPort (hi : DiagramRayInjective (presentedDiagramOver δ))
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    cond b ((expansion hMGU δ hi).presentation.leftPort ((expansion hMGU δ hi).linkEdge g))
        ((expansion hMGU δ hi).presentation.rightPort ((expansion hMGU δ hi).linkEdge g)) =
      ⟨(expansion hMGU δ hi).embed (endVertex hMGU δ g b) (endPort hMGU δ g b).val.vertex,
        (endPort hMGU δ g b).val.position⟩ := by
  apply (expansion hMGU δ hi).portOf_injective
  refine Eq.trans ?_ ((expansion hMGU δ hi).portOf_embed _ _ _).symm
  have he : (expansion hMGU δ hi).edgeNumbering.forward ((expansion hMGU δ hi).linkEdge g) =
      .inr g := (expansion hMGU δ hi).edgeNumbering.rightInv _
  cases b
  · exact ((expansion hMGU δ hi).portOf_rightPort _).trans
      ((congrArg (fun E => (expansion hMGU δ hi).edgeEnd E false) he).trans
        (((expansion hMGU δ hi).edgeEnd_inr g false).trans (linkEnd_expansion hMGU δ g false)))
  · exact ((expansion hMGU δ hi).portOf_leftPort _).trans
      ((congrArg (fun E => (expansion hMGU δ hi).edgeEnd E true) he).trans
        (((expansion hMGU δ hi).edgeEnd_inr g true).trans (linkEnd_expansion hMGU δ g true)))

end Links

/-! ## Isomorphic expansions, over tree components -/

section Injective

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **Over tree components, the aligned diagram of a class uses each star once**
(#207's forest lemma). -/
theorem execClass_vertex_injective {N : Nat} (hN : Φ.SupportBelow N)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val)
    (o : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence) :
    Function.Injective ((execClass hMGU o).alignedDiagram hMGU).presentation.map.vertex := by
  let a₀ : Fin ((execClass hMGU o).alignedDiagram hMGU).presentation.graph.vertexCount :=
    ⟨0, ((execClass hMGU o).alignedDiagram hMGU).connected.1⟩
  let s : Φ.Occurrence := ⟨((execClass hMGU o).alignedDiagram hMGU).presentation.map.vertex a₀,
    ((execClass hMGU o).alignedDiagram hMGU).presentation.map.vertexDefined a₀⟩
  exact (htree s).vertex_injective _ ((execClass hMGU o).aligned_rayInjective hMGU)
    (Φ.mem_component_of_vertex hN _ (v₀ := a₀) rfl)

/-- **Over tree components, two classes with a star in common are one**: both are
the class of that star's component (#207), when every diagram for `B` is correct. -/
theorem execClass_eq_of_label_of_diagramsCorrect {N : Nat} (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val)
    {o o' : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence}
    (a : Fin ((execClass hMGU o).alignedDiagram hMGU).presentation.graph.vertexCount)
    (a' : Fin ((execClass hMGU o').alignedDiagram hMGU).presentation.graph.vertexCount)
    (h : ((execClass hMGU o').alignedDiagram hMGU).presentation.map.vertex a' =
      ((execClass hMGU o).alignedDiagram hMGU).presentation.map.vertex a) : o = o' := by
  let s : Φ.Occurrence := ⟨((execClass hMGU o).alignedDiagram hMGU).presentation.map.vertex a,
    ((execClass hMGU o).alignedDiagram hMGU).presentation.map.vertexDefined a⟩
  have h1 : execClass hMGU o = Φ.componentClassOf hN hup hcorr s :=
    (htree s).eq_componentClassOf hN hup hcorr
      ⟨((execClass hMGU o).aligned hMGU).diagram, ((execClass hMGU o).aligned hMGU).represents, a, rfl⟩
  have h2 : execClass hMGU o' = Φ.componentClassOf hN hup hcorr s :=
    (htree s).eq_componentClassOf hN hup hcorr
      ⟨((execClass hMGU o').aligned hMGU).diagram, ((execClass hMGU o').aligned hMGU).represents,
        a', h⟩
  exact (rayInjectiveExecutionRaw_occurrences hMGU).forward_injective (h1.trans h2.symm)

/-- **Over tree components, two classes with a star in common are one**, with renaming
links. -/
theorem execClass_eq_of_label {N : Nat} (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (hlink : Φ.RenamingLinked B) (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val)
    {o o' : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence}
    (a : Fin ((execClass hMGU o).alignedDiagram hMGU).presentation.graph.vertexCount)
    (a' : Fin ((execClass hMGU o').alignedDiagram hMGU).presentation.graph.vertexCount)
    (h : ((execClass hMGU o').alignedDiagram hMGU).presentation.map.vertex a' =
      ((execClass hMGU o).alignedDiagram hMGU).presentation.map.vertex a) : o = o' :=
  execClass_eq_of_label_of_diagramsCorrect hMGU hN hup hlink.diagramsCorrect htree a a' h

/-- Over tree components, two vertices with one star, of the aligned diagrams of one
class, are one vertex. -/
theorem execClass_vertex_val {N : Nat} (hN : Φ.SupportBelow N)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val)
    {o o' : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence} (ho : o = o')
    (a : Fin ((execClass hMGU o).alignedDiagram hMGU).presentation.graph.vertexCount)
    (a' : Fin ((execClass hMGU o').alignedDiagram hMGU).presentation.graph.vertexCount)
    (h : ((execClass hMGU o').alignedDiagram hMGU).presentation.map.vertex a' =
      ((execClass hMGU o).alignedDiagram hMGU).presentation.map.vertex a) : a'.val = a.val := by
  subst ho
  exact congrArg Fin.val (execClass_vertex_injective hMGU hN htree o h)

/-- Equal free ports of the aligned diagram of one class are at one position of its
star of the execution. -/
theorem execPort_val_eq {o o' : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence} (ho : o = o')
    (k : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt o).1)
    (k' : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt o').1)
    (hv : ((execPort hMGU o).forward k).val.vertex.val = ((execPort hMGU o').forward k').val.vertex.val)
    (hp : ((execPort hMGU o).forward k).val.position = ((execPort hMGU o').forward k').val.position) :
    k.val = k'.val := by
  subst ho
  exact congrArg Fin.val ((execPort hMGU o).forward_injective
    (Subtype.ext (RayPort.ext (Fin.ext hv) hp)))

variable {δ₁ δ₂ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f)}
  (hi₁ : DiagramRayInjective (presentedDiagramOver δ₁))
  (hi₂ : DiagramRayInjective (presentedDiagramOver δ₂))
  (F : DiagramOverIsomorphism (expandedDiagram hMGU δ₁ hi₁) (expandedDiagram hMGU δ₂ hi₂))

/-- The isomorphism, between the glued diagrams. -/
private abbrev gluedIso : DiagramOverIsomorphism (presentedDiagramOver (expansion hMGU δ₁ hi₁).glued)
    (presentedDiagramOver (expansion hMGU δ₂ hi₂).glued) := F

/-- Two vertices of one part of a gluing are joined by edges for its parts'
selection. -/
private theorem walk_of_vertexPart (G : Gluing Φ B (fun p f => A p f ∨ B p f))
    {u w : Fin G.graph.vertexCount} (h : G.vertexPart u = G.vertexPart w) :
    G.graph.PWalk ((presentedDiagramOver G.glued).PartEdge B) u w := by
  obtain ⟨i, a, rfl⟩ := G.vertex_cases u
  obtain ⟨i', a', rfl⟩ := G.vertex_cases w
  rw [G.vertexPart_embed, G.vertexPart_embed] at h
  subst h
  exact Gluing.walk_of_part (G := G) rfl i a a'

/-- **The part that the isomorphism sends part `i` of the first expansion into.** -/
noncomputable def expansionIsoPart (i : Fin δ₁.presentation.graph.vertexCount) :
    Fin δ₂.presentation.graph.vertexCount :=
  (expansion hMGU δ₂ hi₂).vertexPart (F.vertex.forward ((expansion hMGU δ₁ hi₁).firstVertex i))

/-- **The isomorphism sends a whole part into one part**: a walk along edges for `B`
joins the vertices of a part, the isomorphism keeps it, and the links of an
expansion are not for `B`. -/
theorem vertexPart_expansionIso_embed (i : Fin δ₁.presentation.graph.vertexCount)
    (a : Fin ((expansion hMGU δ₁ hi₁).vertexCount i)) :
    (expansion hMGU δ₂ hi₂).vertexPart (F.vertex.forward ((expansion hMGU δ₁ hi₁).embed i a)) =
      expansionIsoPart hMGU hi₁ hi₂ F i :=
  Gluing.vertexPart_eq_of_walk (G := expansion hMGU δ₂ hi₂) rfl
    (expansion_link_not_dual hMGU δ₂ hi₂)
    ((gluedIso hMGU hi₁ hi₂ F).pWalk (Gluing.walk_of_part (G := expansion hMGU δ₁ hi₁) rfl i a _))

/-- The parts the inverse isomorphism sends parts of the second expansion into. -/
noncomputable def expansionIsoPartBack (j : Fin δ₂.presentation.graph.vertexCount) :
    Fin δ₁.presentation.graph.vertexCount :=
  expansionIsoPart hMGU hi₂ hi₁ F.symm j

theorem expansionIsoPartBack_expansionIsoPart (i : Fin δ₁.presentation.graph.vertexCount) :
    expansionIsoPartBack hMGU hi₁ hi₂ F (expansionIsoPart hMGU hi₁ hi₂ F i) = i := by
  let G₁ := expansion hMGU δ₁ hi₁
  let G₂ := expansion hMGU δ₂ hi₂
  have hw : G₂.vertexPart (G₂.firstVertex (expansionIsoPart hMGU hi₁ hi₂ F i)) =
      G₂.vertexPart (F.vertex.forward (G₁.firstVertex i)) :=
    G₂.vertexPart_embed _ _
  have p := (gluedIso hMGU hi₂ hi₁ F.symm).pWalk (walk_of_vertexPart G₂ hw)
  have hb : F.symm.vertex.forward (F.vertex.forward (G₁.firstVertex i)) = G₁.firstVertex i :=
    F.vertex.leftInv _
  rw [hb] at p
  exact (Gluing.vertexPart_eq_of_walk (G := G₁) rfl (expansion_link_not_dual hMGU δ₁ hi₁) p).trans
    (G₁.vertexPart_embed i _)

/-- **The vertices of the two diagrams over `Ex_B(Φ)` correspond**: the parts of their
expansions do. -/
noncomputable def expansionIsoVertices :
    IndexBijection (Fin δ₁.presentation.graph.vertexCount) (Fin δ₂.presentation.graph.vertexCount) where
  forward := expansionIsoPart hMGU hi₁ hi₂ F
  backward := expansionIsoPartBack hMGU hi₁ hi₂ F
  leftInv := expansionIsoPartBack_expansionIsoPart hMGU hi₁ hi₂ F
  rightInv j := expansionIsoPartBack_expansionIsoPart hMGU hi₂ hi₁ F.symm j

/-- The isomorphism on the vertices of a part. -/
theorem exists_expansionIsoLocal (i : Fin δ₁.presentation.graph.vertexCount)
    (a : Fin ((expansion hMGU δ₁ hi₁).vertexCount i)) :
    ∃ a' : Fin ((expansion hMGU δ₂ hi₂).vertexCount (expansionIsoPart hMGU hi₁ hi₂ F i)),
      F.vertex.forward ((expansion hMGU δ₁ hi₁).embed i a) =
        (expansion hMGU δ₂ hi₂).embed (expansionIsoPart hMGU hi₁ hi₂ F i) a' := by
  obtain ⟨j, a', h⟩ := (expansion hMGU δ₂ hi₂).vertex_cases
    (F.vertex.forward ((expansion hMGU δ₁ hi₁).embed i a))
  have hj : j = expansionIsoPart hMGU hi₁ hi₂ F i := by
    have h' := congrArg (expansion hMGU δ₂ hi₂).vertexPart h
    rw [(expansion hMGU δ₂ hi₂).vertexPart_embed] at h'
    exact h'.symm.trans (vertexPart_expansionIso_embed hMGU hi₁ hi₂ F i a)
  subst hj
  exact ⟨a', h⟩

/-- **The isomorphism keeps the stars of a part's vertices.** -/
theorem label_expansionIsoLocal (i : Fin δ₁.presentation.graph.vertexCount)
    (a : Fin ((expansion hMGU δ₁ hi₁).vertexCount i))
    (a' : Fin ((expansion hMGU δ₂ hi₂).vertexCount (expansionIsoPart hMGU hi₁ hi₂ F i)))
    (h : F.vertex.forward ((expansion hMGU δ₁ hi₁).embed i a) =
      (expansion hMGU δ₂ hi₂).embed (expansionIsoPart hMGU hi₁ hi₂ F i) a') :
    ((expansion hMGU δ₂ hi₂).part (expansionIsoPart hMGU hi₁ hi₂ F i)).presentation.map.vertex a' =
      ((expansion hMGU δ₁ hi₁).part i).presentation.map.vertex a := by
  have hl := F.starLabel ((expansion hMGU δ₁ hi₁).embed i a)
  change (expansion hMGU δ₁ hi₁).homomorphism.vertex ((expansion hMGU δ₁ hi₁).embed i a) =
    (expansion hMGU δ₂ hi₂).homomorphism.vertex (F.vertex.forward _) at hl
  exact ((expansion hMGU δ₂ hi₂).label_embed _ a').symm.trans
    ((congrArg (expansion hMGU δ₂ hi₂).homomorphism.vertex h).symm.trans
      (hl.symm.trans ((expansion hMGU δ₁ hi₁).label_embed i a)))

variable {N : Nat} (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
  (hcorr : Φ.DiagramsCorrect B) (hlink : Φ.RenamingLinked B)
  (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val)

include hN hup hcorr htree in
/-- **Corresponding vertices are at one star of the execution**: their classes share a
star, and over tree components that makes them one class. -/
theorem vertexOcc_expansionIsoPart_of_diagramsCorrect
    (i : Fin δ₁.presentation.graph.vertexCount) :
    vertexOcc hMGU δ₁ i = vertexOcc hMGU δ₂ (expansionIsoPart hMGU hi₁ hi₂ F i) := by
  obtain ⟨a', ha'⟩ := exists_expansionIsoLocal hMGU hi₁ hi₂ F i ⟨0, ((expansion hMGU δ₁ hi₁).part i).connected.1⟩
  exact execClass_eq_of_label_of_diagramsCorrect hMGU hN hup hcorr htree _ a'
    (label_expansionIsoLocal hMGU hi₁ hi₂ F i _ a' ha')

include hN hup hlink htree in
/-- **Corresponding vertices are at one star of the execution**, with renaming links. -/
theorem vertexOcc_expansionIsoPart (i : Fin δ₁.presentation.graph.vertexCount) :
    vertexOcc hMGU δ₁ i = vertexOcc hMGU δ₂ (expansionIsoPart hMGU hi₁ hi₂ F i) :=
  vertexOcc_expansionIsoPart_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hlink.diagramsCorrect htree
    i

include hN hup hcorr htree in
/-- **The isomorphism is the identity inside each part**: the parts at corresponding
vertices are the aligned diagram of one class, and over tree components that diagram
uses each star once. -/
theorem expansionIsoLocal_val_of_diagramsCorrect (i : Fin δ₁.presentation.graph.vertexCount)
    (a : Fin ((expansion hMGU δ₁ hi₁).vertexCount i))
    (a' : Fin ((expansion hMGU δ₂ hi₂).vertexCount (expansionIsoPart hMGU hi₁ hi₂ F i)))
    (h : F.vertex.forward ((expansion hMGU δ₁ hi₁).embed i a) =
      (expansion hMGU δ₂ hi₂).embed (expansionIsoPart hMGU hi₁ hi₂ F i) a') : a'.val = a.val :=
  execClass_vertex_val hMGU hN htree
    (vertexOcc_expansionIsoPart_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hcorr htree i) a a'
    (label_expansionIsoLocal hMGU hi₁ hi₂ F i a a' h)

include hN hup hlink htree in
/-- **The isomorphism is the identity inside each part**, with renaming links. -/
theorem expansionIsoLocal_val (i : Fin δ₁.presentation.graph.vertexCount)
    (a : Fin ((expansion hMGU δ₁ hi₁).vertexCount i))
    (a' : Fin ((expansion hMGU δ₂ hi₂).vertexCount (expansionIsoPart hMGU hi₁ hi₂ F i)))
    (h : F.vertex.forward ((expansion hMGU δ₁ hi₁).embed i a) =
      (expansion hMGU δ₂ hi₂).embed (expansionIsoPart hMGU hi₁ hi₂ F i) a') : a'.val = a.val :=
  expansionIsoLocal_val_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hlink.diagramsCorrect htree i a
    a' h

/-- The link of the second expansion that the isomorphism sends a link of the first
to: links are the edges not for `B`, which the isomorphism keeps. -/
theorem exists_expansionIsoLink (g : Fin δ₁.presentation.graph.edgeCount) :
    ∃ g' : Fin δ₂.presentation.graph.edgeCount,
      F.edge.forward ((expansion hMGU δ₁ hi₁).linkEdge g) = (expansion hMGU δ₂ hi₂).linkEdge g' := by
  rcases (expansion hMGU δ₂ hi₂).edge_cases (F.edge.forward ((expansion hMGU δ₁ hi₁).linkEdge g))
    with ⟨j, f, h⟩ | ⟨g', h⟩
  · exfalso
    have hp : (presentedDiagramOver (expansion hMGU δ₂ hi₂).glued).PartEdge B
        ((gluedIso hMGU hi₁ hi₂ F).edge.forward ((expansion hMGU δ₁ hi₁).linkEdge g)) := by
      rw [show (gluedIso hMGU hi₁ hi₂ F).edge.forward ((expansion hMGU δ₁ hi₁).linkEdge g) =
        (expansion hMGU δ₂ hi₂).embedEdge j f from h]
      exact Gluing.partEdge_embedEdge (G := expansion hMGU δ₂ hi₂) rfl j f
    exact Gluing.not_partEdge_linkEdge (G := expansion hMGU δ₁ hi₁) rfl
      (expansion_link_not_dual hMGU δ₁ hi₁) g (((gluedIso hMGU hi₁ hi₂ F).partEdge_iff _).mpr hp)
  · exact ⟨g', h⟩

/-- The links, as a map. -/
noncomputable def expansionIsoLink (g : Fin δ₁.presentation.graph.edgeCount) :
    Fin δ₂.presentation.graph.edgeCount :=
  Classical.choose (exists_expansionIsoLink hMGU hi₁ hi₂ F g)

theorem expansionIsoLink_spec (g : Fin δ₁.presentation.graph.edgeCount) :
    F.edge.forward ((expansion hMGU δ₁ hi₁).linkEdge g) =
      (expansion hMGU δ₂ hi₂).linkEdge (expansionIsoLink hMGU hi₁ hi₂ F g) :=
  Classical.choose_spec (exists_expansionIsoLink hMGU hi₁ hi₂ F g)

theorem expansionIsoLink_back (g : Fin δ₁.presentation.graph.edgeCount) :
    expansionIsoLink hMGU hi₂ hi₁ F.symm (expansionIsoLink hMGU hi₁ hi₂ F g) = g := by
  apply (expansion hMGU δ₁ hi₁).linkEdge_injective
  refine (expansionIsoLink_spec hMGU hi₂ hi₁ F.symm _).symm.trans ?_
  rw [← expansionIsoLink_spec hMGU hi₁ hi₂ F g]
  exact F.edge.leftInv _

/-- **The edges of the two diagrams over `Ex_B(Φ)` correspond**: the links of their
expansions do. -/
noncomputable def expansionIsoEdges :
    IndexBijection (Fin δ₁.presentation.graph.edgeCount) (Fin δ₂.presentation.graph.edgeCount) where
  forward := expansionIsoLink hMGU hi₁ hi₂ F
  backward := expansionIsoLink hMGU hi₂ hi₁ F.symm
  leftInv := expansionIsoLink_back hMGU hi₁ hi₂ F
  rightInv g := expansionIsoLink_back hMGU hi₂ hi₁ F.symm g

include hN hup hcorr htree in
/-- **Corresponding ends of links come from corresponding ports**: the part's vertex is
kept, and so is the free port, which is one position of the star of the execution. -/
theorem expansionIso_port_of_diagramsCorrect {g : Fin δ₁.presentation.graph.edgeCount} {b : Bool}
    {g' : Fin δ₂.presentation.graph.edgeCount} {b' : Bool}
    (h : mapRayPort F.vertex
        (cond b ((expansion hMGU δ₁ hi₁).presentation.leftPort ((expansion hMGU δ₁ hi₁).linkEdge g))
          ((expansion hMGU δ₁ hi₁).presentation.rightPort ((expansion hMGU δ₁ hi₁).linkEdge g))) =
      cond b' ((expansion hMGU δ₂ hi₂).presentation.leftPort ((expansion hMGU δ₂ hi₂).linkEdge g'))
        ((expansion hMGU δ₂ hi₂).presentation.rightPort ((expansion hMGU δ₂ hi₂).linkEdge g'))) :
    mapRayPort (expansionIsoVertices hMGU hi₁ hi₂ F)
        (cond b (δ₁.presentation.leftPort g) (δ₁.presentation.rightPort g)) =
      cond b' (δ₂.presentation.leftPort g') (δ₂.presentation.rightPort g') := by
  have e1 := expansion_linkPort hMGU δ₁ hi₁ g b
  have e2 := expansion_linkPort hMGU δ₂ hi₂ g' b'
  have hv : F.vertex.forward ((expansion hMGU δ₁ hi₁).embed (endVertex hMGU δ₁ g b)
      (endPort hMGU δ₁ g b).val.vertex) =
      (expansion hMGU δ₂ hi₂).embed (endVertex hMGU δ₂ g' b') (endPort hMGU δ₂ g' b').val.vertex :=
    (congrArg (fun p => (mapRayPort F.vertex p).vertex) e1).symm.trans
      ((congrArg RayPort.vertex h).trans (congrArg RayPort.vertex e2))
  have hp : (endPort hMGU δ₁ g b).val.position = (endPort hMGU δ₂ g' b').val.position :=
    (congrArg (fun p => (mapRayPort F.vertex p).position) e1).symm.trans
      ((congrArg RayPort.position h).trans (congrArg RayPort.position e2))
  obtain ⟨a', ha'⟩ := exists_expansionIsoLocal hMGU hi₁ hi₂ F (endVertex hMGU δ₁ g b)
    (endPort hMGU δ₁ g b).val.vertex
  have hv' := ha'.symm.trans hv
  have hσ := Sigma.mk.inj ((expansion hMGU δ₂ hi₂).vertexNumbering.backward_injective hv')
  have hpart : expansionIsoPart hMGU hi₁ hi₂ F (endVertex hMGU δ₁ g b) = endVertex hMGU δ₂ g' b' := hσ.1
  have hval : a'.val = (endPort hMGU δ₂ g' b').val.vertex.val := by
    have key : ∀ {j j' : Fin δ₂.presentation.graph.vertexCount} (hj : j = j')
        (x : Fin ((expansion hMGU δ₂ hi₂).vertexCount j))
        (y : Fin ((expansion hMGU δ₂ hi₂).vertexCount j')), HEq x y → x.val = y.val := by
      intro j j' hj x y hxy
      subst hj
      rw [eq_of_heq hxy]
    exact key hpart _ _ hσ.2
  have hloc :=
    expansionIsoLocal_val_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hcorr htree _ _ a' ha'
  have hocc : vertexOcc hMGU δ₁ (endVertex hMGU δ₁ g b) = vertexOcc hMGU δ₂ (endVertex hMGU δ₂ g' b') :=
    (vertexOcc_expansionIsoPart_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hcorr htree _).trans
      (congrArg (vertexOcc hMGU δ₂) hpart)
  have hk := execPort_val_eq hMGU hocc (endRay hMGU δ₁ g b).position (endRay hMGU δ₂ g' b').position
    (hloc.symm.trans hval) hp
  refine RayPort.ext ?_ ?_
  · exact (congrArg (expansionIsoPart hMGU hi₁ hi₂ F) (edgePort_vertex hMGU δ₁ g b)).trans
      (hpart.trans (edgePort_vertex hMGU δ₂ g' b').symm)
  · exact (endRay_index hMGU δ₁ g b).symm.trans (hk.trans (endRay_index hMGU δ₂ g' b'))

include hN hup hlink htree in
/-- **Corresponding ends of links come from corresponding ports**, with renaming links. -/
theorem expansionIso_port {g : Fin δ₁.presentation.graph.edgeCount} {b : Bool}
    {g' : Fin δ₂.presentation.graph.edgeCount} {b' : Bool}
    (h : mapRayPort F.vertex
        (cond b ((expansion hMGU δ₁ hi₁).presentation.leftPort ((expansion hMGU δ₁ hi₁).linkEdge g))
          ((expansion hMGU δ₁ hi₁).presentation.rightPort ((expansion hMGU δ₁ hi₁).linkEdge g))) =
      cond b' ((expansion hMGU δ₂ hi₂).presentation.leftPort ((expansion hMGU δ₂ hi₂).linkEdge g'))
        ((expansion hMGU δ₂ hi₂).presentation.rightPort ((expansion hMGU δ₂ hi₂).linkEdge g'))) :
    mapRayPort (expansionIsoVertices hMGU hi₁ hi₂ F)
        (cond b (δ₁.presentation.leftPort g) (δ₁.presentation.rightPort g)) =
      cond b' (δ₂.presentation.leftPort g') (δ₂.presentation.rightPort g') :=
  expansionIso_port_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hlink.diagramsCorrect htree h

/-- **Isomorphic expansions come from isomorphic diagrams**, over tree components:
the parts and links of the expansions correspond, each part to the part of one class,
by the identity on its vertices. -/
noncomputable def isoOfExpansions_of_diagramsCorrect :
    DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂) where
  vertex := expansionIsoVertices hMGU hi₁ hi₂ F
  edge := expansionIsoEdges hMGU hi₁ hi₂ F
  starLabel v := congrArg Subtype.val
    (vertexOcc_expansionIsoPart_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hcorr htree v)
  rayLink g := by
    have hr := F.rayLink ((expansion hMGU δ₁ hi₁).linkEdge g)
    rw [expansionIsoLink_spec hMGU hi₁ hi₂ F g] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨expansionIso_port_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hcorr htree
          (b := true) (b' := true) h1,
        expansionIso_port_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hcorr htree
          (b := false) (b' := false) h2⟩
    · exact Or.inr ⟨expansionIso_port_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hcorr htree
          (b := true) (b' := false) h1,
        expansionIso_port_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hcorr htree
          (b := false) (b' := true) h2⟩

/-- **Isomorphic expansions come from isomorphic diagrams**, over tree components, with
renaming links. -/
noncomputable def isoOfExpansions :
    DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂) :=
  isoOfExpansions_of_diagramsCorrect hMGU hi₁ hi₂ F hN hup hlink.diagramsCorrect htree

end Injective

/-! ## The expansion on classes, over tree components -/

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop} {N : Nat}

/-- **Over tree components, the expansion on classes is injective**: isomorphic
expansions come from isomorphic diagrams over `Ex_B(Φ)` (`isoOfExpansions`), when every
diagram for `B` is correct. -/
theorem expansionClass_injective_of_diagramsCorrect (hobj : Φ.Objective) (hA : OpClosed A)
    (hB : OpClosed B)
    (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B) (hnorm : Φ.Normalising B)
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) :
    Function.Injective (expansionClass hMGU hobj hA hB hdisj hren hnorm) := by
  intro D₁ D₂ h
  have h' : sourceDiagramOf (expandedDiagram hMGU D₁.onRaw D₁.onRaw_rayInjective) =
      sourceDiagramOf (expandedDiagram hMGU D₂.onRaw D₂.onRaw_rayInjective) :=
    congrArg (fun D => D.val.val) h
  obtain ⟨F⟩ := Quotient.exact h'
  apply Subtype.ext
  apply Subtype.ext
  exact D₁.onRaw_class.symm.trans
    ((sourceDiagram_eq_of_iso (isoOfExpansions_of_diagramsCorrect hMGU _ _ F hN hup hcorr htree)).trans
      D₂.onRaw_class)

/-- **Over tree components, the expansion on classes is injective**, with renaming
links. -/
theorem expansionClass_injective (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B) (hnorm : Φ.Normalising B)
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) :
    Function.Injective (expansionClass hMGU hobj hA hB hdisj hren hnorm) :=
  expansionClass_injective_of_diagramsCorrect hMGU hobj hA hB hdisj hren hnorm hN hup
    hlink.diagramsCorrect htree

/-- **Over tree components, the expansion on classes is a bijection**: injective, and
onto by #190, when every diagram for `B` is correct. Normalisation (H2) follows from
the unique partners and the correct diagrams (#202). -/
noncomputable def expansionClassBijection_of_diagramsCorrect (hobj : Φ.Objective)
    (hA : OpClosed A) (hB : OpClosed B)
    (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B) (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) :
    IndexBijection
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (rayInjectiveExecutionRaw hMGU Φ B))
        (fun p f => A p f ∨ B p f))
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) (fun p f => A p f ∨ B p f)) :=
  IndexBijection.ofBijective _
    (expansionClass_injective_of_diagramsCorrect hMGU hobj hA hB hdisj hren
      (hup.normalising_of_diagramsCorrect hN hcorr) hN hup hcorr htree)
    (expansionClass_surjective hMGU hobj hA hB hdisj hren
      (hup.normalising_of_diagramsCorrect hN hcorr))

/-- **Over tree components, the expansion on classes is a bijection**, with renaming
links. -/
noncomputable def expansionClassBijection (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B) (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) :
    IndexBijection
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (rayInjectiveExecutionRaw hMGU Φ B))
        (fun p f => A p f ∨ B p f))
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) (fun p f => A p f ∨ B p f)) :=
  expansionClassBijection_of_diagramsCorrect hMGU hobj hA hB hdisj hren hN hup
    hlink.diagramsCorrect htree

/-- **Lemma 3.17 with `Φ′ = ∅`, counting classes, over tree components**:
`Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` are equivalent presentations, multiplicities
included, when every diagram for `B` is correct. The classes correspond by the expansion,
with equal entries (#188). -/
noncomputable def rayInjectiveExecutionRaw_expansion_ofTrees_of_diagramsCorrect
    (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φ.RenamesSelected A B) (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (hcorr : Φ.DiagramsCorrect B) (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ B)
        (fun p f => A p f ∨ B p f)).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φ (fun p f => A p f ∨ B p f)) :=
  RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (expansionClassBijection_of_diagramsCorrect hMGU hobj hA hB hdisj hren hN hup hcorr htree)
    fun D => Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans
      ((rayInjectiveExecution_expansionClass hMGU hobj hA hB hdisj hren
        (hup.normalising_of_diagramsCorrect hN hcorr) D).symm.trans
          (UnorderedAlphaStar.rep_spec _).symm))

/-- **Lemma 3.17 with `Φ′ = ∅`, counting classes, over tree components**:
`Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` are equivalent presentations, multiplicities included,
with renaming links. -/
noncomputable def rayInjectiveExecutionRaw_expansion_ofTrees (hobj : Φ.Objective)
    (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φ.RenamesSelected A B) (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (hlink : Φ.RenamingLinked B) (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ B)
        (fun p f => A p f ∨ B p f)).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φ (fun p f => A p f ∨ B p f)) :=
  rayInjectiveExecutionRaw_expansion_ofTrees_of_diagramsCorrect hMGU hobj hA hB hdisj hren hN hup
    hlink.diagramsCorrect htree

/-- **The step of Thm 3.18, counting classes, over tree components**:
`Ex_A(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` are equivalent presentations, multiplicities
included, when every diagram for `B` is correct. No link of `Ex_B(Φ)` is for `B` (#176),
so `A` and `A ∪ B` link it alike (#191). -/
noncomputable def rayInjectiveExecutionRaw_stages_ofTrees_of_diagramsCorrect
    (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φ.RenamesSelected A B) (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (hcorr : Φ.DiagramsCorrect B) (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ B) A).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φ (fun p f => A p f ∨ B p f)) :=
  (rayInjectiveExecutionRaw_after hMGU hobj hA hB).symm.trans
    (rayInjectiveExecutionRaw_expansion_ofTrees_of_diagramsCorrect hMGU hobj hA hB hdisj hren hN
      hup hcorr htree)

/-- **The step of Thm 3.18, counting classes, over tree components**, with renaming
links. -/
noncomputable def rayInjectiveExecutionRaw_stages_ofTrees (hobj : Φ.Objective)
    (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φ.RenamesSelected A B) (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (hlink : Φ.RenamingLinked B) (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ B) A).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φ (fun p f => A p f ∨ B p f)) :=
  rayInjectiveExecutionRaw_stages_ofTrees_of_diagramsCorrect hMGU hobj hA hB hdisj hren hN hup
    hlink.diagramsCorrect htree

end Classes

/-! ## With a second constellation that has no ray for `B` -/

section Union

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ Φ' : RawConstellation σ} {A B : Bool → Nat → Prop} {N : Nat}

/-- **Lemma 3.17 with `Φ′`, counting classes, over tree components**: when no ray of `Φ′`
has a colour in `B`, `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′)` and `Ex_{A∪B}(Φ ⊎ Φ′)` are equivalent
presentations, multiplicities included, when every diagram over the union for `B` is
correct. Executing `Φ ⊎ Φ′` for `B` executes `Φ` and keeps `Φ′` (#195), and the tree
hypotheses are asked of the union. -/
theorem rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees_of_diagramsCorrect
    (hobj : Φ.Objective) (hobj' : Φ'.Objective) (hA : OpClosed A) (hB : OpClosed B)
    (hdisj : ∀ p f, A p f → ¬ B p f) (hren : Φ.RenamesSelected A B) (h' : Φ'.NoSelectedRay B)
    (hN : (Φ.disjointUnion Φ').SupportBelow N) (hup : (Φ.disjointUnion Φ').UniquePartners B)
    (hcorr : (Φ.disjointUnion Φ').DiagramsCorrect B)
    (htree : ∀ o : (Φ.disjointUnion Φ').Occurrence, (Φ.disjointUnion Φ').TreeComponent B N o.val) :
    (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ B).disjointUnion Φ')
        (fun p f => A p f ∨ B p f)).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') (fun p f => A p f ∨ B p f)) := by
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := fun p f => A p f ∨ B p f)
    (rayInjectiveExecutionRaw_disjointUnion_noSelectedRay hMGU h').symm
  exact ⟨e.trans (rayInjectiveExecutionRaw_expansion_ofTrees_of_diagramsCorrect hMGU
    (hobj.disjointUnion hobj') hA hB hdisj (hren.disjointUnion h') hN hup hcorr htree)⟩

/-- **Lemma 3.17 with `Φ′`, counting classes, over tree components**, with renaming links
in the union. -/
theorem rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees (hobj : Φ.Objective)
    (hobj' : Φ'.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hren : Φ.RenamesSelected A B) (h' : Φ'.NoSelectedRay B)
    (hN : (Φ.disjointUnion Φ').SupportBelow N) (hup : (Φ.disjointUnion Φ').UniquePartners B)
    (hlink : (Φ.disjointUnion Φ').RenamingLinked B)
    (htree : ∀ o : (Φ.disjointUnion Φ').Occurrence, (Φ.disjointUnion Φ').TreeComponent B N o.val) :
    (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ B).disjointUnion Φ')
        (fun p f => A p f ∨ B p f)).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') (fun p f => A p f ∨ B p f)) :=
  rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees_of_diagramsCorrect hMGU hobj hobj' hA
    hB hdisj hren h' hN hup hlink.diagramsCorrect htree

end Union

end TranscendentalSyntax.SourceStellar
