import TranscendentalSyntax.EnrichedExecutionRoundTrip
import TranscendentalSyntax.EnrichedExecutionTrees

/-!
# Enriched execution: injectivity under `Rig_pub` and HA(3)'s sufficiency (M6 of hiding adequacy)

The rest of M6 of the paper's proof of hiding adequacy (Theorem `thm:HA`), on HAP's representation
R2 of `EnrichedExecution`, with part 1's count. Under `Rig_pub(A, B)` the expansion on classes
(`HidingExpansion.expansionClass`, M4) is injective. With M5's surjection, it is then a bijection
of the classes with each entry, which gives `≃_#`: the target `HidingCountsOfRigid`. Without
`Rig_pub`, its restriction to the classes with one entry is still onto: part 1's "`|S_e| ≥ |U_e|`".

- **Port maps, back.** Diagrams moved by port maps that are isomorphic come from isomorphic
  diagrams, by the same bijections, when corresponding vertices had the same old label
  (`PresentedDiagram.PortMap.isomorphismBack`, the converse of
  `PresentedDiagram.PortMap.isomorphism`). A copy is such a move (`HidingExpansion.copyMap`: a
  presentation on the values of `X`, moved to the even indices and from `A` to `B`), so this is the
  way back from the copies to the presentations that `Rig_pub` is about.
- **The ports that carry edges at residual vertices.** For objective values meeting (W1), a ray's
  label has each selected colour that its value has (`EnrichedObject.label_colour_of_value`, and
  in a union at the even indices `EnrichedObject.union_label_colour_of_value_even`). So at a
  residual vertex of a diagram `δ′` over `Hide_A(X) ⊎ W`, the end of an edge has, on its label, a
  colour of `B` and none of `A` (`HidingRigidity.endRay_label_colour`), as no edge of `δ′` is dual
  for `A`.
- **Copies and blocks.** Isomorphic copies are copies of presentations of one class
  (`HidingRigidity.copy_class_eq`). Under `Rig_pub(A, B)`, an automorphism of a copy fixes each
  free port whose label has a colour of `B` and none of `A` (`HidingRigidity.copy_port_fixed`,
  `HidingRigidity.copyBlock_port_rigid`). A block's vertices are at indices of its star's parity
  (`HidingRigidity.block_vertex_mod`), so isomorphic blocks are at one star
  (`HidingRigidity.block_occ_eq`); under `Rig_pub(A, B)`, an isomorphism of the blocks at one star
  keeps the positions whose labels have a colour of `B` and none of `A`
  (`HidingRigidity.block_port_rigid`).
- **Isomorphic expansions come from isomorphic diagrams.** An isomorphism `F` of the expansions of
  `δ′₁` and `δ′₂` (gluings, `HidingRigidity.expansionGluing`) keeps the edges dual for `A`, whose
  components are the blocks. So it maps blocks onto blocks (`HidingRigidity.vertexPart_iso_iff`),
  the edges of blocks to edges of blocks (`HidingRigidity.embedEdge_iso`) and links to links
  (`HidingRigidity.linkEdge_iso`). This gives bijections of the vertices and of the edges of `δ′₁`
  and `δ′₂` (`HidingRigidity.vertexMap`, `HidingRigidity.edgeMap`), and isomorphisms of the blocks
  at corresponding vertices (`HidingRigidity.blockIso`, `HidingRigidity.embed_blockIso`), which are
  at one star (`HidingRigidity.occ_eq`). Under `Rig_pub(A, B)`, corresponding ends of links are at
  one position (`HidingRigidity.position_eq`, `HidingRigidity.port_iso`, through
  `BlockExpansion.linkPort_eq`), so `δ′₁ ≅ δ′₂` (`HidingRigidity.isoOfExpansions`).
- **Injectivity.** Under `Rig_pub(A, B)`, the expansion on classes is injective
  (`HidingRigidity.expansionClass_injective`): two classes with one expansion have isomorphic
  representatives.
- **Counts.** A map of classes that keeps entries restricts to the classes with each entry
  (`EnrichedClass.restrictEntry`; for the expansion, `HidingRigidity.expansionClassWithEntry`).
  The restriction of an injective map is injective, and that of a map onto is onto
  (`EnrichedClass.restrictEntry_injective`, `EnrichedClass.restrictEntry_surjective`). So an
  entry-preserving bijection of classes gives `CountsAgree`
  (`EnrichedObject.countsAgree_of_bijective`). For the expansion, the restriction is onto
  (`hidingExpansionSurjectivePerEntry`), injective under `Rig_pub(A, B)`
  (`HidingRigidity.expansionClassWithEntry_injective`), so a bijection
  (`hidingExpansionBijectivePerEntry`), and `HidingCountsOfRigid` holds (`hidingCountsOfRigid`).
- **Trees and finitely many classes.** When every class of `Cl_A(X)` is a tree, or `Cl_A(X)` is
  finite, `Rig_pub(A, B)` holds (M6's first part: `EnrichedObject.rigPub_of_trees`,
  `EnrichedObject.rigPub_of_finiteClasses`), so the counts agree against every such `W`
  (`hidingCountsOfTrees`, `hidingCountsOfFinite`): finitely many hidden classes keep
  multiplicities.
- **The targets**, each proved by the theorem of the same name in lower case:
  `HidingRigidity.ExpansionClassInjective`, `HidingExpansionSurjectivePerEntry` and
  `HidingExpansionBijectivePerEntry`; and the statements module's `HidingCountsOfRigid`.
- **Lemmas about the library's notions**, for their owners:
  `PresentedDiagram.PortMap.isomorphismBack`, `EnrichedObject.label_colour_of_value`,
  `EnrichedObject.union_label_colour_of_value_even`, `EnrichedClass.restrictEntry`,
  `EnrichedClass.restrictEntry_injective`, `EnrichedClass.restrictEntry_surjective` and
  `EnrichedObject.countsAgree_of_bijective`.

**Source contract.** `ExpansionClassInjective` is the "if" of Theorem `thm:HA`(3)'s "`exp` is
injective for every such `W` if and only if `Rig_pub(A, B)` holds", by the proof's "Fibres"
paragraph, "an isomorphism `ψ : exp(δ′₁) → exp(δ′₂)` preserves labels, hence the colours of edges,
so it maps `A`-components to `A`-components, that is, copies to copies of the same `δ_κ`; on each
copy it is an automorphism `α_v`, and it induces an isomorphism from `δ′^α₁` to `δ′₂`", and the
"Rigidity" paragraph's sufficiency, "At a residual vertex of `δ′`, only ports with a colour in
`B ∖ A` can carry an edge [...] If every `α_v` fixes these ports, then `δ′^α = δ′`, which gives
sufficiency". `endRay_label_colour` is that first sentence. `vertexPart_iso_iff` to `occ_eq` are
`ψ` on the `A`-components, with edges read on values (reading R-edge). `copy_port_fixed` to
`position_eq` are "every `α_v` fixes these ports", and `isoOfExpansions` is the induced
isomorphism, with no reattachment, since `δ′^α = δ′`. `HidingCountsOfRigid` is (3)'s "So
`Rig_pub(A, B)` gives `≃_#` against every such `W`", and `HidingExpansionBijectivePerEntry` the
same for the named map. `hidingCountsOfTrees` and `hidingCountsOfFinite` are (3)'s "This is the
case when every class in `Cl_A(X)` is a tree, in particular when `Cl_A(X)` is finite", followed
by its "So". `HidingExpansionSurjectivePerEntry` is part 1's "`|S_e| ≥ |U_e|` for every
entry `e`", in the design's reading R-count: `≃_#` is a bijection of the classes with each entry,
and `|S_e| ≥ |U_e|` the restriction of the surjection `exp`. `isomorphismBack`, the restriction to
one entry and `countsAgree_of_bijective` are no step of the paper.

**Hypotheses.** Of HA's hypotheses (`HidingHypotheses`), the results use:
- the lemmas about the library's notions: none, but their own: the label lemmas ask objective
  values and (W1) for the object, and use only (W1)'s head colour;
- `endRay_label_colour`: objective values and (W1) for `X`, `OpClosed A`, and `W` avoiding `A`.
  `OpClosed A` is what excludes a colour of `A` on the label of an edge's end: were there one, the
  partner, of the opposite colour, would make the edge dual for `A`. `Rig_pub` fixes only the ports
  with a colour of `B` and none of `A`, where T1's (Rig) fixes every free port, so this is needed
  here and was not there;
- the copies and blocks: `A ⊆ B`, along which the copies move; `copy_port_fixed`,
  `copyBlock_port_rigid` and `block_port_rigid` also `Rig_pub(A, B)`;
- the isomorphisms: objective values and (W1) for `X` and `W` avoiding `A`, through M4's
  `HidingExpansion.expansionAComponents` and `HidingExpansion.expansion_not_partEdge_linkEdge`;
  `position_eq` also `Rig_pub(A, B)`, and `port_iso` and `isoOfExpansions` also `OpClosed A`;
- injectivity (`HidingRigidity.expansionClass_injective`,
  `HidingRigidity.expansionClassWithEntry_injective`): objective values and (W1) for `X`,
  `OpClosed A`, `A ⊆ B`, `W` avoiding `A`, and `Rig_pub(A, B)`; of `HidingHypotheses`, the fields
  `objective`, `wellLabelled`, `opClosed_left`, `subset` and `avoids`;
- onto per entry (`hidingExpansionSurjectivePerEntry`): those of M5's onto, the same five fields
  and `contextObjective`;
- the bijection per entry and `HidingCountsOfRigid`: those six fields and `Rig_pub(A, B)`. They do
  not use (W1) for `W` (`contextWellLabelled`), the objective templates of `X` and `W`
  (`supportObjective`, `contextSupportObjective`), or `OpClosed B` (`opClosed_right`);
- `hidingCountsOfTrees` and `hidingCountsOfFinite`: the same six fields, with trees or finitely
  many classes in place of `Rig_pub(A, B)`.

**Not claimed.** The "only if" of `thm:HA`(3), that is the necessity of `Rig_pub` and its probe
context; reattachments, the fibres of `exp` and part 2 (`≃_#` exactly under injectivity over the
finite entries); the finiteness of automorphism groups; that `exp` is injective without
`Rig_pub`; any cardinality, as `|S_e| ≥ |U_e|` is read as a surjection.

**Choices.** Where the brief was silent:
- `ExpansionClassInjective` takes the hypotheses one by one, as M5's `ExpansionClassOnto`, to
  record which injectivity uses.
- The statements per entry are about the named map's restriction
  (`HidingRigidity.expansionClassWithEntry`), not about some map. `HidingExpansionBijectivePerEntry`
  records the bijection per entry for the named map, which `HidingCountsOfRigid`, asking for some
  bijection, does not.
- The way back from a copy to its presentation is one lemma about port maps
  (`PresentedDiagram.PortMap.isomorphismBack`), not an inverse of the move to even indices and one
  of the move from `A` to `B`: an isomorphism mentions only graphs, labels and ports, which a port
  map keeps.
- `Rig_pub` is applied to the presentation on the values of `X` that a copy moves
  (`DiagramOver.onRaw`); its form for every presentation makes any presentation of the class do.
- Isomorphic blocks at residuals are told apart by their classes' codes
  (`HidingExpansion.two_mul_hiddenClass_natCode`), and blocks at stars of `W` by the index of their
  one vertex.
- `countsAgree_of_bijective` is stated for any two enriched objects, as the counts' counterpart of
  `hidingEntriesAgree_of_surjective`.

**`Classical.choice`.** Every declaration about classes, `Hide_A`, copies, blocks or expansions
depends on it: hiding's chosen presentations, the blocks' chosen free rays, classes'
`SourceDiagram.correct2022`, `DiagramOver.onRaw`'s chosen renaming, and entries. So do
`EnrichedClass.restrictEntry` and its two lemmas, through entries. One declaration chooses:
`EnrichedObject.countsAgree_of_bijective` takes each restriction's inverse from the library's
`IndexBijection.ofBijective`, which chooses it; `hidingCountsOfRigid` uses it. Three do not
depend on choice: `PresentedDiagram.PortMap.isomorphismBack`, `EnrichedObject.label_colour_of_value`
and `EnrichedObject.union_label_colour_of_value_even`. No proof here calls a choice principle
itself.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the results are original (M6 of hiding
adequacy, #58 records 7540076431 and 7545856257).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The classes with one entry -/

namespace EnrichedClass

variable {Y Z : EnrichedObject σ} {B : Bool → Nat → Prop}

/-- **A map of classes that keeps entries, restricted to the classes with one entry**: for the
expansion on classes, the paper's `S_e → U_e`. -/
def restrictEntry (f : EnrichedClass Y B → EnrichedClass Z B)
    (hf : ∀ κ s, (f κ).HasEntry s ↔ κ.HasEntry s) (s : UnorderedAlphaStar σ)
    (κ : {κ : EnrichedClass Y B // κ.HasEntry s}) : {κ : EnrichedClass Z B // κ.HasEntry s} :=
  ⟨f κ.val, (hf κ.val s).mpr κ.property⟩

end EnrichedClass

namespace HidingRigidity

/-- **The expansion on classes, restricted to the classes with entry `e`**: `S_e → U_e`
(`EnrichedClass.restrictEntry`), as it keeps entries (`HidingExpansion.expansionClass_entries`). -/
noncomputable abbrev expansionClassWithEntry (X W : EnrichedObject σ)
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}
    (hAB : ∀ p f, A p f → B p f) (s : UnorderedAlphaStar σ) :
    {κ : EnrichedClass ((X.hide hMGU A).union W) B // κ.HasEntry s} →
      {κ : EnrichedClass (X.union W) B // κ.HasEntry s} :=
  EnrichedClass.restrictEntry (HidingExpansion.expansionClass X W hMGU hAB)
    (fun κ => (HidingExpansion.expansionClass_entries X W hMGU hAB κ).1) s

/-! ## The targets -/

/-- **Target, the expansion on classes is injective under `Rig_pub(A, B)`** (HA(3)'s sufficiency,
"If every `α_v` fixes these ports, then `δ′^α = δ′`, which gives sufficiency", with the Fibres
paragraph's "an isomorphism `ψ : exp(δ′₁) → exp(δ′₂)` [...] maps `A`-components to
`A`-components, that is, copies to copies of the same `δ_κ`; on each copy it is an automorphism
`α_v`, and it induces an isomorphism from `δ′^α₁` to `δ′₂`"): for `X` with objective values
meeting (W1), `A` closed under `op` and contained in `B`, `W` avoiding `A`, and `Rig_pub(A, B)`,
two classes of `S = Cl_B(Hide_A(X) ⊎ W)` with one expansion are equal. The hypotheses one by
one, as M5's `HidingRoundTrip.ExpansionClassOnto` takes them. -/
def ExpansionClassInjective : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (hAB : ∀ p f, A p f → B p f),
    X.values.Objective → X.WellLabelled → OpClosed A → W.Avoids A → X.RigPub A B →
      Function.Injective (HidingExpansion.expansionClass X W hMGU hAB)

end HidingRigidity

/-- **Target, part 1's "`|S_e| ≥ |U_e|` for every entry `e`"** (Theorem `thm:HA`(1)), in the
design's reading R-count: under HA's hypotheses, for every entry `e`, the expansion on classes
restricted to the classes with entry `e` (`HidingRigidity.expansionClassWithEntry`) is onto. -/
def HidingExpansionSurjectivePerEntry : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop} (hyp : HidingHypotheses X W A B)
    (s : UnorderedAlphaStar σ),
    Function.Surjective (HidingRigidity.expansionClassWithEntry X W hMGU hyp.subset s)

/-- **Target, the bijection per entry under `Rig_pub(A, B)`** (HA(3)'s "So `Rig_pub(A, B)` gives
`≃_#` against every such `W`", for the named map): under HA's hypotheses and `Rig_pub(A, B)`, for
every entry `e`, the expansion on classes restricted to the classes with entry `e` is a bijection
`S_e → U_e`. `HidingCountsOfRigid` asks for some bijection. -/
def HidingExpansionBijectivePerEntry : Prop :=
  ∀ {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop} (hyp : HidingHypotheses X W A B),
    X.RigPub A B → ∀ s : UnorderedAlphaStar σ,
      Function.Injective (HidingRigidity.expansionClassWithEntry X W hMGU hyp.subset s) ∧
        Function.Surjective (HidingRigidity.expansionClassWithEntry X W hMGU hyp.subset s)

/-! ## Port maps, back -/

namespace PresentedDiagram.PortMap

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {δ ε : PresentedDiagram R S}

/-- **Moved diagrams that are isomorphic come from isomorphic diagrams**, by the same bijections,
when corresponding vertices had the same old label: the converse of `PortMap.isomorphism`. An
isomorphism mentions only labels and ports, and a port map keeps the graph and the ports
(`PortMap.leftPort`, `PortMap.rightPort`). -/
def isomorphismBack (m : δ.PortMap R' S') (m' : ε.PortMap R' S')
    (f : DiagramOverIsomorphism (presentedDiagramOver m.diagram) (presentedDiagramOver m'.diagram))
    (hlabel : ∀ v, δ.presentation.map.vertex v = ε.presentation.map.vertex (f.vertex.forward v)) :
    DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε) where
  vertex := f.vertex
  edge := f.edge
  starLabel := hlabel
  rayLink e := by
    have h := f.rayLink e
    rw [m.leftPort e, m.rightPort e, m'.leftPort (f.edge.forward e),
      m'.rightPort (f.edge.forward e)] at h
    exact h

end PresentedDiagram.PortMap

/-! ## Labels with the colours of their values -/

namespace EnrichedObject

variable (X W : EnrichedObject σ)

/-- **The label of a ray whose value has a colour of `S` has that colour**, for objective values
meeting (W1): the value is a colour of `S` applied to plain arguments
(`ObjectiveRay.selected_head`), and (W1) gives its label the same colour at the head
(`Term.eq_app_of_headColour`). Only the head-colour part of (W1) is used. -/
theorem label_colour_of_value (hobj : X.values.Objective) (hwl : X.WellLabelled)
    {S : Bool → Nat → Prop} {i : Nat} (r : IndexedRay X.values i)
    (h : HasSelectedColour S r.value) : HasSelectedColour S (X.label i r.index.val) := by
  obtain ⟨p, f, hf, args, heq, -, hp⟩ := (hobj r).selected_head h
  have hh := (hwl r).1
  rw [heq] at hh
  obtain ⟨hf', args', heq'⟩ := Term.eq_app_of_headColour hh.symm
  rw [heq']
  exact Or.inl hp

/-- **So does the label of such a ray of `X ⊎ W` at an even index**, a ray of `X`
(`EnrichedObject.union_ray_cases`), whatever `W` is. -/
theorem union_label_colour_of_value_even (hobj : X.values.Objective) (hwl : X.WellLabelled)
    {S : Bool → Nat → Prop} {k : Nat} (hk : k % 2 = 0) (r : IndexedRay (X.union W).values k)
    (h : HasSelectedColour S r.value) : HasSelectedColour S ((X.union W).label k r.index.val) := by
  rcases X.union_ray_cases W r with ⟨-, r', hv, hpos⟩ | ⟨hk', -⟩
  · rw [X.union_label_of_even W hk, ← hpos]
    rw [← hv] at h
    exact X.label_colour_of_value hobj hwl r' h
  · exact absurd (hk.symm.trans hk') Nat.zero_ne_one

end EnrichedObject

namespace HidingRigidity

/-! ## The ports that carry edges at residual vertices -/

section Ports

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}

/-- **At a residual vertex of `δ′`, a port that carries an edge has a colour of `B` and none of
`A`, on its label** (the Rigidity paragraph's "At a residual vertex of `δ′`, only ports with a
colour in `B ∖ A` can carry an edge"): the edge's two rays are dual for `B`, so the ray at the
end has a colour of `B`, which its label has (`EnrichedObject.union_label_colour_of_value_even`,
as `Hide_A(X)` has objective values meeting (W1): `EnrichedObject.hide_objective`,
`EnrichedObject.hide_wellLabelled`); and were the label coloured in `A`, the two rays would be dual
for `A` (`EnrichedObject.union_dual_of_label_colour`, with `A` closed under `op`), which no edge of
`δ′` is (`EnrichedObject.hideUnionEdgesNotDual`). -/
theorem endRay_label_colour (hobj : X.values.Objective) (hwl : X.WellLabelled) (hA : OpClosed A)
    (hW : W.Avoids A) (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (g : Fin δ.presentation.graph.edgeCount) (b : Bool)
    (heven : δ.presentation.map.vertex (BlockExpansion.endVertex δ g b) % 2 = 0) :
    HasSelectedColour B (((X.hide hMGU A).union W).label
        (δ.presentation.map.vertex (BlockExpansion.endVertex δ g b))
        (BlockExpansion.endRay δ g b).index.val) ∧
      ¬ HasSelectedColour A (((X.hide hMGU A).union W).label
        (δ.presentation.map.vertex (BlockExpansion.endVertex δ g b))
        (BlockExpansion.endRay δ g b).index.val) := by
  have hd : Dual B (BlockExpansion.endRay δ g true).value
      (BlockExpansion.endRay δ g false).value :=
    (δ.presentation.map.edge g).dual
  have hnd : ¬ Dual A (BlockExpansion.endRay δ g true).value
      (BlockExpansion.endRay δ g false).value :=
    EnrichedObject.hideUnionEdgesNotDual hMGU X W A B (presentedDiagramOver δ) g hobj hwl hW
  have hho : (X.hide hMGU A).values.Objective := X.hide_objective hMGU A hobj
  have hhw : (X.hide hMGU A).WellLabelled := X.hide_wellLabelled hMGU A hwl
  cases b
  · exact ⟨(X.hide hMGU A).union_label_colour_of_value_even W hho hhw heven _ hd.2.1,
      fun h => hnd ((X.hide hMGU A).union_dual_of_label_colour W hho hhw hA hW _ _ hd.symm h).symm⟩
  · exact ⟨(X.hide hMGU A).union_label_colour_of_value_even W hho hhw heven _ hd.1,
      fun h => hnd ((X.hide hMGU A).union_dual_of_label_colour W hho hhw hA hW _ _ hd h)⟩

end Ports

/-! ## Copies under `Rig_pub` -/

section Copies

variable (X W : EnrichedObject σ) {A B : Bool → Nat → Prop} (hAB : ∀ p f, A p f → B p f)

/-- **Isomorphic copies are copies of presentations of one class**: moved back
(`PresentedDiagram.PortMap.isomorphismBack`, as a copy's star indices are twice its
presentation's), the isomorphism is one of the presentations on the values of `X`, which present
the two classes (`DiagramOver.onRaw_class`). -/
theorem copy_class_eq {κ₁ κ₂ : EnrichedClass X A} (P₁ : κ₁.Presentation) (P₂ : κ₂.Presentation)
    (α : DiagramOverIsomorphism (presentedDiagramOver (HidingExpansion.copyMap X W hAB P₁).diagram)
      (presentedDiagramOver (HidingExpansion.copyMap X W hAB P₂).diagram)) : κ₁ = κ₂ := by
  have hlabel : ∀ v, P₁.diagram.onRaw.presentation.map.vertex v =
      P₂.diagram.onRaw.presentation.map.vertex (α.vertex.forward v) := fun v => by
    have h2 : 2 * P₁.diagram.onRaw.presentation.map.vertex v =
        2 * P₂.diagram.onRaw.presentation.map.vertex (α.vertex.forward v) := α.starLabel v
    omega
  exact Subtype.ext (Subtype.ext
    (((DiagramOver.onRaw_class P₁.diagram).trans P₁.represents).symm.trans
      ((sourceDiagram_eq_of_iso ((HidingExpansion.copyMap X W hAB P₁).isomorphismBack
        (HidingExpansion.copyMap X W hAB P₂) α hlabel)).trans
        ((DiagramOver.onRaw_class P₂.diagram).trans P₂.represents))))

/-- **Under `Rig_pub(A, B)`, an automorphism of a copy fixes each free port whose label has a
colour of `B` and none of `A`**: moved back (`PresentedDiagram.PortMap.isomorphismBack`), it is
an automorphism of a presentation of a class of `X` for `A` on the values of `X`
(`DiagramOver.onRaw_class`), with the same free ports (`PresentedDiagram.PortMap.freePort_iff`),
whose labels are the copy's (`EnrichedObject.union_label_even`). -/
theorem copy_port_fixed (hRig : X.RigPub A B) {κ : EnrichedClass X A} (P : κ.Presentation)
    (α : DiagramOverIsomorphism (presentedDiagramOver (HidingExpansion.copyMap X W hAB P).diagram)
      (presentedDiagramOver (HidingExpansion.copyMap X W hAB P).diagram))
    (q : {p // FreePort (presentedDiagramOver (HidingExpansion.copyMap X W hAB P).diagram) p})
    (hB : HasSelectedColour B ((X.union W).label
      ((HidingExpansion.copyMap X W hAB P).map.vertex q.val.vertex) q.val.position))
    (hA : ¬ HasSelectedColour A ((X.union W).label
      ((HidingExpansion.copyMap X W hAB P).map.vertex q.val.vertex) q.val.position)) :
    mapRayPort α.vertex q.val = q.val := by
  have hlabel : ∀ v, P.diagram.onRaw.presentation.map.vertex v =
      P.diagram.onRaw.presentation.map.vertex (α.vertex.forward v) := fun v => by
    have h2 : 2 * P.diagram.onRaw.presentation.map.vertex v =
        2 * P.diagram.onRaw.presentation.map.vertex (α.vertex.forward v) := α.starLabel v
    omega
  have hl : (X.union W).label ((HidingExpansion.copyMap X W hAB P).map.vertex q.val.vertex)
      q.val.position = X.portLabel (presentedDiagramOver P.diagram.onRaw) q.val :=
    X.union_label_even W (P.diagram.onRaw.presentation.map.vertex q.val.vertex) q.val.position
  rw [hl] at hB hA
  exact hRig κ (presentedDiagramOver P.diagram.onRaw)
    ((DiagramOver.onRaw_class P.diagram).trans P.represents)
    ((HidingExpansion.copyMap X W hAB P).isomorphismBack (HidingExpansion.copyMap X W hAB P) α
      hlabel)
    q.val (((HidingExpansion.copyMap X W hAB P).freePort_iff q.val).mp q.property) hB hA

/-- **Under `Rig_pub(A, B)`, an automorphism of the block of a copy keeps each position of the
residual whose free port has a colour of `B` and none of `A`**: that free port is fixed
(`copy_port_fixed`), and the positions are the block's free ports (`StarBlock.port`). -/
theorem copyBlock_port_rigid (hRig : X.RigPub A B) {κ : EnrichedClass X A} (P : κ.Presentation)
    {t : RawStar σ} (ht : t = P.residual.values)
    (α : DiagramOverIsomorphism
      (presentedDiagramOver ((HidingExpansion.copyBlock X W hAB P).cast ht).diagram)
      (presentedDiagramOver ((HidingExpansion.copyBlock X W hAB P).cast ht).diagram))
    (k₁ k₂ : Fin t.1)
    (hcol : HasSelectedColour B ((X.union W).label
        (((HidingExpansion.copyBlock X W hAB P).cast ht).diagram.presentation.map.vertex
          (((HidingExpansion.copyBlock X W hAB P).cast ht).port.forward k₁).val.vertex)
        (((HidingExpansion.copyBlock X W hAB P).cast ht).port.forward k₁).val.position) ∧
      ¬ HasSelectedColour A ((X.union W).label
        (((HidingExpansion.copyBlock X W hAB P).cast ht).diagram.presentation.map.vertex
          (((HidingExpansion.copyBlock X W hAB P).cast ht).port.forward k₁).val.vertex)
        (((HidingExpansion.copyBlock X W hAB P).cast ht).port.forward k₁).val.position))
    (h : mapRayPort α.vertex (((HidingExpansion.copyBlock X W hAB P).cast ht).port.forward k₁).val =
      (((HidingExpansion.copyBlock X W hAB P).cast ht).port.forward k₂).val) :
    k₁ = k₂ := by
  have hfix := copy_port_fixed X W hAB hRig P α
    (((HidingExpansion.copyBlock X W hAB P).cast ht).port.forward k₁) hcol.1 hcol.2
  exact ((HidingExpansion.copyBlock X W hAB P).cast ht).port.forward_injective
    (Subtype.ext (hfix.symm.trans h))

end Copies

/-! ## Blocks -/

section Blocks

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}
  (hAB : ∀ p f, A p f → B p f)

/-- **A block's vertices are at indices of its star's parity**: a copy's at twice its
presentation's, the one vertex at a star of `W` at that star's index. -/
theorem block_vertex_mod (o : ((X.hide hMGU A).union W).values.Occurrence)
    (a : Fin (HidingExpansion.block X W hMGU hAB o).diagram.presentation.graph.vertexCount) :
    (HidingExpansion.block X W hMGU hAB o).diagram.presentation.map.vertex a % 2 = o.val % 2 := by
  rcases Nat.mod_two_eq_zero_or_one o.val with h | h
  · revert a
    rw [HidingExpansion.block_even X W hMGU hAB o h]
    intro a
    show 2 * _ % 2 = o.val % 2
    omega
  · revert a
    rw [HidingExpansion.block_odd X W hMGU hAB o h]
    intro a
    rfl

/-- **Isomorphic blocks are at one star** (the Fibres paragraph's "copies to copies of the same
`δ_κ`"): their vertices' indices have one parity (`block_vertex_mod`); two copies are of one class
(`copy_class_eq`), whose code gives the index (`HidingExpansion.two_mul_hiddenClass_natCode`); and
a one-vertex block is at its star's index. -/
theorem block_occ_eq {o₁ o₂ : ((X.hide hMGU A).union W).values.Occurrence}
    (α : DiagramOverIsomorphism
      (presentedDiagramOver (HidingExpansion.block X W hMGU hAB o₁).diagram)
      (presentedDiagramOver (HidingExpansion.block X W hMGU hAB o₂).diagram)) : o₁ = o₂ := by
  have a₀ : Fin (HidingExpansion.block X W hMGU hAB o₁).diagram.presentation.graph.vertexCount :=
    ⟨0, (HidingExpansion.block X W hMGU hAB o₁).diagram.connected.1⟩
  have hpar : o₁.val % 2 = o₂.val % 2 :=
    (block_vertex_mod X W hMGU hAB o₁ a₀).symm.trans ((congrArg (· % 2) (α.starLabel a₀)).trans
      (block_vertex_mod X W hMGU hAB o₂ _))
  rcases Nat.mod_two_eq_zero_or_one o₁.val with h₁ | h₁
  · have h₂ : o₂.val % 2 = 0 := by omega
    clear hpar a₀
    revert α
    rw [HidingExpansion.block_even X W hMGU hAB o₁ h₁,
      HidingExpansion.block_even X W hMGU hAB o₂ h₂]
    intro α
    have hκ := copy_class_eq X W hAB
      ((HidingExpansion.hiddenClass X W hMGU o₁ h₁).chosenPresentation hMGU)
      ((HidingExpansion.hiddenClass X W hMGU o₂ h₂).chosenPresentation hMGU) α
    exact Subtype.ext ((HidingExpansion.two_mul_hiddenClass_natCode X W hMGU o₁ h₁).symm.trans
      ((congrArg (fun κ : EnrichedClass X A => 2 * κ.val.val.natCode) hκ).trans
        (HidingExpansion.two_mul_hiddenClass_natCode X W hMGU o₂ h₂)))
  · have h₂ : o₂.val % 2 = 1 := by omega
    have e₁ : ∀ a, (HidingExpansion.block X W hMGU hAB o₁).diagram.presentation.map.vertex a =
        o₁.val := by
      rw [HidingExpansion.block_odd X W hMGU hAB o₁ h₁]
      intro _
      rfl
    have e₂ : ∀ a, (HidingExpansion.block X W hMGU hAB o₂).diagram.presentation.map.vertex a =
        o₂.val := by
      rw [HidingExpansion.block_odd X W hMGU hAB o₂ h₂]
      intro _
      rfl
    exact Subtype.ext ((e₁ a₀).symm.trans ((α.starLabel a₀).trans (e₂ _)))

/-- **Under `Rig_pub(A, B)`, an isomorphism of the blocks at one star keeps each position whose
label has a colour of `B` and none of `A` at a residual**: at a residual the block is the copy of
its class's chosen presentation (`HidingExpansion.block_even`), whose free ports have the
residual's labels (`HidingExpansion.block_label`), so `copyBlock_port_rigid` applies; at a star
of `W`, the free port at a position is that position of the one vertex. -/
theorem block_port_rigid (hRig : X.RigPub A B)
    {o₁ o₂ : ((X.hide hMGU A).union W).values.Occurrence} (ho : o₁ = o₂)
    (α : DiagramOverIsomorphism
      (presentedDiagramOver (HidingExpansion.block X W hMGU hAB o₁).diagram)
      (presentedDiagramOver (HidingExpansion.block X W hMGU hAB o₂).diagram))
    (k₁ : Fin (((X.hide hMGU A).union W).values.starAt o₁).1)
    (k₂ : Fin (((X.hide hMGU A).union W).values.starAt o₂).1)
    (hcol : o₁.val % 2 = 0 →
      HasSelectedColour B (((X.hide hMGU A).union W).label o₁.val k₁.val) ∧
        ¬ HasSelectedColour A (((X.hide hMGU A).union W).label o₁.val k₁.val))
    (h : mapRayPort α.vertex ((HidingExpansion.block X W hMGU hAB o₁).port.forward k₁).val =
      ((HidingExpansion.block X W hMGU hAB o₂).port.forward k₂).val) :
    k₁.val = k₂.val := by
  subst ho
  rcases Nat.mod_two_eq_zero_or_one o₁.val with hpar | hpar
  · have hc := hcol hpar
    rw [← HidingExpansion.block_label X W hMGU hAB o₁ k₁] at hc
    clear hcol
    revert hc h α
    rw [HidingExpansion.block_even X W hMGU hAB o₁ hpar]
    intro α h hc
    exact congrArg Fin.val (copyBlock_port_rigid X W hAB hRig _ _ α k₁ k₂ hc h)
  · have hp0 := congrArg RayPort.position h
    have hp : ((HidingExpansion.block X W hMGU hAB o₁).port.forward k₁).val.position =
        ((HidingExpansion.block X W hMGU hAB o₁).port.forward k₂).val.position :=
      hp0
    clear hp0 h α hcol
    revert hp
    rw [HidingExpansion.block_odd X W hMGU hAB o₁ hpar]
    exact id

end Blocks

/-! ## Isomorphic expansions come from isomorphic diagrams, under `Rig_pub` -/

section Isomorphisms

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}
  (hAB : ∀ p f, A p f → B p f)

/-- The expansion of a diagram, as a gluing (`BlockExpansion.gluing`). -/
noncomputable abbrev expansionGluing (δ : PresentedDiagram ((X.hide hMGU A).union W).values B)
    (hi : DiagramRayInjective (presentedDiagramOver δ)) : Gluing (X.union W).values B B :=
  BlockExpansion.gluing (HidingExpansion.block X W hMGU hAB) δ hi

variable {δ₁ δ₂ : PresentedDiagram ((X.hide hMGU A).union W).values B}
  {hi₁ : DiagramRayInjective (presentedDiagramOver δ₁)}
  {hi₂ : DiagramRayInjective (presentedDiagramOver δ₂)}
  (F : DiagramOverIsomorphism
    (presentedDiagramOver (HidingExpansion.expansion X W hMGU hAB δ₁ hi₁))
    (presentedDiagramOver (HidingExpansion.expansion X W hMGU hAB δ₂ hi₂)))

/-- **An isomorphism of expansions maps blocks to blocks** (the Fibres paragraph's "it maps
`A`-components to `A`-components"): it keeps the edges dual for `A`
(`DiagramOver.dualPredicate_iso`), whose components are the blocks
(`HidingExpansion.expansionAComponents`), for `X` with objective values meeting (W1) and `W`
avoiding `A`. -/
theorem vertexPart_iso_iff (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A)
    (x y : Fin (expansionGluing X W hMGU hAB δ₁ hi₁).graph.vertexCount) :
    (expansionGluing X W hMGU hAB δ₂ hi₂).vertexPart (F.vertex.forward x) =
        (expansionGluing X W hMGU hAB δ₂ hi₂).vertexPart (F.vertex.forward y) ↔
      (expansionGluing X W hMGU hAB δ₁ hi₁).vertexPart x =
        (expansionGluing X W hMGU hAB δ₁ hi₁).vertexPart y :=
  (HidingExpansion.expansionAComponents hMGU X W A B hAB δ₂ hi₂ hobj hwl hW
      (F.vertex.forward x) (F.vertex.forward y)).symm.trans
    ((((presentedDiagramOver (HidingExpansion.expansion X W hMGU hAB δ₁ hi₁)).dualPredicate
        A).partOf_iso_iff F
      ((presentedDiagramOver (HidingExpansion.expansion X W hMGU hAB δ₂ hi₂)).dualPredicate A)
      (DiagramOver.dualPredicate_iso A F) x y).trans
      (HidingExpansion.expansionAComponents hMGU X W A B hAB δ₁ hi₁ hobj hwl hW x y))

/-- **It sends the edges of the blocks to edges of blocks**: they are dual for `A`
(`HidingExpansion.expansion_partEdge_embedEdge`), which it keeps, and no link is
(`HidingExpansion.expansion_not_partEdge_linkEdge`). -/
theorem embedEdge_iso (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A)
    (v : Fin δ₁.presentation.graph.vertexCount)
    (f : Fin ((expansionGluing X W hMGU hAB δ₁ hi₁).edgeCount v)) :
    ∃ w f', F.edge.forward ((expansionGluing X W hMGU hAB δ₁ hi₁).embedEdge v f) =
      (expansionGluing X W hMGU hAB δ₂ hi₂).embedEdge w f' := by
  rcases (expansionGluing X W hMGU hAB δ₂ hi₂).edge_cases
      (F.edge.forward ((expansionGluing X W hMGU hAB δ₁ hi₁).embedEdge v f)) with
    ⟨w, f', h⟩ | ⟨g, h⟩
  · exact ⟨w, f', h⟩
  · exfalso
    have hin := (DiagramOver.dualPredicate_iso A F
      ((expansionGluing X W hMGU hAB δ₁ hi₁).embedEdge v f)).mp
      (HidingExpansion.expansion_partEdge_embedEdge X W hMGU hAB δ₁ hi₁ v f)
    rw [h] at hin
    exact HidingExpansion.expansion_not_partEdge_linkEdge X W hMGU hAB δ₂ hi₂ hobj hwl hW g hin

/-- **And the links to links.** -/
theorem linkEdge_iso (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A)
    (g : Fin δ₁.presentation.graph.edgeCount) :
    ∃ g', F.edge.forward ((expansionGluing X W hMGU hAB δ₁ hi₁).linkEdge g) =
      (expansionGluing X W hMGU hAB δ₂ hi₂).linkEdge g' := by
  rcases (expansionGluing X W hMGU hAB δ₂ hi₂).edge_cases
      (F.edge.forward ((expansionGluing X W hMGU hAB δ₁ hi₁).linkEdge g)) with
    ⟨w, f, h⟩ | ⟨g', h⟩
  · exfalso
    have hin : ((presentedDiagramOver (HidingExpansion.expansion X W hMGU hAB δ₂ hi₂)).dualPredicate
        A).inPart (F.edge.forward ((expansionGluing X W hMGU hAB δ₁ hi₁).linkEdge g)) := by
      rw [h]
      exact HidingExpansion.expansion_partEdge_embedEdge X W hMGU hAB δ₂ hi₂ w f
    exact HidingExpansion.expansion_not_partEdge_linkEdge X W hMGU hAB δ₁ hi₁ hobj hwl hW g
      ((DiagramOver.dualPredicate_iso A F _).mpr hin)
  · exact ⟨g', h⟩

/-- **The vertices of the two diagrams correspond**: the block at a vertex of the first goes onto
the block at a vertex of the second (`Gluing.isoParts`). -/
noncomputable abbrev vertexMap (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hW : W.Avoids A) :
    IndexBijection (Fin δ₁.presentation.graph.vertexCount)
      (Fin δ₂.presentation.graph.vertexCount) :=
  Gluing.isoParts (G₁ := expansionGluing X W hMGU hAB δ₁ hi₁)
    (G₂ := expansionGluing X W hMGU hAB δ₂ hi₂) F (vertexPart_iso_iff X W hMGU hAB F hobj hwl hW)

/-- **The edges correspond**: they are the links (`Gluing.isoLinks`). -/
noncomputable abbrev edgeMap (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hW : W.Avoids A) :
    IndexBijection (Fin δ₁.presentation.graph.edgeCount) (Fin δ₂.presentation.graph.edgeCount) :=
  Gluing.isoLinks (G₁ := expansionGluing X W hMGU hAB δ₁ hi₁)
    (G₂ := expansionGluing X W hMGU hAB δ₂ hi₂) F (linkEdge_iso X W hMGU hAB F hobj hwl hW)
    (linkEdge_iso X W hMGU hAB F.symm hobj hwl hW)

/-- **The isomorphism, on the block at a vertex** (the Fibres paragraph's "on each copy it is an
automorphism `α_v`"): an isomorphism of the blocks at corresponding vertices (`Gluing.isoPart`). -/
noncomputable def blockIso (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A)
    (v : Fin δ₁.presentation.graph.vertexCount) :
    DiagramOverIsomorphism
      (presentedDiagramOver (HidingExpansion.block X W hMGU hAB (BlockExpansion.occ δ₁ v)).diagram)
      (presentedDiagramOver (HidingExpansion.block X W hMGU hAB
        (BlockExpansion.occ δ₂ ((vertexMap X W hMGU hAB F hobj hwl hW).forward v))).diagram) :=
  Gluing.isoPart (G₁ := expansionGluing X W hMGU hAB δ₁ hi₁)
    (G₂ := expansionGluing X W hMGU hAB δ₂ hi₂) F
    (Gluing.vertexPart_isoParts F (vertexPart_iso_iff X W hMGU hAB F hobj hwl hW) v)
    (Gluing.vertexPart_isoParts_symm F (vertexPart_iso_iff X W hMGU hAB F hobj hwl hW) v)
    (Gluing.exists_embedEdge_of_parts F (embedEdge_iso X W hMGU hAB F hobj hwl hW)
      (Gluing.vertexPart_isoParts F (vertexPart_iso_iff X W hMGU hAB F hobj hwl hW) v))
    (Gluing.exists_embedEdge_of_parts F.symm (embedEdge_iso X W hMGU hAB F.symm hobj hwl hW)
      (Gluing.vertexPart_isoParts_symm F (vertexPart_iso_iff X W hMGU hAB F hobj hwl hW) v))

/-- **The isomorphism of blocks agrees with `F`** on their vertices, embedded
(`Gluing.embed_localVertexOf`). -/
theorem embed_blockIso (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A)
    (v : Fin δ₁.presentation.graph.vertexCount)
    (a : Fin ((expansionGluing X W hMGU hAB δ₁ hi₁).vertexCount v)) :
    (expansionGluing X W hMGU hAB δ₂ hi₂).embed ((vertexMap X W hMGU hAB F hobj hwl hW).forward v)
        ((blockIso X W hMGU hAB F hobj hwl hW v).vertex.forward a) =
      F.vertex.forward ((expansionGluing X W hMGU hAB δ₁ hi₁).embed v a) :=
  (expansionGluing X W hMGU hAB δ₂ hi₂).embed_localVertexOf _
    (Gluing.vertexPart_isoParts F (vertexPart_iso_iff X W hMGU hAB F hobj hwl hW) v a)

/-- **Corresponding vertices are at one star** (`block_occ_eq`). -/
theorem occ_eq (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A)
    (v : Fin δ₁.presentation.graph.vertexCount) :
    BlockExpansion.occ δ₁ v =
      BlockExpansion.occ δ₂ ((vertexMap X W hMGU hAB F hobj hwl hW).forward v) :=
  block_occ_eq X W hMGU hAB (blockIso X W hMGU hAB F hobj hwl hW v)

/-- **Under `Rig_pub(A, B)`, corresponding free ports of corresponding blocks are at one
position**, when the first has, at a residual, a colour of `B` and none of `A`
(`block_port_rigid`). -/
theorem position_eq (hobj : X.values.Objective) (hwl : X.WellLabelled) (hW : W.Avoids A)
    (hRig : X.RigPub A B)
    {v : Fin δ₁.presentation.graph.vertexCount} {w : Fin δ₂.presentation.graph.vertexCount}
    (hw : (vertexMap X W hMGU hAB F hobj hwl hW).forward v = w)
    (k : Fin (((X.hide hMGU A).union W).values.starAt (BlockExpansion.occ δ₁ v)).1)
    (k' : Fin (((X.hide hMGU A).union W).values.starAt (BlockExpansion.occ δ₂ w)).1)
    (hcol : (BlockExpansion.occ δ₁ v).val % 2 = 0 →
      HasSelectedColour B (((X.hide hMGU A).union W).label (BlockExpansion.occ δ₁ v).val k.val) ∧
        ¬ HasSelectedColour A
          (((X.hide hMGU A).union W).label (BlockExpansion.occ δ₁ v).val k.val))
    (hv : F.vertex.forward ((expansionGluing X W hMGU hAB δ₁ hi₁).embed v
        ((HidingExpansion.block X W hMGU hAB (BlockExpansion.occ δ₁ v)).port.forward
          k).val.vertex) =
      (expansionGluing X W hMGU hAB δ₂ hi₂).embed w
        ((HidingExpansion.block X W hMGU hAB (BlockExpansion.occ δ₂ w)).port.forward
          k').val.vertex)
    (hp : ((HidingExpansion.block X W hMGU hAB (BlockExpansion.occ δ₁ v)).port.forward
        k).val.position =
      ((HidingExpansion.block X W hMGU hAB (BlockExpansion.occ δ₂ w)).port.forward
        k').val.position) :
    k.val = k'.val := by
  subst hw
  refine block_port_rigid X W hMGU hAB hRig (occ_eq X W hMGU hAB F hobj hwl hW v)
    (blockIso X W hMGU hAB F hobj hwl hW v) k k' hcol (RayPort.ext ?_ hp)
  exact (expansionGluing X W hMGU hAB δ₂ hi₂).embed_injective _
    ((embed_blockIso X W hMGU hAB F hobj hwl hW v _).trans hv)

/-- **Under `Rig_pub(A, B)`, corresponding ends of links come from corresponding ends of edges**:
the blocks are at corresponding vertices, and the free ports at one position (`position_eq`), as
the end of an edge of `δ′₁` at a residual has a colour of `B` and none of `A`
(`endRay_label_colour`). -/
theorem port_iso (hobj : X.values.Objective) (hwl : X.WellLabelled) (hA : OpClosed A)
    (hW : W.Avoids A) (hRig : X.RigPub A B)
    {g : Fin δ₁.presentation.graph.edgeCount} {b : Bool}
    {g' : Fin δ₂.presentation.graph.edgeCount} {b' : Bool}
    (h : mapRayPort F.vertex
        (cond b ((expansionGluing X W hMGU hAB δ₁ hi₁).presentation.leftPort
            ((expansionGluing X W hMGU hAB δ₁ hi₁).linkEdge g))
          ((expansionGluing X W hMGU hAB δ₁ hi₁).presentation.rightPort
            ((expansionGluing X W hMGU hAB δ₁ hi₁).linkEdge g))) =
      cond b' ((expansionGluing X W hMGU hAB δ₂ hi₂).presentation.leftPort
          ((expansionGluing X W hMGU hAB δ₂ hi₂).linkEdge g'))
        ((expansionGluing X W hMGU hAB δ₂ hi₂).presentation.rightPort
          ((expansionGluing X W hMGU hAB δ₂ hi₂).linkEdge g'))) :
    mapRayPort (vertexMap X W hMGU hAB F hobj hwl hW)
        (cond b (δ₁.presentation.leftPort g) (δ₁.presentation.rightPort g)) =
      cond b' (δ₂.presentation.leftPort g') (δ₂.presentation.rightPort g') := by
  have h' := (congrArg (mapRayPort F.vertex)
    (BlockExpansion.linkPort_eq (HidingExpansion.block X W hMGU hAB) δ₁ hi₁ g b).symm).trans
      (h.trans (BlockExpansion.linkPort_eq (HidingExpansion.block X W hMGU hAB) δ₂ hi₂ g' b'))
  have hv : F.vertex.forward ((expansionGluing X W hMGU hAB δ₁ hi₁).embed
        (BlockExpansion.endVertex δ₁ g b)
        (BlockExpansion.endPort (HidingExpansion.block X W hMGU hAB) δ₁ g b).val.vertex) =
      (expansionGluing X W hMGU hAB δ₂ hi₂).embed (BlockExpansion.endVertex δ₂ g' b')
        (BlockExpansion.endPort (HidingExpansion.block X W hMGU hAB) δ₂ g' b').val.vertex :=
    congrArg RayPort.vertex h'
  have hp : (BlockExpansion.endPort (HidingExpansion.block X W hMGU hAB) δ₁ g b).val.position =
      (BlockExpansion.endPort (HidingExpansion.block X W hMGU hAB) δ₂ g' b').val.position :=
    congrArg RayPort.position h'
  have hw : (vertexMap X W hMGU hAB F hobj hwl hW).forward (BlockExpansion.endVertex δ₁ g b) =
      BlockExpansion.endVertex δ₂ g' b' :=
    (Gluing.vertexPart_isoParts F (vertexPart_iso_iff X W hMGU hAB F hobj hwl hW) _ _).symm.trans
      ((congrArg (expansionGluing X W hMGU hAB δ₂ hi₂).vertexPart hv).trans
        ((expansionGluing X W hMGU hAB δ₂ hi₂).vertexPart_embed _ _))
  have hk := position_eq X W hMGU hAB F hobj hwl hW hRig hw (BlockExpansion.endRay δ₁ g b).position
    (BlockExpansion.endRay δ₂ g' b').position
    (endRay_label_colour X W hMGU hobj hwl hA hW δ₁ g b) hv hp
  refine RayPort.ext ?_ ?_
  · exact (congrArg (vertexMap X W hMGU hAB F hobj hwl hW).forward
      (BlockExpansion.edgePort_vertex δ₁ g b)).trans
        (hw.trans (BlockExpansion.edgePort_vertex δ₂ g' b').symm)
  · exact (BlockExpansion.endRay_index δ₁ g b).symm.trans
      (hk.trans (BlockExpansion.endRay_index δ₂ g' b'))

/-- **Under `Rig_pub(A, B)`, isomorphic expansions come from isomorphic diagrams** (the Fibres
paragraph's "it induces an isomorphism from `δ′^α₁` to `δ′₂`", with `δ′^α₁ = δ′₁` as the
Rigidity paragraph's sufficiency gives): the isomorphism sends blocks onto blocks (`vertexMap`),
at one star (`occ_eq`), and links onto links (`edgeMap`), at corresponding ends (`port_iso`). -/
noncomputable def isoOfExpansions (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hA : OpClosed A) (hW : W.Avoids A) (hRig : X.RigPub A B) :
    DiagramOverIsomorphism (presentedDiagramOver δ₁) (presentedDiagramOver δ₂) where
  vertex := vertexMap X W hMGU hAB F hobj hwl hW
  edge := edgeMap X W hMGU hAB F hobj hwl hW
  starLabel v := congrArg Subtype.val (occ_eq X W hMGU hAB F hobj hwl hW v)
  rayLink g := by
    have hl := Gluing.linkEdge_isoLinks (G₁ := expansionGluing X W hMGU hAB δ₁ hi₁)
      (G₂ := expansionGluing X W hMGU hAB δ₂ hi₂) F (linkEdge_iso X W hMGU hAB F hobj hwl hW)
      (linkEdge_iso X W hMGU hAB F.symm hobj hwl hW) g
    rcases F.rayLink ((expansionGluing X W hMGU hAB δ₁ hi₁).linkEdge g) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl
        ⟨port_iso X W hMGU hAB F hobj hwl hA hW hRig (b := true) (b' := true)
            (h1.trans (congrArg (expansionGluing X W hMGU hAB δ₂ hi₂).presentation.leftPort
              hl.symm)),
          port_iso X W hMGU hAB F hobj hwl hA hW hRig (b := false) (b' := false)
            (h2.trans (congrArg (expansionGluing X W hMGU hAB δ₂ hi₂).presentation.rightPort
              hl.symm))⟩
    · exact Or.inr
        ⟨port_iso X W hMGU hAB F hobj hwl hA hW hRig (b := true) (b' := false)
            (h1.trans (congrArg (expansionGluing X W hMGU hAB δ₂ hi₂).presentation.rightPort
              hl.symm)),
          port_iso X W hMGU hAB F hobj hwl hA hW hRig (b := false) (b' := true)
            (h2.trans (congrArg (expansionGluing X W hMGU hAB δ₂ hi₂).presentation.leftPort
              hl.symm))⟩

end Isomorphisms

/-! ## The expansion on classes is injective under `Rig_pub` -/

section Injective

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}

/-- **Under `Rig_pub(A, B)`, the expansion on classes is injective** (HA(3)'s sufficiency): two
classes with one expansion have isomorphic chosen representatives, presented on the values
(`isoOfExpansions`). It uses objective values and (W1) for `X`, `A` closed under `op` and contained
in `B`, `W` avoiding `A`, and `Rig_pub(A, B)`. -/
theorem expansionClass_injective (hAB : ∀ p f, A p f → B p f) (hobj : X.values.Objective)
    (hwl : X.WellLabelled) (hA : OpClosed A) (hW : W.Avoids A) (hRig : X.RigPub A B) :
    Function.Injective (HidingExpansion.expansionClass X W hMGU hAB) := by
  intro κ₁ κ₂ h
  have h' : sourceDiagramOf (presentedDiagramOver (HidingExpansion.expansion X W hMGU hAB
        (HidingExpansion.classDiagram X W hMGU κ₁)
        (κ₁.rayInjective_of_class (HidingExpansion.classDiagram_class X W hMGU κ₁)))) =
      sourceDiagramOf (presentedDiagramOver (HidingExpansion.expansion X W hMGU hAB
        (HidingExpansion.classDiagram X W hMGU κ₂)
        (κ₂.rayInjective_of_class (HidingExpansion.classDiagram_class X W hMGU κ₂)))) :=
    congrArg (fun κ : EnrichedClass (X.union W) B => κ.val.val) h
  obtain ⟨F⟩ := Quotient.exact h'
  exact Subtype.ext (Subtype.ext ((HidingExpansion.classDiagram_class X W hMGU κ₁).symm.trans
    ((sourceDiagram_eq_of_iso (isoOfExpansions X W hMGU hAB F hobj hwl hA hW hRig)).trans
      (HidingExpansion.classDiagram_class X W hMGU κ₂))))

end Injective

theorem expansionClassInjective : ExpansionClassInjective (σ := σ) :=
  fun hMGU _ _ _ _ hAB hobj hwl hA hW hRig =>
    expansionClass_injective _ _ hMGU hAB hobj hwl hA hW hRig

end HidingRigidity

/-! ## The counts per entry -/

namespace EnrichedClass

variable {Y Z : EnrichedObject σ} {B : Bool → Nat → Prop}
  (f : EnrichedClass Y B → EnrichedClass Z B) (hf : ∀ κ s, (f κ).HasEntry s ↔ κ.HasEntry s)
  (s : UnorderedAlphaStar σ)

/-- **The restriction of an injective map of classes is injective.** -/
theorem restrictEntry_injective (hinj : Function.Injective f) :
    Function.Injective (restrictEntry f hf s) :=
  fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))

/-- **And that of a map onto is onto**: a preimage of a class with entry `e` has entry `e`, as the
map keeps entries. -/
theorem restrictEntry_surjective (hsurj : Function.Surjective f) :
    Function.Surjective (restrictEntry f hf s) := by
  intro κ'
  obtain ⟨κ, hκ⟩ := hsurj κ'.val
  exact ⟨⟨κ, (hf κ s).mp (by rw [hκ]; exact κ'.property)⟩, Subtype.ext hκ⟩

end EnrichedClass

namespace EnrichedObject

/-- **A bijection of classes that keeps entries gives `≃_#`** (`CountsAgree`): for each entry, its
restriction to the classes with that entry (`EnrichedClass.restrictEntry`) is injective and onto,
so a bijection, with a chosen inverse (`IndexBijection.ofBijective`). The form, for counts, of
`hidingEntriesAgree_of_surjective`. -/
theorem countsAgree_of_bijective {Y Z : EnrichedObject σ} {B : Bool → Nat → Prop}
    (f : EnrichedClass Y B → EnrichedClass Z B) (hf : ∀ κ s, (f κ).HasEntry s ↔ κ.HasEntry s)
    (hinj : Function.Injective f) (hsurj : Function.Surjective f) : Y.CountsAgree Z B :=
  fun s => ⟨IndexBijection.ofBijective (EnrichedClass.restrictEntry f hf s)
    (EnrichedClass.restrictEntry_injective f hf s hinj)
    (EnrichedClass.restrictEntry_surjective f hf s hsurj)⟩

end EnrichedObject

namespace HidingRigidity

variable (X W : EnrichedObject σ)
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) {A B : Bool → Nat → Prop}
  (hAB : ∀ p f, A p f → B p f)

/-- **Under `Rig_pub(A, B)`, the expansion restricts to an injection `S_e → U_e`**
(`expansionClass_injective`), with the hypotheses of `ExpansionClassInjective`. -/
theorem expansionClassWithEntry_injective (hobj : X.values.Objective) (hwl : X.WellLabelled)
    (hA : OpClosed A) (hW : W.Avoids A) (hRig : X.RigPub A B) (s : UnorderedAlphaStar σ) :
    Function.Injective (expansionClassWithEntry X W hMGU hAB s) :=
  EnrichedClass.restrictEntry_injective _ _ s
    (expansionClass_injective X W hMGU hAB hobj hwl hA hW hRig)

end HidingRigidity

/-- **Part 1's `|S_e| ≥ |U_e|`** (`HidingExpansionSurjectivePerEntry`): the expansion on classes is
onto and keeps entries (`hidingExpansionClassSurjective`), so its restriction to the classes with
one entry is onto (`EnrichedClass.restrictEntry_surjective`). -/
theorem hidingExpansionSurjectivePerEntry : HidingExpansionSurjectivePerEntry :=
  fun hMGU _ _ _ _ hyp s =>
    EnrichedClass.restrictEntry_surjective _ _ s (hidingExpansionClassSurjective hMGU hyp).2.2

/-- **The bijection per entry under `Rig_pub(A, B)`** (`HidingExpansionBijectivePerEntry`):
injective (`HidingRigidity.expansionClassWithEntry_injective`) and onto
(`hidingExpansionSurjectivePerEntry`). -/
theorem hidingExpansionBijectivePerEntry : HidingExpansionBijectivePerEntry :=
  fun hMGU _ _ _ _ hyp hRig s =>
    ⟨HidingRigidity.expansionClassWithEntry_injective _ _ hMGU hyp.subset hyp.objective
        hyp.wellLabelled hyp.opClosed_left hyp.avoids hRig s,
      hidingExpansionSurjectivePerEntry hMGU hyp s⟩

/-- **HA(3), sufficiency** (`HidingCountsOfRigid`): under HA's hypotheses and `Rig_pub(A, B)`,
`Ex_B(Hide_A(X) ⊎ W) ≃_# Ex_B(X ⊎ W)`. The expansion on classes keeps entries and is onto
(`hidingExpansionClassSurjective`) and injective (`HidingRigidity.expansionClass_injective`), so it
gives a bijection of the classes with each entry (`EnrichedObject.countsAgree_of_bijective`). -/
theorem hidingCountsOfRigid : HidingCountsOfRigid :=
  fun hMGU _ _ _ _ hyp hRig =>
    EnrichedObject.countsAgree_of_bijective (HidingExpansion.expansionClass _ _ hMGU hyp.subset)
      (hidingExpansionClassSurjective hMGU hyp).1
      (HidingRigidity.expansionClass_injective _ _ hMGU hyp.subset hyp.objective hyp.wellLabelled
        hyp.opClosed_left hyp.avoids hRig)
      (hidingExpansionClassSurjective hMGU hyp).2.2

/-! ## Trees and finitely many classes -/

/-- **HA(3), trees** (Theorem `thm:HA`(3), "This is the case when every class in `Cl_A(X)` is a
tree [...] So `Rig_pub(A, B)` gives `≃_#` against every such `W`"): under HA's hypotheses, when
every class of `Cl_A(X)` is a tree, `Ex_B(Hide_A(X) ⊎ W) ≃_# Ex_B(X ⊎ W)`
(`hidingCountsOfRigid`, with `EnrichedObject.rigPub_of_trees`). -/
theorem hidingCountsOfTrees (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop} (hyp : HidingHypotheses X W A B)
    (htree : ∀ κ : EnrichedClass X A, κ.Tree) :
    ((X.hide hMGU A).union W).CountsAgree (X.union W) B :=
  hidingCountsOfRigid hMGU hyp (EnrichedObject.rigPub_of_trees htree B)

/-- **HA(3), finitely many classes: finite hidden execution keeps multiplicities** (Theorem
`thm:HA`(3), "in particular when `Cl_A(X)` is finite. So `Rig_pub(A, B)` gives `≃_#` against
every such `W`"): under HA's hypotheses, when `Cl_A(X)` has finitely many classes,
`Ex_B(Hide_A(X) ⊎ W) ≃_# Ex_B(X ⊎ W)` (`hidingCountsOfRigid`, with
`EnrichedObject.rigPub_of_finiteClasses`). -/
theorem hidingCountsOfFinite (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop} (hyp : HidingHypotheses X W A B)
    (hfin : X.FiniteClasses A) :
    ((X.hide hMGU A).union W).CountsAgree (X.union W) B :=
  hidingCountsOfRigid hMGU hyp (EnrichedObject.rigPub_of_finiteClasses hfin B)

end TranscendentalSyntax.SourceStellar
