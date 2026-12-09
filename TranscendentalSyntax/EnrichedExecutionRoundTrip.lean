import TranscendentalSyntax.EnrichedExecutionContraction
import TranscendentalSyntax.EnrichedExecutionExpansion

/-!
# Enriched execution: the round trip and HA(1) (M5 of hiding adequacy)

The end of part 1 of the paper's proof of hiding adequacy (Theorem `thm:HA`), on HAP's
representation R2 of `EnrichedExecution`. For a ray-injective, correct diagram `δ` over `X ⊎ W`
for `B`, saturated against `O(X ⊎ W)`, under Lemma 2.2's hypotheses, the expansion (M4) of its
contraction `con(δ)` (M3) is isomorphic to `δ`. So the expansion on classes
(`HidingExpansion.expansionClass`) is onto, and HA(1) holds for that map.

- **The widening.** A diagram for a selection `S₀` is one for any larger selection `S₁`
  (`PresentedDiagram.mono`, by `PresentedDiagram.monoMap`: the same graph, labels and rays, each
  edge moved by `DependencyEdge.mono`), and isomorphisms move with it
  (`DiagramOverIsomorphism.mono`). A gluing whose parts are for `S₀` is one whose parts are for any
  `S₁` between `S₀` and the gluing's selection (`Gluing.widen`), with the parts moved
  (`Gluing.widen_part`) and the same link ends (`Gluing.widen_linkEnd`), and it glues to the same
  diagram (`Gluing.widen_glued`, `Gluing.widen_diagramOver`). That equation is not `rfl`: the glued
  graph's sources, targets and edges match on whether an edge is a part's or a link, and the two
  matches agree only case by case, which `PresentedDiagram.ext` (presented diagrams with the same
  counts, sources, targets, labels and edges are equal) turns into the equation. So the widened
  decomposition of a diagram glues back to it
  (`DiagramOver.PartPredicate.widen_decompose_isomorphism`). This bridges the selections: the
  `A`-decomposition of `δ` is a gluing whose parts are for `A`, the expansion's gluing one whose
  parts are for `B`, and an isomorphism of gluings (`GluingIsomorphism`) compares gluings for the
  same selections.
- **The expansion of `con(δ)`, part by part.** The expansion's gluing
  (`HidingRoundTrip.expansionGluing`) and the `A`-decomposition of `δ` widened to `B`
  (`HidingRoundTrip.widenedDecomposition`) are isomorphic gluings
  (`HidingRoundTrip.gluingIsomorphism`), by the identity on the parts, as `con(δ)` has a vertex per
  `A`-component, and on the links, as it has an edge per link. At a component at the stars of `X`,
  whose contracted star is at `2·natCode κ` for its class `κ`
  (`HidingRoundTrip.contractedStar_val_of_even`), the block is the copy of `κ`'s chosen
  presentation (`HidingRoundTrip.block_of_even`), and the part isomorphism
  (`HidingRoundTrip.xPartIso`) is the chosen isomorphism `φ_β` (`HidingContraction.xIso`), after
  the transport onto the values of `X`, moved to the even indices and then back
  (`HidingRoundTrip.two_mul_label_div_two`), for `B`. At a vertex at a star of `W`
  (`HidingRoundTrip.contractedStar_val_of_odd`, `HidingRoundTrip.contractedStar_odd`), the block is
  the one-vertex diagram on that star (`HidingRoundTrip.block_of_odd`), and the part isomorphism
  (`HidingRoundTrip.wPartIso`) matches the one vertex with the part's. `HidingRoundTrip.partIso`
  chooses between them (`HidingRoundTrip.partIso_of_even`, `HidingRoundTrip.partIso_of_odd`). A part
  isomorphism carries the block's free port at each position of the contracted star to the
  component's free port there (`HidingRoundTrip.partIso_port`, through
  `HidingRoundTrip.block_port_of_class` and `HidingRoundTrip.xPartIso_vertex`), so the ends of each
  link match (`HidingRoundTrip.mapEnd_con`, through `HidingRoundTrip.endVertex_con` and
  `HidingRoundTrip.linkEnd_widenedDecomposition`).
- **The round trip.** The expansion of `con(δ)` is isomorphic to `δ`
  (`HidingRoundTrip.expansionContractionIsomorphism`: the gluing isomorphism, glued, then the
  widened decomposition glued back), so the expansion on classes takes the class of `con(δ)`
  (`HidingRoundTrip.conClass`) to the class of `δ` (`HidingRoundTrip.expansionClass_conClass`, by
  M4's `HidingExpansion.expansionClass_spec`).
- **Onto, and HA(1).** Every class of `U = Cl_B(X ⊎ W)` is the expansion of the class of the
  contraction of a representative, presented on the values (`HidingRoundTrip.expansionClass_surjective`).
  With M4's `HidingExpansion.expansionClass_entries`, the expansion on classes is an entry- and
  labelled-entry-preserving surjection (`hidingExpansionClassSurjective`), which gives
  `HidingExpansionSurjective` (`hidingExpansionSurjective`) and HA(1) on sets, `HidingEntriesAgree`
  (`hidingEntriesAgree`, by `hidingEntriesAgree_of_surjective`).
- **The targets**, each proved by the theorem of the same name in lower case:
  `HidingRoundTrip.GluingWidening`, `HidingRoundTrip.ContractionGluingIsomorphism`,
  `HidingRoundTrip.ExpansionContraction`, `HidingRoundTrip.RoundTrip`,
  `HidingRoundTrip.ExpansionClassOnto` and `HidingExpansionClassSurjective`; and the statements
  module's `HidingExpansionSurjective` and `HidingEntriesAgree`.
- **Lemmas about the library's notions**, for their owners: `PresentedDiagram.monoMap`,
  `PresentedDiagram.mono`, `PresentedDiagram.ext`, `DiagramOverIsomorphism.mono`, `Gluing.widen`,
  `Gluing.widen_glued`, `Gluing.widen_part`, `Gluing.widen_linkEnd`, `Gluing.widen_diagramOver` and
  `DiagramOver.PartPredicate.widen_decompose_isomorphism`.

**Source contract.** The end of the "Expansion" paragraph of the proof, "It is onto, since
`exp(con(δ)) ≅ δ` through the inverses of the `φ_β`. This proves part 1", with the statement of
Theorem `thm:HA`(1). `ContractionGluingIsomorphism` and `ExpansionContraction` are
"`exp(con(δ)) ≅ δ` through the inverses of the `φ_β`": the part isomorphisms run from the copies of
the `δ_κ` to the components `β`, the inverses of the paper's `φ_β : β → δ_κ` (M3's `xIso` already
runs that way). `RoundTrip` is part 1's "every class in `U` contracts to a class in `S` whose
expansion is isomorphic to it", per representative, as T1's `StagedRoundTrip`, and
`ExpansionClassOnto` is "it is onto". `HidingExpansionClassSurjective` is part 1's "Expansion
induces a map `exp : S → U` that preserves entries and labelled entries, and it is onto", about the
named map, and `HidingEntriesAgree` its "Hence `Ex_B(Hide_A(X) ⊎ W) ≃_E Ex_B(X ⊎ W)`".
`GluingWidening` is no step of the paper, which compares diagrams, not the selections of their
parts.

**Hypotheses.** Of HA's hypotheses (`HidingHypotheses`), the results use:
- the widening and the lemmas about the library's notions: none;
- everything about `con(δ)`, its class, its expansion and the round trip: those of
  `HidingContraction.ComponentHypotheses` (objective values and (W1) for `X`, `OpClosed A`,
  `A ⊆ B`, `W` avoiding `A`, and `δ` ray-injective, correct and saturated), and, where `con(δ)`
  appears, objective values for `W`, as `HidingContraction.con` does. Some read less:
  `HidingRoundTrip.block_port_of_class` uses `A ⊆ B` alone, `HidingRoundTrip.two_mul_label_div_two`
  only `W` avoiding `A`, and `HidingRoundTrip.wPartIso` only that and `A ⊆ B`;
- onto (`HidingRoundTrip.expansionClass_surjective`): objective values and (W1) for `X`,
  `OpClosed A`, `A ⊆ B`, `W` avoiding `A`, and objective values for `W`; the representative's
  ray-injectivity, correctness and saturation come from its class;
- HA(1) (`hidingExpansionClassSurjective`, `hidingExpansionSurjective`, `hidingEntriesAgree`):
  the same, through `HidingHypotheses.objective`, `wellLabelled`, `opClosed_left`, `subset`, `avoids`
  and `contextObjective`; the entries use `A ⊆ B` alone. It does not use (W1) for `W`
  (`contextWellLabelled`), the objective templates of `X` and `W` (`supportObjective`,
  `contextSupportObjective`), or `OpClosed B` (`opClosed_right`).

**Not claimed.** Part 1's "`|S_e| ≥ |U_e|` for every entry `e`", parts 2 and 3 of the theorem,
and any injectivity of the expansion. That the contraction is a map on classes: `conClass` is the
class of `con(δ)` for one diagram `δ`, and depends on M3's chosen isomorphisms.

**Choices.** Where the brief was silent:
- The selections are bridged by widening the decomposition (way 1), not by an expansion whose
  copies stay for `A`: the widening is generic, the widened gluing's parts are the decomposition's
  moved to `B` and its link ends the decomposition's, both by `rfl`, and the glued diagram is the
  same.
- `GluingWidening` states the glued diagrams equal, not only isomorphic.
  `ContractionGluingIsomorphism` asks for an isomorphism of gluings that is the identity on the
  parts and on the links, as T1's.
- `RoundTrip` is per representative, as T1's `StagedRoundTrip`. `ExpansionClassOnto` takes the
  hypotheses one by one, to record which onto uses. `HidingExpansionClassSurjective` keeps the
  entries in both directions, as `HidingExpansionSurjective` does.
- A component's part isomorphism goes through the component on `X` (`componentDiagram`, along
  which M3 chose `φ_β`) and back (`PresentedDiagram.relabelBackIsomorphism`).
- The proof of onto takes a representative of the class inside the proof
  (`Quotient.exists_rep`), not the class's chosen one.

**`Classical.choice`.** Every declaration about `con(δ)`, a component, a block or a class depends on
it: the decomposition reads `FiniteMultigraph.component`, the contraction hiding's chosen
presentations and M3's chosen isomorphisms `φ_β`, the blocks the library's chosen free rays,
classes `SourceDiagram.correct2022`, and `DiagramOver.onRaw` the library's chosen renaming
(`DiagramOver.represent`). So does `DiagramOver.PartPredicate.widen_decompose_isomorphism`, through
the library's `decompose_isomorphism`. The others do not: `PresentedDiagram.monoMap`,
`PresentedDiagram.mono`, `PresentedDiagram.ext`, `DiagramOverIsomorphism.mono`, `Gluing.widen`,
`Gluing.widen_glued`, `Gluing.widen_part`, `Gluing.widen_linkEnd`, `Gluing.widen_diagramOver`,
`HidingRoundTrip.GluingWidening` and `HidingRoundTrip.gluingWidening`. No proof here calls a choice
principle itself.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the results are original (M5 of hiding
adequacy, #58 records 7540076431 and 7545856257).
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

/-! ## The expansion of the contraction, part by part -/

namespace HidingRoundTrip

section Parts

open HidingContraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {X W : EnrichedObject σ} {A B : Bool → Nat → Prop} {δ : PresentedDiagram (X.union W).values B}
  (H : ComponentHypotheses X W A B δ) (hWobj : W.values.Objective)

/-- The expansion of `con(δ)`, as a gluing (`BlockExpansion.gluing`). -/
noncomputable abbrev expansionGluing : Gluing (X.union W).values B B :=
  BlockExpansion.gluing (HidingExpansion.block X W hMGU H.subset) (con hMGU H hWobj)
    (con_rayInjective hMGU H hWobj)

/-- The `A`-decomposition of `δ`, widened to `B` (`Gluing.widen`). -/
noncomputable abbrev widenedDecomposition : Gluing (X.union W).values B B :=
  ((hidingParts A δ).decompose H.subset H.rayInjective).widen H.subset fun _ _ h => h

/-- The contracted star of a component at the stars of `X` is at `2·natCode κ`, for its class
`κ`. -/
theorem contractedStar_val_of_even {k : Fin (hidingParts A δ).partCount}
    (hk : firstLabel A δ k % 2 = 0) :
    (contractedStar hMGU H k).occurrence.val = 2 * (xClass H k hk).val.val.natCode := by
  rw [contractedStar_of_even hMGU H hk]
  rfl

/-- The contracted star of a vertex at a star of `W` is at the vertex's own index. -/
theorem contractedStar_val_of_odd {k : Fin (hidingParts A δ).partCount}
    (hk : ¬ firstLabel A δ k % 2 = 0) :
    (contractedStar hMGU H k).occurrence.val = firstLabel A δ k := by
  rw [contractedStar_of_odd hMGU H hk]
  exact wContracted_occurrence H hMGU hk

theorem contractedStar_odd {k : Fin (hidingParts A δ).partCount}
    (hk : ¬ firstLabel A δ k % 2 = 0) : (contractedStar hMGU H k).occurrence.val % 2 = 1 := by
  rw [contractedStar_val_of_odd hMGU H hk]
  exact firstLabel_odd hk

/-- **The expansion's block at a component at the stars of `X` is the copy of the chosen
presentation of its class** (`HidingExpansion.copiesAtResiduals`). -/
theorem block_of_even {k : Fin (hidingParts A δ).partCount} (hk : firstLabel A δ k % 2 = 0) :
    (HidingExpansion.block X W hMGU H.subset (contractedStar hMGU H k).occurrence).diagram =
      (HidingExpansion.copyMap X W H.subset ((xClass H k hk).chosenPresentation hMGU)).diagram :=
  (HidingExpansion.copiesAtResiduals hMGU X W A B H.subset _ (xClass H k hk)
    (contractedStar_val_of_even hMGU H hk)).1

/-- **The expansion's block at a vertex at a star of `W` is the one-vertex diagram on that star**
(`HidingExpansion.singlesAtContext`). -/
theorem block_of_odd {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    (HidingExpansion.block X W hMGU H.subset (contractedStar hMGU H k).occurrence).diagram =
      PresentedDiagram.single B (HidingExpansion.contextOcc X W hMGU
        (contractedStar hMGU H k).occurrence (contractedStar_odd hMGU H hk)) :=
  HidingExpansion.singlesAtContext hMGU X W A B H.subset _ (contractedStar_odd hMGU H hk)

/-- **The block at the residual of a class has, at each position, the free port of the class's
chosen presentation there**: the block is the copy of that presentation (`HidingExpansion.block_even`,
with the class read back from its code by `EnrichedClass.natCode_injective`), whose free ports are
the presentation's (`HidingExpansion.copyBlock_port`). -/
theorem block_port_of_class (hAB : ∀ p f, A p f → B p f)
    (o : ((X.hide hMGU A).union W).values.Occurrence) (κ : EnrichedClass X A)
    (ho : o.val = 2 * κ.val.val.natCode) (z : Fin (((X.hide hMGU A).union W).values.starAt o).1)
    (w : Fin (κ.chosenPresentation hMGU).residual.values.1) (hzw : z.val = w.val) :
    ((HidingExpansion.block X W hMGU hAB o).port.forward z).val.vertex.val =
        ((κ.chosenPresentation hMGU).diagram.freePortOrder.forward w).val.vertex.val ∧
      ((HidingExpansion.block X W hMGU hAB o).port.forward z).val.position =
        ((κ.chosenPresentation hMGU).diagram.freePortOrder.forward w).val.position := by
  have h : o.val % 2 = 0 := by omega
  have hκ : HidingExpansion.hiddenClass X W hMGU o h = κ :=
    EnrichedClass.natCode_injective (X := X) (B := A) (by
      have := HidingExpansion.two_mul_hiddenClass_natCode X W hMGU o h
      show (HidingExpansion.hiddenClass X W hMGU o h).val.val.natCode = κ.val.val.natCode
      omega)
  subst hκ
  rw [HidingExpansion.block_even X W hMGU hAB o h]
  have hp := HidingExpansion.copyBlock_port X W hAB
    ((HidingExpansion.hiddenClass X W hMGU o h).chosenPresentation hMGU)
    (Fin.cast (congrArg Sigma.fst (HidingExpansion.starAt_even X W hMGU o h)) z)
  have hw : Fin.cast (congrArg Sigma.fst (HidingExpansion.starAt_even X W hMGU o h)) z = w :=
    Fin.ext hzw
  subst hw
  exact ⟨congrArg (fun p => p.vertex.val) hp, congrArg RayPort.position hp⟩

include H in
/-- A component at the stars of `X` has even labels (Step 0, `EnrichedObject.component_even`), so
halving and doubling gives each label back. -/
theorem two_mul_label_div_two {k : Fin (hidingParts A δ).partCount}
    (hk : firstLabel A δ k % 2 = 0)
    (v : Fin ((hidingParts A δ).decompositionPart k).presentation.graph.vertexCount) :
    2 * (((hidingParts A δ).decompositionPart k).presentation.map.vertex v / 2) =
      ((hidingParts A δ).decompositionPart k).presentation.map.vertex v := by
  have h : ((hidingParts A δ).decompositionPart k).presentation.map.vertex v % 2 = 0 :=
    X.component_even W H.avoids (presentedDiagramOver δ) hk v
  omega

/-- **The part isomorphism at a component at the stars of `X`**: the copy of the chosen
presentation of the component's class is isomorphic to the component, for `B`. It is the chosen
isomorphism `φ_β` (`HidingContraction.xIso`), after the transport of the presentation onto the
values of `X` (`DiagramOver.transportFixesIsomorphism`), moved to the even indices
(`DiagramOverIsomorphism.relabel`), then the component moved back from `X`
(`PresentedDiagram.relabelBackIsomorphism`), all for `B` (`DiagramOverIsomorphism.mono`). -/
noncomputable def xPartIso (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    DiagramOverIsomorphism
      (presentedDiagramOver
        (HidingExpansion.copyMap X W H.subset ((xClass H k hk).chosenPresentation hMGU)).diagram)
      (presentedDiagramOver (((hidingParts A δ).decompositionPart k).mono H.subset)) :=
  DiagramOverIsomorphism.mono
    ((DiagramOverIsomorphism.relabel (R' := (X.union W).values)
        (δ := ((xClass H k hk).chosenPresentation hMGU).diagram.onRaw)
        (ε := componentDiagram X W δ k (xComponentAt H hk))
        ((((xClass H k hk).chosenPresentation hMGU).diagram.transportFixesIsomorphism
          (((xClass H k hk).chosenPresentation hMGU).diagram.represent_fixes rfl)).trans
          (xIso hMGU H k hk))
        (fun i => 2 * i) (fun _ => X.values.disjointUnion_even W.values _)
        (fun _ => X.values.disjointUnion_even W.values _)).trans
      (((hidingParts A δ).decompositionPart k).relabelBackIsomorphism (· / 2) (fun i => 2 * i)
        (xComponentAt H hk) (fun _ => X.values.disjointUnion_even W.values _)
        (two_mul_label_div_two H hk)))
    H.subset

/-- It moves vertices as the chosen isomorphism `φ_β` does. -/
theorem xPartIso_vertex (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0)
    (a : Fin ((xClass H k hk).chosenPresentation hMGU).diagram.graph.vertexCount) :
    (xPartIso hMGU H k hk).vertex.forward a = (xIso hMGU H k hk).vertex.forward a :=
  rfl

/-- **The part isomorphism at a vertex at a star of `W`**: the one-vertex diagram on its star and
the part, which has one vertex, at that star, and no edge (Step 0, `HidingContraction.w_local`,
`HidingContraction.w_edgeCount`), for `B`. -/
def wPartIso {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0)
    (u : (X.union W).values.Occurrence) (hu : u.val = firstLabel A δ k) :
    DiagramOverIsomorphism (presentedDiagramOver (PresentedDiagram.single B u))
      (presentedDiagramOver (((hidingParts A δ).decompositionPart k).mono H.subset)) where
  vertex :=
    { forward := fun _ => (hidingParts A δ).firstLocal k
      backward := fun _ => ⟨0, Nat.zero_lt_one⟩
      leftInv := fun a => Fin.ext (Nat.lt_one_iff.mp (show a.val < 1 from a.isLt)).symm
      rightInv := fun b => (w_local H hk b).symm }
  edge :=
    { forward := fun f => Fin.elim0 f
      backward := fun f => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq f.isLt (w_edgeCount H hk))).elim
      leftInv := fun f => Fin.elim0 f
      rightInv := fun f => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq f.isLt (w_edgeCount H hk))).elim }
  starLabel _ := hu
  rayLink f := Fin.elim0 f

/-- **The isomorphism of each part of the expansion of `con(δ)` onto the part of the widened
decomposition**: at a component at the stars of `X`, `xPartIso`; at a vertex at a star of `W`,
`wPartIso`. The paper's "through the inverses of the `φ_β`". -/
noncomputable def partIso (k : Fin (hidingParts A δ).partCount) :
    DiagramOverIsomorphism ((expansionGluing hMGU H hWobj).partOver rfl k)
      ((widenedDecomposition H).partOver rfl k) :=
  if hk : firstLabel A δ k % 2 = 0 then
    (DiagramOverIsomorphism.ofEq (congrArg presentedDiagramOver (block_of_even hMGU H hk))).trans
      (xPartIso hMGU H k hk)
  else
    (DiagramOverIsomorphism.ofEq (congrArg presentedDiagramOver (block_of_odd hMGU H hk))).trans
      (wPartIso H hk _ (contractedStar_val_of_odd hMGU H hk))

theorem partIso_of_even {k : Fin (hidingParts A δ).partCount} (hk : firstLabel A δ k % 2 = 0) :
    partIso hMGU H hWobj k =
      (DiagramOverIsomorphism.ofEq (congrArg presentedDiagramOver (block_of_even hMGU H hk))).trans
        (xPartIso hMGU H k hk) :=
  dite_eq_left hk

theorem partIso_of_odd {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    partIso hMGU H hWobj k =
      (DiagramOverIsomorphism.ofEq (congrArg presentedDiagramOver (block_of_odd hMGU H hk))).trans
        (wPartIso H hk _ (contractedStar_val_of_odd hMGU H hk)) :=
  dite_eq_right hk

/-- **The isomorphism of a part carries the expansion's free port at each position of the
contracted star to the part's free port there** (`PartContraction.contractedPort`): at a component
at the stars of `X`, both are the free port of the chosen presentation at that position, carried
by `φ_β` (`block_port_of_class`, `HidingContraction.xContracted_port`); at a vertex at a star of
`W`, both are the position at the one vertex. -/
theorem partIso_port (k : Fin (hidingParts A δ).partCount)
    (z z' : Fin (((X.hide hMGU A).union W).values.starAt (contractedStar hMGU H k).occurrence).1)
    (hz : z.val = z'.val) :
    mapRayPort (partIso hMGU H hWobj k).vertex
        ((HidingExpansion.block X W hMGU H.subset
          (contractedStar hMGU H k).occurrence).port.forward z).val =
      ((PartContraction.contractedPort (contractedStar hMGU H) k).forward z').val := by
  by_cases hk : firstLabel A δ k % 2 = 0
  · have hR : ∀ z'' : Fin (((X.hide hMGU A).union W).values.starAt
          (contractedStar hMGU H k).occurrence).1,
        ∃ w : Fin ((xClass H k hk).chosenPresentation hMGU).residual.values.1,
          w.val = z''.val ∧ ((PartContraction.contractedPort (contractedStar hMGU H) k).forward
            z'').val = mapRayPort (xIso hMGU H k hk).vertex
              (((xClass H k hk).chosenPresentation hMGU).diagram.freePortOrder.forward w).val := by
      unfold PartContraction.contractedPort
      rw [contractedStar_of_even hMGU H hk]
      intro z''
      exact ⟨_, RawStar.VariantMap.ofEq_rays_val _ z'', xContracted_port hMGU H k hk z''⟩
    obtain ⟨w, hw, hRw⟩ := hR z'
    have hports := block_port_of_class hMGU H.subset (contractedStar hMGU H k).occurrence
      (xClass H k hk) (contractedStar_val_of_even hMGU H hk) z w (hz.trans hw.symm)
    rw [hRw, partIso_of_even hMGU H hWobj hk]
    refine RayPort.ext ?_ hports.2
    exact congrArg (xIso hMGU H k hk).vertex.forward
      (Fin.ext ((DiagramOverIsomorphism.ofEq_vertex _ _).trans hports.1))
  · have hR : ∀ z'' : Fin (((X.hide hMGU A).union W).values.starAt
          (contractedStar hMGU H k).occurrence).1,
        ((PartContraction.contractedPort (contractedStar hMGU H) k).forward z'').val =
          ⟨(hidingParts A δ).firstLocal k, z''.val⟩ := by
      unfold PartContraction.contractedPort
      rw [contractedStar_of_odd hMGU H hk]
      intro z''
      exact (congrArg Subtype.val (((hidingParts A δ).decompositionPartOver k).freePortOrder.rightInv
        ((wPorts H hk).forward ((RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr
          (X.hide hMGU A).values W.values (wOcc hk))).rays.forward z'')))).trans
        (RayPort.ext rfl (RawStar.VariantMap.ofEq_rays_val _ z''))
    rw [hR z', partIso_of_odd hMGU H hWobj hk]
    refine RayPort.ext rfl ?_
    show ((HidingExpansion.block X W hMGU H.subset
      (contractedStar hMGU H k).occurrence).port.forward z).val.position = z'.val
    rw [HidingExpansion.block_odd X W hMGU H.subset _ (contractedStar_odd hMGU H hk)]
    exact hz

/-- The part at an end of an edge of `con(δ)` is the part at that end of the link. -/
theorem endVertex_con (j : Fin (hidingParts A δ).links.length) (b : Bool) :
    BlockExpansion.endVertex (con hMGU H hWobj) j b =
      PartContraction.linkEndPart (hidingParts A δ) j b := by
  cases b <;> rfl

/-- An end of a link of the widened decomposition is the end's part and its port there. -/
theorem linkEnd_widenedDecomposition (j : Fin (hidingParts A δ).links.length) (b : Bool) :
    (widenedDecomposition H).linkEnd j b =
      (⟨PartContraction.linkEndPart (hidingParts A δ) j b,
          (PartContraction.linkEndLocal (hidingParts A δ) j b).vertex⟩,
        (PartContraction.linkEndLocal (hidingParts A δ) j b).position) := by
  cases b <;> rfl

/-- **An end of a link of the expansion of `con(δ)` goes, along the parts' isomorphisms, to that
end of the link in the widened decomposition**: the expansion puts it at the free port of the
part's block at its position (`BlockExpansion.linkEnd_eq`), which the part's isomorphism carries
to the end's port (`partIso_port`), as the contraction numbers its ports through the same
positions (`PartContraction.contraction_port`). -/
theorem mapEnd_con (j : Fin (hidingParts A δ).links.length) (b : Bool) :
    Gluing.mapEnd (G := expansionGluing hMGU H hWobj) (G' := widenedDecomposition H)
        (IndexBijection.identity (Fin (hidingParts A δ).partCount)) (partIso hMGU H hWobj)
        ((expansionGluing hMGU H hWobj).linkEnd j b) =
      (widenedDecomposition H).linkEnd j b := by
  have key : ∀ (k k' : Fin (hidingParts A δ).partCount), k = k' →
      ∀ (z : Fin (((X.hide hMGU A).union W).values.starAt (contractedStar hMGU H k).occurrence).1)
        (z' : Fin (((X.hide hMGU A).union W).values.starAt
          (contractedStar hMGU H k').occurrence).1),
        z.val = z'.val →
        ((partIso hMGU H hWobj k).vertex.forward
            ((HidingExpansion.block X W hMGU H.subset
              (contractedStar hMGU H k).occurrence).port.forward z).val.vertex).val =
          ((PartContraction.contractedPort (contractedStar hMGU H) k').forward
            z').val.vertex.val ∧
        ((HidingExpansion.block X W hMGU H.subset
            (contractedStar hMGU H k).occurrence).port.forward z).val.position =
          ((PartContraction.contractedPort (contractedStar hMGU H) k').forward z').val.position := by
    intro k k' hk z z' hz
    subst hk
    have hp := partIso_port hMGU H hWobj k z z' hz
    exact ⟨congrArg (fun q => q.vertex.val) hp, congrArg RayPort.position hp⟩
  have hend : ((PartContraction.contractedPort (contractedStar hMGU H)
      (PartContraction.linkEndPart (hidingParts A δ) j b)).forward
        (PartContraction.linkEndPos (contractedStar hMGU H) H.rayInjective j b)).val =
      PartContraction.linkEndLocal (hidingParts A δ) j b :=
    congrArg Subtype.val ((PartContraction.contractedPort (contractedStar hMGU H)
      (PartContraction.linkEndPart (hidingParts A δ) j b)).rightInv
        (PartContraction.linkEndFree (hidingParts A δ) H.rayInjective j b))
  obtain ⟨hv, hp⟩ := key _ _ (endVertex_con hMGU H hWobj j b)
    (BlockExpansion.endRay (con hMGU H hWobj) j b).position
    (PartContraction.linkEndPos (contractedStar hMGU H) H.rayInjective j b)
    ((BlockExpansion.endRay_index (con hMGU H hWobj) j b).trans
      (congrArg RayPort.position (PartContraction.contraction_port (contractedStar hMGU H)
        H.rayInjective H.correct (EnrichedObject.union_objective H.objective hWobj) H.subset j b)))
  refine (congrArg (Gluing.mapEnd (G := expansionGluing hMGU H hWobj) (G' := widenedDecomposition H)
      (IndexBijection.identity (Fin (hidingParts A δ).partCount)) (partIso hMGU H hWobj))
    (BlockExpansion.linkEnd_eq (HidingExpansion.block X W hMGU H.subset) (con hMGU H hWobj) j b)).trans
    ((Prod.ext (sigmaFin_ext (n := (widenedDecomposition H).vertexCount)
      (endVertex_con hMGU H hWobj j b) ?_) ?_).trans
      (linkEnd_widenedDecomposition H j b).symm)
  · exact hv.trans (congrArg (fun q => q.vertex.val) hend)
  · exact hp.trans (congrArg RayPort.position hend)

/-- **The expansion of `con(δ)` and the widened decomposition of `δ` are isomorphic gluings**: the
same parts, each block of the expansion carried onto the part by `partIso`, and the same links,
whose ends match (`mapEnd_con`). -/
noncomputable def gluingIsomorphism :
    GluingIsomorphism (expansionGluing hMGU H hWobj) (widenedDecomposition H) where
  part := IndexBijection.identity (Fin (hidingParts A δ).partCount)
  partIso := partIso hMGU H hWobj
  link := IndexBijection.identity (Fin (hidingParts A δ).links.length)
  linkEnd j := Or.inl ⟨mapEnd_con hMGU H hWobj j true, mapEnd_con hMGU H hWobj j false⟩

end Parts

theorem contractionGluingIsomorphism : ContractionGluingIsomorphism (σ := σ) :=
  fun hMGU _ _ _ _ _ H hWobj => ⟨gluingIsomorphism hMGU H hWobj, fun _ => rfl, fun _ => rfl⟩

/-! ## The round trip -/

section Proofs

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {X W : EnrichedObject σ} {A B : Bool → Nat → Prop} {δ : PresentedDiagram (X.union W).values B}
  (H : HidingContraction.ComponentHypotheses X W A B δ) (hWobj : W.values.Objective)

/-- **Expanding `con(δ)` gives `δ` back**, up to isomorphism: the expansion of `con(δ)` and the
widened decomposition are isomorphic gluings (`gluingIsomorphism`, `GluingIsomorphism.glued`), and
the widened decomposition glues back to `δ`
(`DiagramOver.PartPredicate.widen_decompose_isomorphism`). -/
noncomputable def expansionContractionIsomorphism :
    DiagramOverIsomorphism
      (presentedDiagramOver (HidingExpansion.expansion X W hMGU H.subset
        (HidingContraction.con hMGU H hWobj) (HidingContraction.con_rayInjective hMGU H hWobj)))
      (presentedDiagramOver δ) :=
  ((gluingIsomorphism hMGU H hWobj).glued rfl).trans
    ((HidingContraction.hidingParts A δ).widen_decompose_isomorphism H.subset H.rayInjective
      H.subset fun _ _ h => h)

/-- **The round trip on classes**: the expansion of the class of `con(δ)` is the class that `δ`
presents. Any diagram of a class expands into the expansion of the class
(`HidingExpansion.expansionClass_spec`), and the expansion of `con(δ)` is isomorphic to `δ`
(`expansionContractionIsomorphism`). -/
theorem expansionClass_conClass (d : EnrichedClass (X.union W) B)
    (hd : sourceDiagramOf (presentedDiagramOver δ) = d.val.val) :
    HidingExpansion.expansionClass X W hMGU H.subset (conClass hMGU H hWobj) = d := by
  apply Subtype.ext
  apply Subtype.ext
  exact (HidingExpansion.expansionClass_spec X W hMGU H.subset (conClass hMGU H hWobj)
    (HidingContraction.con hMGU H hWobj) (HidingContraction.con_rayInjective hMGU H hWobj)
    rfl).symm.trans ((sourceDiagram_eq_of_iso (expansionContractionIsomorphism hMGU H hWobj)).trans hd)

end Proofs

theorem expansionContraction : ExpansionContraction (σ := σ) :=
  fun hMGU _ _ _ _ _ H hWobj => ⟨expansionContractionIsomorphism hMGU H hWobj⟩

theorem roundTrip : RoundTrip (σ := σ) :=
  fun hMGU _ _ _ _ _ H hWobj d hd => expansionClass_conClass hMGU H hWobj d hd

/-! ## The expansion on classes is onto -/

/-- **The expansion on classes is onto**: a class `d` of `U = Cl_B(X ⊎ W)` has a representative,
which, presented on the values of `X ⊎ W` (`DiagramOver.onRaw`), is ray-injective, correct and
saturated as `d` is (`EnrichedClass.rayInjective_of_class`, `EnrichedClass.correct_of_class`,
`EnrichedClass.saturatedAt_of_class`), so it meets the hypotheses of the contraction, and the
expansion of the class of its contraction is `d` (`expansionClass_conClass`). It uses objective
values and (W1) for `X`, `A` closed under `op` and contained in `B`, `W` avoiding `A`, and
objective values for `W`. -/
theorem expansionClass_surjective (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {X W : EnrichedObject σ} {A B : Bool → Nat → Prop} (hAB : ∀ p f, A p f → B p f)
    (hobj : X.values.Objective) (hwl : X.WellLabelled) (hA : OpClosed A) (hW : W.Avoids A)
    (hWobj : W.values.Objective) :
    Function.Surjective (HidingExpansion.expansionClass X W hMGU hAB) := by
  intro d
  obtain ⟨δ₀, hδ₀⟩ := Quotient.exists_rep d.val.val
  have hclass : sourceDiagramOf (presentedDiagramOver δ₀.onRaw) = d.val.val :=
    (DiagramOver.onRaw_class δ₀).trans hδ₀
  let H : HidingContraction.ComponentHypotheses X W A B δ₀.onRaw :=
    ⟨hobj, hwl, hA, hAB, hW, d.rayInjective_of_class hclass, d.correct_of_class hclass,
      d.saturatedAt_of_class hclass⟩
  exact ⟨conClass hMGU H hWobj, expansionClass_conClass hMGU H hWobj d hclass⟩

theorem expansionClassOnto : ExpansionClassOnto (σ := σ) :=
  fun hMGU _ _ _ _ hAB hobj hwl hA hW hWobj =>
    expansionClass_surjective hMGU hAB hobj hwl hA hW hWobj

end HidingRoundTrip

/-! ## HA(1) -/

/-- **HA(1), for the expansion on classes** (`HidingExpansionClassSurjective`): the expansion on
classes keeps entries and labelled entries in both directions
(`HidingExpansion.expansionClass_entries`) and is onto
(`HidingRoundTrip.expansionClass_surjective`). Of HA's hypotheses it uses objective values and (W1)
for `X`, objective values for `W`, `A` closed under `op` and contained in `B`, and `W` avoiding
`A`; not (W1) for `W`, the objective templates of `X` and `W`, or `B` closed under `op`. -/
theorem hidingExpansionClassSurjective : HidingExpansionClassSurjective :=
  fun hMGU _ _ _ _ hyp =>
    ⟨fun κ => (HidingExpansion.expansionClass_entries _ _ hMGU hyp.subset κ).1,
      fun κ => (HidingExpansion.expansionClass_entries _ _ hMGU hyp.subset κ).2,
      HidingRoundTrip.expansionClass_surjective hMGU hyp.subset hyp.objective hyp.wellLabelled
        hyp.opClosed_left hyp.avoids hyp.contextObjective⟩

/-- **HA(1), the surjection** (`HidingExpansionSurjective`), with the expansion on classes as the
map (`hidingExpansionClassSurjective`). -/
theorem hidingExpansionSurjective : HidingExpansionSurjective :=
  fun hMGU _ _ _ _ hyp =>
    ⟨HidingExpansion.expansionClass _ _ hMGU hyp.subset, hidingExpansionClassSurjective hMGU hyp⟩

/-- **HA(1), sets** (`HidingEntriesAgree`): `Ex_B(Hide_A(X) ⊎ W) ≃_E Ex_B(X ⊎ W)`, from the
surjection (`hidingEntriesAgree_of_surjective`). -/
theorem hidingEntriesAgree : HidingEntriesAgree :=
  hidingEntriesAgree_of_surjective hidingExpansionSurjective

end TranscendentalSyntax.SourceStellar
