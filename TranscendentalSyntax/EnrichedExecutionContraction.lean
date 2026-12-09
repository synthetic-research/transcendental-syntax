import TranscendentalSyntax.BlockExpansion
import TranscendentalSyntax.EnrichedExecutionComponents
import TranscendentalSyntax.EnrichedExecutionHiding
import TranscendentalSyntax.ExecutionUnion
import TranscendentalSyntax.PartialExecutionContraction
import TranscendentalSyntax.PartialExecutionEntries

/-!
# Enriched execution: the contraction (M3 of hiding adequacy)

The Contraction of the paper's proof of hiding adequacy (Theorem `thm:HA`), its Lemma 2.3, on HAP's
representation R2 of `EnrichedExecution`: a ray-injective, correct diagram `δ` over `X ⊎ W` for `B`,
saturated against `O(X ⊎ W)`, contracts to a diagram `con(δ)` over `Hide_A(X) ⊎ W` for `B`, each
`A`-component (`EnrichedExecutionComponents`) to one vertex, with the same free ports, labels and
output; so every class of `X ⊎ W` contracts to a class of `Hide_A(X) ⊎ W` with the same entry and
labelled entries.

- **The contraction of any parts.** T1's contraction (`StagedExecutionContraction`, #592), with its
  parts and contracted stars made parameters (`PartContraction`): given parts of a ray-injective,
  correct diagram `δ` over objective values, and for each part a star that is a variant of its
  output star (`ContractedStar`), the contraction (`PartContraction.contraction`) has one vertex per
  part, at the occurrence of its star, and one edge per link (`PartContraction.contractionEdge`),
  attached at the positions of the stars that correspond to the link's ends
  (`PartContraction.contractedPort`, `PartContraction.linkEndPos`,
  `PartContraction.contraction_port`). A solution of `δ`, carried to the stars through the parts'
  principal solutions, solves the links (`PartContraction.exists_contractedSolution`,
  `PartContraction.exists_linkSolution`, the paper's Fact F2), so the links are dual
  (`PartContraction.contractionEdge_dual`) and the contraction is correct
  (`PartContraction.contraction_correct`); it is ray-injective
  (`PartContraction.contraction_rayInjective`). Its free ports are those of `δ`
  (`PartContraction.contractionFreePorts`, through `PartContraction.portOrigin`), and its output is
  equivalent to `δ`'s along them (`PartContraction.contraction_outputEquivalent`).
- **The contracted stars.** An `A`-component at stars of `X` contracts to the residual of its class
  `κ` (`HidingContraction.xClass`, by Lemma 2.2), the star of `Hide_A(X) ⊎ W` at `2·natCode κ`
  (`HidingContraction.xOcc`, `HidingContraction.xOcc_starAt`), along a chosen isomorphism from the
  class's chosen presentation onto the component (`HidingContraction.xIso`). The isomorphism carries
  the chosen principal solution to the component (`HidingContraction.xPresentation`,
  `HidingContraction.xPartSolution`) and makes the residual a variant of the component's output star
  (`DiagramOverIsomorphism.outputVariantMap`, `HidingContraction.xPartVariant`,
  `HidingContraction.xContracted`). A vertex at a star of `W`, alone in its component by Step 0,
  contracts to that star, at its own odd index (`HidingContraction.wContracted`,
  `HidingContraction.wContracted_occurrence`), with no edge to solve (`HidingContraction.wVariant`).
  `HidingContraction.contractedStar` is the one or the other, by the parity of the component's first
  vertex (`HidingContraction.firstLabel`). The rays of a contracted star are its component's free
  ports (`HidingContraction.xContracted_port`, `HidingContraction.wPorts`), with the same labels
  (`HidingContraction.contractedStar_label`).
- **Lemma 2.3.** The contraction to these stars (`HidingContraction.con`) has one vertex per
  component and one edge per link (`HidingContraction.con_vertexCount`,
  `HidingContraction.con_edgeCount`), and is ray-injective and correct
  (`HidingContraction.con_rayInjective`, `HidingContraction.con_correct`). It has the free ports of
  `δ` (`HidingContraction.conFreePorts`), with their labels (`HidingContraction.con_portLabel`), so
  it is saturated against `O(Hide_A(X) ⊎ W) = O(X ⊎ W)` (`HidingContraction.con_saturated`), and it
  has `δ`'s output along them (`HidingContraction.con_outputEquivalent`).
- **Classes.** Two diagrams whose free ports correspond with the same labels, and whose outputs are
  equivalent along them, have isomorphic labelled residuals
  (`DiagramOver.labelledResidual_iso_along`, reifying by
  `ScopedTerm.toSource_substAcross_forFin`). So the class of `con(δ)` has the entry and the labelled
  entries of the class of `δ` (`HidingContraction.contractionClasses`).
- **The targets**, each proved by the theorem of the same name in lower case:
  `HidingContraction.ContractedStars`, `HidingContraction.ContractionLemma` and
  `HidingContraction.ContractionClasses`.

**For M5.** The round trip with the expansion reads:
- the components: `HidingContraction.hidingParts` with its parts (`decompositionPartOver`) and
  links, and, for a component at stars of `X`, `HidingContraction.componentDiagram`
  (`EnrichedExecutionComponents`);
- the classes: `HidingContraction.xClass H k hk`, whose class is that of `componentDiagram`
  (`rfl`), with its star of `Hide_A(X) ⊎ W` at `2·natCode` (`HidingContraction.xOcc`);
- the chosen isomorphisms: `HidingContraction.xIso hMGU H k hk`, from the class's chosen
  presentation onto the component, the inverse of the paper's `φ_β`, with the renaming of the raw
  constellation that `HidingContraction.xPresentation` chooses
  (`HidingContraction.exists_xRenaming`);
- the contracted stars: `HidingContraction.contractedStar`, with
  `HidingContraction.contractedStar_of_even` and `HidingContraction.contractedStar_of_odd`;
- their rays: position `z` of the star of component `k` is the free port
  `PartContraction.contractedPort c k z` of the component; for a component at stars of `X`, the free
  port at `z` of the chosen presentation, carried by `xIso` (`HidingContraction.xContracted_port`);
  for a vertex at a star of `W`, its port at `z` (`HidingContraction.wPorts`);
- the contraction: `HidingContraction.con`, its links at `PartContraction.contraction_port`, and its
  free ports `HidingContraction.conFreePorts`, which sends the port of vertex `k` at `z` to
  `PartContraction.positionOrigin c k z`, the port of `δ` that `contractedPort c k z` lifts to
  (`PartContraction.contractionFreePorts_forward`).

**Source contract.** The Contraction of the proof: "Choose an isomorphism `φ_β : β → δ_κ`, replace
`β` by one vertex labelled `ρ_κ`, and attach each remaining edge at the position that `φ_β` gives
its end. The reattached edges join ports with the same labels as before, so they are edges. By Fact
F2, the equations split into those inside the components and the rest, so the result `con(δ)` is
correct, with the same residual. It is saturated, because it has the same free ports, with the same
labels, and the same obligations: `O(Hide_A(X) ⊎ W) = O(X ⊎ W)`." With HA(1)'s "every class in `U`
contracts to a class in `S`", for the entries and labelled entries. The library's diagrams read
edges on the values, so the reattached edges are edges because their rays instantiate the old ones,
which objective rays allow (`PartContraction.contractionEdge_dual`); the labels are the same too
(`HidingContraction.contractedStar_label`), and saturation reads them. "The same residual" is an
output equivalent along the free ports (`HidingContraction.con_outputEquivalent`), and isomorphic
labelled residuals (`DiagramOver.labelledResidual_iso_along`).

**Hypotheses.** Of HA's hypotheses (`HidingHypotheses`), the results use:
- `PartContraction`: objective values of the diagram's constellation, for the links' duality, and
  the diagram's ray-injectivity and correctness; over `X ⊎ W`, objective values of `X` and of `W`;
- the contracted stars of components at stars of `X`, and `contractedStars`: those of Lemma 2.2,
  objective values and (W1) for `X`, `A` closed under `op`, `A ⊆ B`, and `W` avoiding `A`, with the
  diagram's ray-injectivity, correctness and saturation (`HidingContraction.ComponentHypotheses`);
  the stars of vertices at stars of `W` use only `W` avoiding `A` (Step 0);
- Lemma 2.3 (`con` to `con_outputEquivalent`, `contractionLemma`) and `contractionClasses`: the
  same, and objective values of `W`, which only the links' duality reads;
- `DiagramOver.labelledResidual_iso_along` and `ScopedTerm.toSource_substAcross_forFin`: none.

None uses `OpClosed B`, objective templates, or (W1) for `W`.

**Not claimed.** The expansion (M4), and the round trip and HA(1) (M5): that the class of `con(δ)`
expands back to the class of `δ`. That the contraction is a map on classes, independent of the
representative and of the chosen isomorphisms: `contractionClasses` reads a representative off the
class inside its proof, and states only that a class with the same entries exists. Counts and
rigidity.

**Choices.** The stars are T1's `ContractedStar`: an occurrence, a principal solution of the part,
and a variant from the star to the part's output star. For a component at stars of `X`, the variant
goes through the chosen isomorphism (`DiagramOverIsomorphism.outputVariantMap`), with no execution
variant (T1's `execVariant`): the star of `Hide_A(X)` is the chosen presentation's own residual. The
contracted star is chosen by the parity of the component's first vertex, which Step 0 makes a
property of the component. `ContractedStars` names the class only at an even first vertex: at an
odd one, `ComponentAtX` holds when `X` and `W` have one star there, but the star is `W`'s, at an
odd index. `ComponentHypotheses` bundles Lemma 2.2's hypotheses with the diagram's; the objective
values of `W` are a separate argument. The labelled residuals are compared along `conFreePorts`, by
one renaming of all the values (`Term.exists_rename_of_mutual_instances`) and equal labels.

**`Classical.choice`.** `HidingContraction.xIso` chooses an isomorphism, as T1's `blockIso` does,
and `HidingContraction.xPresentation` a renaming of the raw constellation (`Classical.choose`); so
`xPartSolution`, `xPartVariant`, `xContracted`, `contractedStar` and `con` depend on them. Every
result also depends on `Classical.choice` through the library: the decomposition into parts, the
classes, hiding's chosen presentations and the order of the free ports
(`DiagramOver.freePortList`). Only `HidingContraction.ComponentHypotheses` and
`ScopedTerm.toSource_substAcross_forFin` do not.

Scope: the ray-injective reconstruction of ES2022's execution, with ES2022's correctness. New
mathematics: the sources have no enriched calculus; the results are original (M3 of hiding
adequacy, #58 records 7540076431 and 7542623622).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

namespace HidingContraction

/-! ## The targets -/

/-- **Target, the contracted stars.** Each `A`-component of a diagram over `X ⊎ W` contracts to a
star of `Hide_A(X) ⊎ W` that is a variant of its output star (`ContractedStar`), whose rays are its
free ports with the same labels: a component at the stars of `X` to the residual of its class `κ`,
at `2·natCode κ`; a vertex at a star of `W` to that star, at the same odd index. This is the
Contraction's "replace `β` by one vertex labelled `ρ_κ`", and "the reattached edges join ports with
the same labels as before". -/
def ContractedStars : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B),
    X.values.Objective → X.WellLabelled → OpClosed A → (∀ p f, A p f → B p f) → W.Avoids A →
    DiagramRayInjective (presentedDiagramOver δ) → (presentedDiagramOver δ).correct2022 →
    (X.union W).SaturatedAt B (presentedDiagramOver δ) →
    ∀ k : Fin (hidingParts A δ).partCount,
      ∃ c : ContractedStar ((hidingParts A δ).decompositionPartOver k)
          ((X.hide hMGU A).union W).values,
        (∀ z, ((X.hide hMGU A).union W).label c.occurrence.val z.val =
          (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
            ((c.variant.rays.trans
              ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val) ∧
        (δ.presentation.map.vertex
            ((hidingParts A δ).partVertex k ((hidingParts A δ).firstLocal k)) % 2 = 1 →
          c.occurrence.val = δ.presentation.map.vertex
            ((hidingParts A δ).partVertex k ((hidingParts A δ).firstLocal k))) ∧
        (δ.presentation.map.vertex
            ((hidingParts A δ).partVertex k ((hidingParts A δ).firstLocal k)) % 2 = 0 →
          ∀ hg : ∀ v,
            X.values (((hidingParts A δ).decompositionPart k).presentation.map.vertex v / 2) =
              (X.union W).values
                (((hidingParts A δ).decompositionPart k).presentation.map.vertex v),
          ∃ κ : EnrichedClass X A, κ.val.val = sourceDiagramOf (presentedDiagramOver
              (((hidingParts A δ).decompositionPart k).relabelMap (R' := X.values) (· / 2)
                hg).diagram) ∧
            c.occurrence.val = 2 * κ.val.val.natCode)

/-- **Target, Lemma 2.3 of the proof: the contraction.** A ray-injective, correct diagram over
`X ⊎ W` for `B`, saturated against `O(X ⊎ W)`, contracts to a diagram over `Hide_A(X) ⊎ W` for `B`
with one vertex per `A`-component and one edge per link, which is ray-injective, correct, and
saturated against `O(Hide_A(X) ⊎ W)`; its free ports are those of the diagram, with the same
labels, and its output is equivalent to the diagram's along them: "the result `con(δ)` is
correct, with the same residual. It is saturated, because it has the same free ports, with the
same labels, and the same obligations". -/
def ContractionLemma : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop) (δ : PresentedDiagram (X.union W).values B),
    HidingHypotheses X W A B →
    DiagramRayInjective (presentedDiagramOver δ) → (presentedDiagramOver δ).correct2022 →
    (X.union W).SaturatedAt B (presentedDiagramOver δ) →
    ∃ (γ : PresentedDiagram ((X.hide hMGU A).union W).values B)
      (F : IndexBijection {q // FreePort (presentedDiagramOver γ) q}
        {p // FreePort (presentedDiagramOver δ) p}),
      γ.presentation.graph.vertexCount = (hidingParts A δ).partCount ∧
      γ.presentation.graph.edgeCount = (hidingParts A δ).links.length ∧
      DiagramRayInjective (presentedDiagramOver γ) ∧ (presentedDiagramOver γ).correct2022 ∧
      ((X.hide hMGU A).union W).SaturatedAt B (presentedDiagramOver γ) ∧
      (∀ q, ((X.hide hMGU A).union W).portLabel (presentedDiagramOver γ) q.val =
        (X.union W).portLabel (presentedDiagramOver δ) (F.forward q).val) ∧
      ∀ (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
        (uE : (presentedDiagramOver γ).PrincipalProblemSolution),
        OutputEquivalentAlong F uE.actualisation uD.actualisation

/-- **Target, Lemma 2.3 on classes: every class of `X ⊎ W` contracts to a class of
`Hide_A(X) ⊎ W` with the same entry and the same labelled entries.** The contraction half of
HA(1): "every class in `U` contracts to a class in `S`", with "the same residual". -/
def ContractionClasses : Prop :=
  ∀ (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (X W : EnrichedObject σ) (A B : Bool → Nat → Prop), HidingHypotheses X W A B →
    ∀ d : EnrichedClass (X.union W) B, ∃ c : EnrichedClass ((X.hide hMGU A).union W) B,
      (∀ s, c.HasEntry s ↔ d.HasEntry s) ∧ (∀ s, c.HasLabelledEntry s ↔ d.HasLabelledEntry s)

end HidingContraction

/-! ## Contracting the parts of a diagram to stars

The contraction of T1 (`StagedExecutionContraction`, #592), for any part predicate and any
contracted stars of its parts: a diagram `δ` over `R`, its parts for `S₀`, and for each part a
contracted star in `V` (`ContractedStar`) give a diagram over `V` for `S` with one vertex per part
and one edge per link, each link attached at the positions of the contracted stars that the
variants give its ends. The proofs are T1's, with the staged parts and stars made parameters. -/

namespace PartContraction

variable {R V : RawConstellation σ} {S S₀ : Bool → Nat → Prop} {δ : PresentedDiagram R S}
  {P : (presentedDiagramOver δ).PartPredicate S₀}

/-! ### The contracted stars -/

section Stars

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)

/-- **The ray positions of a contracted star are the free ports of its part.** For M5. -/
noncomputable def contractedPort (k : Fin P.partCount) :
    IndexBijection (Fin (V.starAt (c k).occurrence).1)
      {p // FreePort (P.decompositionPartOver k) p} :=
  (c k).variant.rays.trans (P.decompositionPartOver k).freePortOrder

/-- **The ray at a position, renamed by the variant, is the free ray of the part there with the
part's principal solution substituted.** -/
theorem contractedPort_value (k : Fin P.partCount) (z : Fin (V.starAt (c k).occurrence).1) :
    Term.rename (c k).variant.permutation.forward ((V.starAt (c k).occurrence).2 z) =
      Term.subst (fun x => ((c k).solution.substitution
          ((contractedPort c k).forward z).val.vertex x).toSource (ScopeCode.forFin _))
        ((P.decompositionPartOver k).freeRay ((contractedPort c k).forward z)).value :=
  ((c k).variant.maps z).trans (SourceDualDescent.toSource_subst_fromTerm _ _ _ _)

/-- **The ray of a contracted star at a position**: the free ray of the part there, under the
part's principal solution, reified and renamed back by the variant. -/
theorem contractedStar_value (k : Fin P.partCount) (z : Fin (V.starAt (c k).occurrence).1) :
    (V.starAt (c k).occurrence).2 z =
      Term.rename (c k).variant.permutation.backward
        ((ScopedTerm.subst (c k).solution.substitution
          (ScopedTerm.fromTerm ((contractedPort c k).forward z).val.vertex
            ((P.decompositionPartOver k).freeRay ((contractedPort c k).forward z)).value)).toSource
          (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)) :=
  (Term.rename_backward_forward _ _).symm.trans (congrArg (Term.rename _)
    ((contractedPort_value c k z).trans (SourceDualDescent.toSource_subst_fromTerm
      (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)
      (c k).solution.substitution ((contractedPort c k).forward z).val.vertex
      ((P.decompositionPartOver k).freeRay ((contractedPort c k).forward z)).value).symm))

end Stars

/-! ### The ends of the links -/

section Links

variable (P)

/-- The vertex of `δ` at an end of link `j`: its source end (`true`) or its target end
(`false`). -/
noncomputable abbrev linkEndVertex (j : Fin P.links.length) (b : Bool) :
    Fin δ.presentation.graph.vertexCount :=
  cond b (δ.presentation.graph.source (P.linkAt j)) (δ.presentation.graph.target (P.linkAt j))

/-- The ray of `δ` at an end of a link, at its vertex. -/
noncomputable def linkEndRay (j : Fin P.links.length) :
    (b : Bool) → IndexedRay R (δ.presentation.map.vertex (linkEndVertex P j b))
  | true => (δ.presentation.map.edge (P.linkAt j)).left.castOcc
      (δ.presentation.map.preservesSource _)
  | false => (δ.presentation.map.edge (P.linkAt j)).right.castOcc
      (δ.presentation.map.preservesTarget _)

/-- The port of `δ` at an end of a link. -/
theorem linkEndPort (j : Fin P.links.length) (b : Bool) :
    cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)) =
      ⟨linkEndVertex P j b, (linkEndRay P j b).index.val⟩ := by
  cases b <;> rfl

/-- The part at an end of a link. -/
noncomputable abbrev linkEndPart (j : Fin P.links.length) (b : Bool) : Fin P.partCount :=
  P.partOf (linkEndVertex P j b)

/-- The port of a part at an end of a link. -/
noncomputable def linkEndLocal (j : Fin P.links.length) (b : Bool) :
    RayPort (P.partGraph (linkEndPart P j b)) :=
  ⟨P.localVertex (linkEndVertex P j b), (linkEndRay P j b).index.val⟩

/-- Lifted to `δ`, it is the end's port. -/
theorem liftPort_linkEndLocal (j : Fin P.links.length) (b : Bool) :
    P.liftPort (linkEndPart P j b) (linkEndLocal P j b) =
      cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)) :=
  (show P.liftPort (linkEndPart P j b) (linkEndLocal P j b) =
      ⟨linkEndVertex P j b, (linkEndRay P j b).index.val⟩ from
    RayPort.ext (P.partVertex_localVertex _) rfl).trans (linkEndPort P j b).symm

/-- The link uses the end's port. -/
theorem linkAt_usedBy (j : Fin P.links.length) (b : Bool) :
    PortUsedBy (presentedDiagramOver δ)
      (cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)))
      (P.linkAt j) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **An end of a link is a free port of its part**: it is available, and only the link uses
it, by ray-injectivity, and the link is not an edge of a part. -/
theorem linkEndLocal_free (hi : DiagramRayInjective (presentedDiagramOver δ))
    (j : Fin P.links.length) (b : Bool) :
    FreePort (P.decompositionPartOver (linkEndPart P j b)) (linkEndLocal P j b) := by
  refine (P.decompositionPart_freePort_iff _ _).mpr ⟨?_, ?_⟩
  · rw [liftPort_linkEndLocal, linkEndPort]
    exact portAvailable_of_ray _ _ (linkEndRay P j b) rfl
  · intro e he
    rw [liftPort_linkEndLocal] at he
    have heq : e = P.linkAt j := hi _ e _ he (linkAt_usedBy P j b)
    rw [heq]
    exact P.not_partEdge_linkAt j

/-- The free port of a part at an end of a link. -/
noncomputable abbrev linkEndFree (hi : DiagramRayInjective (presentedDiagramOver δ))
    (j : Fin P.links.length) (b : Bool) :
    {p // FreePort (P.decompositionPartOver (linkEndPart P j b)) p} :=
  ⟨linkEndLocal P j b, linkEndLocal_free P hi j b⟩

/-- The ray of `δ` at an end of a link, at its part's vertex. -/
noncomputable def linkEndSource (j : Fin P.links.length) (b : Bool) :
    IndexedRay R ((P.decompositionPartOver (linkEndPart P j b)).diagram.presentation.map.vertex
      (linkEndLocal P j b).vertex) :=
  (linkEndRay P j b).castOcc
    (congrArg δ.presentation.map.vertex (P.partVertex_localVertex _).symm)

/-- The free ray at an end of a link is the link's ray there. -/
theorem freeRay_linkEnd (hi : DiagramRayInjective (presentedDiagramOver δ))
    (j : Fin P.links.length) (b : Bool) :
    ((P.decompositionPartOver (linkEndPart P j b)).freeRay (linkEndFree P hi j b)).value =
      (linkEndRay P j b).value :=
  IndexedRay.value_eq_of_position _ (linkEndSource P j b)
    (((P.decompositionPartOver (linkEndPart P j b)).freeRay_index (linkEndFree P hi j b)).trans rfl)

/-- The rays of `δ` at the two ends of a link are dual. -/
theorem linkEnd_dual (j : Fin P.links.length) :
    Dual S (linkEndRay P j true).value (linkEndRay P j false).value :=
  (δ.presentation.map.edge (P.linkAt j)).dual

variable {P} (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ))

/-- The position of an end of a link in the contracted star of its part. For M5. -/
noncomputable def linkEndPos (j : Fin P.links.length) (b : Bool) :
    Fin (V.starAt (c (linkEndPart P j b)).occurrence).1 :=
  (contractedPort c (linkEndPart P j b)).backward (linkEndFree P hi j b)

/-- **The ray of `V` at an end of a link is the link's ray there**, with the part's principal
solution substituted, as plain terms, and renamed back by the variant. -/
theorem linkEnd_value_subst (j : Fin P.links.length) (b : Bool) :
    (V.rayAt _ (linkEndPos c hi j b)).value =
      Term.rename (c (linkEndPart P j b)).variant.permutation.backward
        (Term.subst (fun x => ((c (linkEndPart P j b)).solution.substitution
          (linkEndLocal P j b).vertex x).toSource (ScopeCode.forFin _))
          (linkEndRay P j b).value) := by
  have hv := contractedPort_value c (linkEndPart P j b) (linkEndPos c hi j b)
  have hp : (contractedPort c (linkEndPart P j b)).forward (linkEndPos c hi j b) =
      linkEndFree P hi j b :=
    (contractedPort c (linkEndPart P j b)).rightInv _
  rw [hp, freeRay_linkEnd] at hv
  exact (Term.rename_backward_forward _ _).symm.trans (congrArg (Term.rename _) hv)

/-- Without colours, the same: the link's ray without colours, tagged at its part's vertex,
under the part's principal solution, reified and renamed back. -/
theorem linkEnd_underlying (j : Fin P.links.length) (b : Bool) :
    Term.underlying (V.rayAt _ (linkEndPos c hi j b)).value =
      Term.rename (c (linkEndPart P j b)).variant.permutation.backward
        ((ScopedTerm.subst (c (linkEndPart P j b)).solution.substitution
          (ScopedTerm.fromTerm
            (ι := Fin (P.decompositionPartOver (linkEndPart P j b)).graph.vertexCount)
            (linkEndLocal P j b).vertex (Term.underlying (linkEndRay P j b).value))).toSource
          (ScopeCode.forFin _)) := by
  let u := (c (linkEndPart P j b)).solution
  let cd := ScopeCode.forFin (P.decompositionPartOver (linkEndPart P j b)).graph.vertexCount
  let a : Fin (P.decompositionPartOver (linkEndPart P j b)).graph.vertexCount :=
    (linkEndLocal P j b).vertex
  let r := (linkEndRay P j b).value
  have hray := (linkEnd_value_subst c hi j b).trans (congrArg
    (Term.rename (c (linkEndPart P j b)).variant.permutation.backward)
    (SourceDualDescent.toSource_subst_fromTerm cd u.substitution a r).symm)
  exact (congrArg Term.underlying hray).trans ((Term.underlying_rename _ _).trans
    (congrArg (Term.rename _) ((ScopedTerm.toSource_underlying cd _).trans
      (congrArg (ScopedTerm.toSource cd)
        ((ScopedTerm.underlying_subst_plain _ u.plain_substitution _).trans
          (congrArg (ScopedTerm.subst u.substitution)
            (ScopedTerm.fromTerm_underlying a r).symm))))))

end Links

/-! ### One solution at every link (F2) -/

section Solutions

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ))

/-- **A solution of `δ`, carried to the contracted stars** (F2). A solution `θ` of `δ`, followed
by `κ` into a finite scope and moved to a part, solves the part's equations, so it factors through
the part's principal solution (`ScopedEquation.PrincipalFamilySolution.factor_substAcross`); the
factors, read through the variants of the contracted stars, give `τ`. -/
theorem exists_contractedSolution
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {n : Nat} (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin n)) :
    ∃ τ : Fin P.partCount → Nat → ScopedTerm σ (Fin n),
      ∀ (k : Fin P.partCount) (a : Fin (P.decompositionPartOver k).graph.vertexCount) (t : Term σ),
        ScopedTerm.substAcross τ (ScopedTerm.fromTerm k
          (Term.rename (c k).variant.permutation.backward
            ((ScopedTerm.subst (c k).solution.substitution
              (ScopedTerm.fromTerm a t)).toSource
              (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)))) =
          ScopedTerm.substAcross κ (ScopedTerm.subst θ
            (ScopedTerm.fromTerm (P.partVertex k a) t)) := by
  let ζ : (k : Fin P.partCount) → Fin (P.decompositionPartOver k).graph.vertexCount →
      Nat → ScopedTerm σ (Fin n) :=
    fun k a x => ScopedTerm.substAcross κ (θ (P.partVertex k a) x)
  have hζ : ∀ k (f : Fin (P.decompositionPartOver k).graph.edgeCount),
      ScopedTerm.substAcross (ζ k) ((P.decompositionPartOver k).underlyingEquation f).lhs =
        ScopedTerm.substAcross (ζ k) ((P.decompositionPartOver k).underlyingEquation f).rhs := by
    intro k f
    let e := P.partEdgeAt k f
    let L := Term.underlying (δ.presentation.map.edge e).left.value
    let R' := Term.underlying (δ.presentation.map.edge e).right.value
    exact ((ScopedTerm.substAcross_fromTerm_of_eq (ζ k) _ θ _ κ (fun _ => rfl) L).trans
      (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v L)))
        (P.partVertex_source k f))).trans
      ((congrArg (ScopedTerm.substAcross κ) (hθ e)).trans
        ((ScopedTerm.substAcross_fromTerm_of_eq (ζ k) _ θ _ κ (fun _ => rfl) R').trans
          (congrArg
            (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v R')))
            (P.partVertex_target k f))).symm)
  have hfactor : ∀ k, ∃ ρ : Fin (P.decompositionPartOver k).graph.vertexCount → Nat →
      ScopedTerm σ (Fin n),
      ∀ v x, ζ k v x = ScopedTerm.substAcross ρ ((c k).solution.substitution v x) :=
    fun k => (c k).solution.factor_substAcross (P.firstLocal k) (ζ k) (hζ k)
  let ρ := fun k => Classical.choose (hfactor k)
  have hρ : ∀ k v x, ζ k v x = ScopedTerm.substAcross (ρ k) ((c k).solution.substitution v x) :=
    fun k => Classical.choose_spec (hfactor k)
  let dec := fun k (z : Nat) => ScopeCode.forFinDecode (P.decompositionPartOver k).graph.vertexCount
    (P.partVertices_length_pos k) ((c k).variant.permutation.forward z)
  let τ : Fin P.partCount → Nat → ScopedTerm σ (Fin n) := fun k z => ρ k (dec k z).1 (dec k z).2
  refine ⟨τ, fun k a t => ?_⟩
  have hfun : (fun (b : Fin (P.decompositionPartOver k).graph.vertexCount) y =>
      τ k ((c k).variant.permutation.backward
        ((ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount).encode b y))) = ρ k := by
    funext b y
    show ρ k (ScopeCode.forFinDecode (P.decompositionPartOver k).graph.vertexCount
          (P.partVertices_length_pos k)
          ((c k).variant.permutation.forward ((c k).variant.permutation.backward
            ((ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount).encode b y)))).1
        (ScopeCode.forFinDecode (P.decompositionPartOver k).graph.vertexCount
          (P.partVertices_length_pos k)
          ((c k).variant.permutation.forward ((c k).variant.permutation.backward
            ((ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount).encode b y)))).2 =
        ρ k b y
    rw [(c k).variant.permutation.rightInv,
      ScopeCode.forFinDecode_encode (P.decompositionPartOver k).graph.vertexCount
        (P.partVertices_length_pos k)]
  have hfun' : (fun v x => ScopedTerm.substAcross (ρ k) ((c k).solution.substitution v x)) =
      ζ k := by
    funext v x
    exact (hρ k v x).symm
  rw [ScopedTerm.substAcross_fromTerm_rename_toSource, hfun, ScopedTerm.substAcross_comp, hfun']
  exact ScopedTerm.substAcross_fromTerm_of_eq (ζ k) a θ (P.partVertex k a) κ (fun _ => rfl) t

/-- **The carried solution solves every link**: a family `τ` with the property of
`exists_contractedSolution`, for a solution `θ` of `δ`, unifies the underlying rays of `V` at the
two ends of every link (`linkEnd_underlying`), in any finite scope. -/
theorem contractedSolution_solves
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hθ : ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e))
    {n : Nat} (κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin n))
    (τ : Fin P.partCount → Nat → ScopedTerm σ (Fin n))
    (hτ : ∀ (k : Fin P.partCount) (a : Fin (P.decompositionPartOver k).graph.vertexCount)
        (t : Term σ),
        ScopedTerm.substAcross τ (ScopedTerm.fromTerm k
          (Term.rename (c k).variant.permutation.backward
            ((ScopedTerm.subst (c k).solution.substitution
              (ScopedTerm.fromTerm a t)).toSource
              (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)))) =
          ScopedTerm.substAcross κ (ScopedTerm.subst θ
            (ScopedTerm.fromTerm (P.partVertex k a) t)))
    (j : Fin P.links.length) :
    ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart P j true) (Term.underlying
        (V.rayAt _ (linkEndPos c hi j true)).value)) =
      ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart P j false) (Term.underlying
        (V.rayAt _ (linkEndPos c hi j false)).value)) := by
  have side : ∀ b : Bool,
      ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart P j b) (Term.underlying
        (V.rayAt _ (linkEndPos c hi j b)).value)) =
        ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm (linkEndVertex P j b)
          (Term.underlying (linkEndRay P j b).value))) := fun b =>
    (congrArg (fun T => ScopedTerm.substAcross τ (ScopedTerm.fromTerm (linkEndPart P j b) T))
      (linkEnd_underlying c hi j b)).trans
      ((hτ (linkEndPart P j b) (linkEndLocal P j b).vertex
        (Term.underlying (linkEndRay P j b).value)).trans
        (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ
          (ScopedTerm.fromTerm v (Term.underlying (linkEndRay P j b).value))))
          (P.partVertex_localVertex _)))
  exact (side true).trans ((congrArg (ScopedTerm.substAcross κ) (hθ (P.linkAt j))).trans
    (side false).symm)

/-- **One solution at every link**: a solution of `δ`, carried to the contracted stars
(`exists_contractedSolution`), unifies the underlying rays at the two ends of every link
(`contractedSolution_solves`). -/
theorem exists_linkSolution (hc : (presentedDiagramOver δ).correct2022) :
    ∃ τ : Fin P.partCount → Nat → ScopedTerm σ (Fin P.partCount),
      ∀ j : Fin P.links.length,
        ScopedTerm.subst τ (ScopedTerm.fromTerm (linkEndPart P j true) (Term.underlying
            (V.rayAt _ (linkEndPos c hi j true)).value)) =
          ScopedTerm.subst τ (ScopedTerm.fromTerm (linkEndPart P j false) (Term.underlying
            (V.rayAt _ (linkEndPos c hi j false)).value)) := by
  obtain ⟨θ, hθ⟩ := hc
  have hm : 0 < P.partCount := Nat.lt_of_le_of_lt (Nat.zero_le _)
    (P.partOf ⟨0, δ.connected.1⟩).isLt
  let κ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin P.partCount) :=
    fun _ y => .var ⟨0, hm⟩ y
  obtain ⟨τ, hτ⟩ := exists_contractedSolution c θ hθ κ
  exact ⟨τ, fun j => (ScopedTerm.substAcross_sameScope τ _).symm.trans
    ((contractedSolution_solves c hi θ hθ κ τ hτ j).trans
      (ScopedTerm.substAcross_sameScope τ _))⟩

/-- **The rays of `V` at the two ends of a link are dual**, with `R` objective: they are plain
instances of the link's rays, renamed (`linkEnd_value_subst`), which are a colour and its opposite
applied to plain arguments (`ObjectiveRay.dual_prefix`), and one solution unifies their underlying
terms (`exists_linkSolution`, `dual_prefix_of_erased_instances`). -/
theorem contractionEdge_dual (hc : (presentedDiagramOver δ).correct2022) (hobj : R.Objective)
    (j : Fin P.links.length) :
    Dual S (V.rayAt _ (linkEndPos c hi j true)).value
      (V.rayAt _ (linkEndPos c hi j false)).value := by
  obtain ⟨τ, hτ⟩ := exists_linkSolution c hi hc
  obtain ⟨pol, f, hf, u, v, hu, hv, hpu, hpv, hp, hn⟩ :=
    ObjectiveRay.dual_prefix (hobj (linkEndRay P j true)) (hobj (linkEndRay P j false))
      (linkEnd_dual P j)
  have hlink := congrArg (ScopedTerm.toSource (ScopeCode.forFin _)) (hτ j)
  rw [SourceDualDescent.toSource_subst_fromTerm, SourceDualDescent.toSource_subst_fromTerm,
    linkEnd_value_subst c hi j true, linkEnd_value_subst c hi j false, hu, hv] at hlink
  rw [linkEnd_value_subst c hi j true, linkEnd_value_subst c hi j false, hu, hv]
  refine dual_prefix_of_erased_instances S pol f hf _ _ ?_ ?_ hp hn _ _ hlink
  · exact fun i => ((hpu i).subst_closed _ fun x =>
      PlainScopedTerm.toSource _ ((c _).solution.plain_substitution _ x)).rename _
  · exact fun i => ((hpv i).subst_closed _ fun x =>
      PlainScopedTerm.toSource _ ((c _).solution.plain_substitution _ x)).rename _

end Solutions

/-! ### The contraction -/

section Contraction

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ)) (hc : (presentedDiagramOver δ).correct2022)
  (hobj : R.Objective) (mono : ∀ p f, S₀ p f → S p f)

/-- The edge of the contraction at a link. -/
noncomputable def contractionEdge (j : Fin P.links.length) : DependencyEdge V S where
  source := (c (linkEndPart P j true)).occurrence.val
  target := (c (linkEndPart P j false)).occurrence.val
  left := V.rayAt _ (linkEndPos c hi j true)
  right := V.rayAt _ (linkEndPos c hi j false)
  dual := contractionEdge_dual c hi hc hobj j

variable (P) in
/-- The skeleton of the decomposition: one vertex per part, one edge per link. -/
noncomputable abbrev contractionGraph : FiniteMultigraph :=
  (P.decompositionData mono).skeleton

/-- **The contraction's map into `V`**: each part to the occurrence of its contracted star, each
link to its edge. -/
noncomputable def contractionHomomorphism :
    GraphHomomorphism V S (contractionGraph P mono) where
  vertex k := (c k).occurrence.val
  vertexDefined k := (c k).occurrence.property
  edge j := contractionEdge c hi hc hobj j
  preservesSource _ := rfl
  preservesTarget _ := rfl

/-- The contraction's presentation. -/
noncomputable def contractionDiagramPresentation : DiagramPresentation V S :=
  ⟨contractionGraph P mono, contractionHomomorphism c hi hc hobj mono⟩

/-- The ports of the contraction at the ends of a link: the positions of the link's ends in the
contracted stars of their parts. For M5. -/
theorem contraction_port (j : Fin P.links.length) (b : Bool) :
    cond b ((contractionDiagramPresentation c hi hc hobj mono).leftPort j)
        ((contractionDiagramPresentation c hi hc hobj mono).rightPort j) =
      ⟨linkEndPart P j b, (linkEndPos c hi j b).val⟩ := by
  cases b <;> rfl

/-- The port of `δ` at a position of a contracted star: the free port of the part that the
position corresponds to (`contractedPort`), lifted to `δ`. -/
noncomputable def positionOrigin (k : Fin P.partCount) (z : Fin (V.starAt (c k).occurrence).1) :
    RayPort δ.presentation.graph :=
  P.liftPort k ((contractedPort c k).forward z).val

/-- **The port of `δ` a port of the contraction comes from**: `positionOrigin` at the positions
of the contracted star, and a dummy port at the first vertex of the part elsewhere. For M5. -/
noncomputable def portOrigin (k : Fin P.partCount) (z : Nat) : RayPort δ.presentation.graph :=
  if hz : z < (V.starAt (c k).occurrence).1 then positionOrigin c k ⟨z, hz⟩
  else ⟨P.partVertex k (P.firstLocal k), z⟩

/-- At a position of the contracted star, `portOrigin` is `positionOrigin`. -/
theorem portOrigin_of_lt (k : Fin P.partCount) {z : Nat} (hz : z < (V.starAt (c k).occurrence).1) :
    portOrigin c k z = positionOrigin c k ⟨z, hz⟩ := by
  unfold portOrigin
  exact dite_eq_left hz

/-- The port of `δ` an end of a link of the contraction comes from is the link's end. -/
theorem portOrigin_linkEnd (j : Fin P.links.length) (b : Bool) :
    portOrigin c (linkEndPart P j b) (linkEndPos c hi j b).val =
      cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)) := by
  unfold portOrigin
  rw [dite_eq_left (linkEndPos c hi j b).isLt]
  exact (congrArg (fun q : {p // FreePort (P.decompositionPartOver (linkEndPart P j b)) p} =>
      P.liftPort (linkEndPart P j b) q.val)
    ((contractedPort c (linkEndPart P j b)).rightInv (linkEndFree P hi j b))).trans
    (liftPort_linkEndLocal P j b)

/-- **No two ends of links of the contraction are at one port**, as `δ` is ray-injective. -/
theorem contraction_ends_distinct (j : Fin P.links.length) (b : Bool) (j' : Fin P.links.length)
    (b' : Bool)
    (heq : cond b ((contractionDiagramPresentation c hi hc hobj mono).leftPort j)
        ((contractionDiagramPresentation c hi hc hobj mono).rightPort j) =
      cond b' ((contractionDiagramPresentation c hi hc hobj mono).leftPort j')
        ((contractionDiagramPresentation c hi hc hobj mono).rightPort j')) :
    j = j' ∧ b = b' := by
  rw [contraction_port, contraction_port] at heq
  have ho := congrArg (fun q : RayPort (contractionGraph P mono) =>
    portOrigin c q.vertex q.position) heq
  simp only at ho
  rw [portOrigin_linkEnd, portOrigin_linkEnd] at ho
  have hj : P.linkAt j = P.linkAt j' :=
    hi _ _ _ (linkAt_usedBy P j b) (ho ▸ linkAt_usedBy P j' b')
  have hj' := P.linkAt_injective hj
  subst hj'
  refine ⟨rfl, ?_⟩
  cases b <;> cases b'
  · rfl
  · exact absurd ho.symm (δ.rayLinksSimple.1 _)
  · exact absurd ho (δ.rayLinksSimple.1 _)
  · rfl

/-- **The contraction's ray links are simple**: no two ends of links share a port. -/
theorem contraction_simple : SimpleRayLinks (contractionDiagramPresentation c hi hc hobj mono) := by
  constructor
  · intro j hj
    exact absurd (contraction_ends_distinct c hi hc hobj mono j true j false hj).2 (by decide)
  · intro j j' hne hlink
    rcases hlink with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne (contraction_ends_distinct c hi hc hobj mono j true j' true h1).1
    · exact hne (contraction_ends_distinct c hi hc hobj mono j true j' false h1).1

/-- **The contraction**, presented on `V`: one vertex per part, at the occurrence of its
contracted star, and one edge per link, between the positions of the link's ends
(`linkEndPos`). Its graph is the skeleton of the decomposition. For M5. -/
noncomputable def contraction : PresentedDiagram V S where
  presentation := contractionDiagramPresentation c hi hc hobj mono
  connected := P.decompositionData_skeleton_connected mono
  rayLinksSimple := contraction_simple c hi hc hobj mono

/-- **The contraction is ray-injective.** -/
theorem contraction_rayInjective :
    DiagramRayInjective (presentedDiagramOver (contraction c hi hc hobj mono)) := by
  intro p e f he hf
  have key : ∀ e' : Fin P.links.length,
      PortUsedBy (presentedDiagramOver (contraction c hi hc hobj mono)) p e' →
        ∃ b, cond b ((contractionDiagramPresentation c hi hc hobj mono).leftPort e')
          ((contractionDiagramPresentation c hi hc hobj mono).rightPort e') = p := by
    intro e' he'
    rcases he' with he' | he'
    · exact ⟨true, he'⟩
    · exact ⟨false, he'⟩
  obtain ⟨b, hb⟩ := key e he
  obtain ⟨b', hb'⟩ := key f hf
  exact (contraction_ends_distinct c hi hc hobj mono e b f b' (hb.trans hb'.symm)).1

/-- **The contraction is correct**: the substitution of `exists_linkSolution` solves its
equations, one at each link. -/
theorem contraction_correct :
    (presentedDiagramOver (contraction c hi hc hobj mono)).correct2022 := by
  obtain ⟨τ, hτ⟩ := exists_linkSolution c hi hc
  exact ⟨τ, hτ⟩

end Contraction

/-! ### The free ports -/

section FreePorts

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ)) (hc : (presentedDiagramOver δ).correct2022)
  (hobj : R.Objective) (mono : ∀ p f, S₀ p f → S p f)

/-- **`portOrigin` tells the ports of the contraction apart**: positions of the contracted stars
go to distinct ports of `δ`. -/
theorem portOrigin_injective {k k' : Fin P.partCount} {z z' : Nat}
    (hz : z < (V.starAt (c k).occurrence).1) (hz' : z' < (V.starAt (c k').occurrence).1)
    (heq : portOrigin c k z = portOrigin c k' z') : k = k' ∧ z = z' := by
  unfold portOrigin at heq
  rw [dite_eq_left hz, dite_eq_left hz'] at heq
  have hk : k = k' := by
    have hv := congrArg (fun Q : RayPort δ.presentation.graph => P.partOf Q.vertex) heq
    exact (P.partOf_partVertex k _).symm.trans (hv.trans (P.partOf_partVertex k' _))
  subst hk
  have hq := P.liftPort_injective k heq
  have hq' := (contractedPort c k).forward_injective (Subtype.ext hq)
  exact ⟨rfl, congrArg Fin.val hq'⟩

/-- **The port of `δ` behind a position of a contracted star is free** when no link of the
contraction ends there: it is available, the part's free port being so; no edge of a part uses
it, the part's port being free; and a link of `δ` using it would end at that position of the
contraction (`portOrigin_linkEnd`, `portOrigin_injective`). -/
theorem positionOrigin_free (k : Fin P.partCount) (z : Nat) (hz : z < (V.starAt (c k).occurrence).1)
    (hnotinc : ¬ PortIncident (presentedDiagramOver (contraction c hi hc hobj mono)) ⟨k, z⟩) :
    FreePort (presentedDiagramOver δ) (positionOrigin (δ := δ) c k ⟨z, hz⟩) := by
  let fp := (contractedPort c k).forward ⟨z, hz⟩
  have hnopart := ((P.decompositionPart_freePort_iff k fp.val).mp fp.property).2
  refine ⟨portAvailable_of_ray _ _ ((P.decompositionPartOver k).freeRay fp)
    ((P.decompositionPartOver k).freeRay_index fp), ?_⟩
  rintro ⟨e', he'⟩
  have hmem : e' ∈ P.links := P.mem_links.mpr (hnopart e' he')
  let j' := P.linkNumbering.backward ⟨e', hmem⟩
  have hj' : P.linkAt j' = e' := P.linkAt_backward e' hmem
  have hend : ∃ b', cond b' (δ.presentation.leftPort (P.linkAt j'))
      (δ.presentation.rightPort (P.linkAt j')) = positionOrigin c k ⟨z, hz⟩ := by
    rw [hj']
    rcases he' with he' | he'
    · exact ⟨true, he'⟩
    · exact ⟨false, he'⟩
  obtain ⟨b', hb'⟩ := hend
  have ho := (portOrigin_linkEnd c hi j' b').trans (hb'.trans (portOrigin_of_lt c k hz).symm)
  obtain ⟨hk', hz'⟩ := portOrigin_injective c (linkEndPos c hi j' b').isLt hz ho
  apply hnotinc
  refine ⟨j', ?_⟩
  have hport := contraction_port c hi hc hobj mono j' b'
  cases b'
  · exact Or.inr (hport.trans (RayPort.ext hk' hz'))
  · exact Or.inl (hport.trans (RayPort.ext hk' hz'))

/-- An available port of the contraction is a position of its contracted star. -/
theorem contraction_position_lt {q : RayPort (contractionGraph P mono)}
    (hq : PortAvailable (presentedDiagramOver (contraction c hi hc hobj mono)) q) :
    q.position < (V.starAt (c q.vertex).occurrence).1 := by
  obtain ⟨r, hr⟩ :=
    (presentedDiagramOver (contraction c hi hc hobj mono)).rawRayAtAvailablePort q hq
  have hs : V.starAt (c q.vertex).occurrence = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  rw [hs, ← hr]
  exact r.index.isLt

/-- **The port of `δ` a free port of the contraction comes from is free**
(`positionOrigin_free`). -/
theorem portOrigin_free
    (q : {q // FreePort (presentedDiagramOver (contraction c hi hc hobj mono)) q}) :
    FreePort (presentedDiagramOver δ) (portOrigin (δ := δ) c q.val.vertex q.val.position) := by
  have hz := contraction_position_lt c hi hc hobj mono q.property.1
  rw [portOrigin_of_lt c q.val.vertex hz]
  exact positionOrigin_free c hi hc hobj mono q.val.vertex q.val.position hz q.property.2

variable (P) in
/-- The port of its part at a free port of `δ` is free. -/
theorem partPort_free (p : {p // FreePort (presentedDiagramOver δ) p}) :
    FreePort (P.decompositionPartOver (P.partOf p.val.vertex))
      ⟨P.localVertex p.val.vertex, p.val.position⟩ := by
  have hlift : P.liftPort (P.partOf p.val.vertex) ⟨P.localVertex p.val.vertex, p.val.position⟩ =
      p.val :=
    RayPort.ext (P.partVertex_localVertex _) rfl
  exact (P.decompositionPart_freePort_iff _ _).mpr
    ⟨(congrArg (PortAvailable (presentedDiagramOver δ)) hlift).mpr p.property.1,
      fun e he _ => p.property.2
        ⟨e, (congrArg (fun x => PortUsedBy (presentedDiagramOver δ) x e) hlift).mp he⟩⟩

/-- **The port of the contraction at a free port of `δ`**: at the part of its vertex, at the
position of the contracted star that corresponds to the part's free port there
(`contractedPort`). For M5. -/
noncomputable def contractionPortOf (p : {p // FreePort (presentedDiagramOver δ) p}) :
    RayPort (contractionGraph P mono) :=
  ⟨P.partOf p.val.vertex,
    ((contractedPort c (P.partOf p.val.vertex)).backward ⟨_, partPort_free P p⟩).val⟩

/-- `portOrigin` undoes `contractionPortOf`. -/
theorem portOrigin_contractionPortOf (p : {p // FreePort (presentedDiagramOver δ) p}) :
    portOrigin c (contractionPortOf c mono p).vertex (contractionPortOf c mono p).position =
      p.val :=
  (portOrigin_of_lt c (P.partOf p.val.vertex)
    ((contractedPort c (P.partOf p.val.vertex)).backward ⟨_, partPort_free P p⟩).isLt).trans
    ((congrArg (fun q : {q // FreePort (P.decompositionPartOver (P.partOf p.val.vertex)) q} =>
        P.liftPort (P.partOf p.val.vertex) q.val)
      ((contractedPort c (P.partOf p.val.vertex)).rightInv ⟨_, partPort_free P p⟩)).trans
      (RayPort.ext (P.partVertex_localVertex _) rfl))

/-- The port of the contraction at a free port of `δ` is free: it is a position of its
contracted star, and a link ending there would use the free port of `δ` (`portOrigin_linkEnd`). -/
theorem contractionPortOf_free (p : {p // FreePort (presentedDiagramOver δ) p}) :
    FreePort (presentedDiagramOver (contraction c hi hc hobj mono))
      (contractionPortOf c mono p) := by
  refine ⟨portAvailable_of_ray _ _ (V.rayAt (c (P.partOf p.val.vertex)).occurrence
    ((contractedPort c (P.partOf p.val.vertex)).backward ⟨_, partPort_free P p⟩)) rfl, ?_⟩
  rintro ⟨j, hj⟩
  have hend : ∃ b, cond b ((contractionDiagramPresentation c hi hc hobj mono).leftPort j)
      ((contractionDiagramPresentation c hi hc hobj mono).rightPort j) =
        contractionPortOf c mono p := by
    rcases hj with hj | hj
    · exact ⟨true, hj⟩
    · exact ⟨false, hj⟩
  obtain ⟨b, hb⟩ := hend
  have hb' : (⟨linkEndPart P j b, (linkEndPos c hi j b).val⟩ : RayPort (contractionGraph P mono)) =
      contractionPortOf c mono p :=
    (contraction_port c hi hc hobj mono j b).symm.trans hb
  have ho : cond b (δ.presentation.leftPort (P.linkAt j)) (δ.presentation.rightPort (P.linkAt j)) =
      p.val :=
    (portOrigin_linkEnd c hi j b).symm.trans
      ((congrArg (fun q : RayPort (contractionGraph P mono) => portOrigin c q.vertex q.position)
        hb').trans (portOrigin_contractionPortOf c mono p))
  apply p.property.2
  refine ⟨P.linkAt j, ?_⟩
  cases b
  · exact Or.inr ho
  · exact Or.inl ho

/-- **The free ports of the contraction are those of `δ`**: forwards through `portOrigin`,
backwards through `contractionPortOf`. For M5. -/
noncomputable def contractionFreePorts :
    IndexBijection {q // FreePort (presentedDiagramOver (contraction c hi hc hobj mono)) q}
      {p // FreePort (presentedDiagramOver δ) p} where
  forward q :=
    ⟨portOrigin (δ := δ) c q.val.vertex q.val.position, portOrigin_free c hi hc hobj mono q⟩
  backward p := ⟨contractionPortOf c mono p, contractionPortOf_free c hi hc hobj mono p⟩
  leftInv q := by
    apply Subtype.ext
    let p : {p // FreePort (presentedDiagramOver δ) p} :=
      ⟨portOrigin (δ := δ) c q.val.vertex q.val.position, portOrigin_free c hi hc hobj mono q⟩
    have hz : (contractionPortOf c mono p).position <
        (V.starAt (c (contractionPortOf c mono p).vertex).occurrence).1 :=
      ((contractedPort c (P.partOf p.val.vertex)).backward ⟨_, partPort_free P p⟩).isLt
    obtain ⟨hk, hz'⟩ := portOrigin_injective c hz
      (contraction_position_lt c hi hc hobj mono q.property.1)
      (portOrigin_contractionPortOf c mono p)
    exact RayPort.ext hk hz'
  rightInv p := Subtype.ext (portOrigin_contractionPortOf c mono p)

/-- The port of `δ` at a free port of the contraction, `positionOrigin` at its position. -/
theorem contractionFreePorts_forward
    (q : {q // FreePort (presentedDiagramOver (contraction c hi hc hobj mono)) q}) :
    ((contractionFreePorts c hi hc hobj mono).forward q).val =
      positionOrigin c q.val.vertex
        ⟨q.val.position, contraction_position_lt c hi hc hobj mono q.property.1⟩ :=
  portOrigin_of_lt c q.val.vertex _

end FreePorts

/-! ### The outputs -/

section Outputs

variable (c : ∀ k : Fin P.partCount, ContractedStar (P.decompositionPartOver k) V)
  (hi : DiagramRayInjective (presentedDiagramOver δ)) (hc : (presentedDiagramOver δ).correct2022)
  (hobj : R.Objective) (mono : ∀ p f, S₀ p f → S p f)

/-- The free ray term at a free port is that of any ray at the port's vertex and position. -/
private theorem freeRayTerm_of_ray {Φ : Constellation σ} {A : Bool → Nat → Prop}
    (D : DiagramOver Φ A) (p : {p // FreePort D p}) {v : Fin D.graph.vertexCount}
    (r : IndexedRay D.raw (D.diagram.presentation.map.vertex v)) (hv : p.val.vertex = v)
    (hr : r.index.val = p.val.position) :
    D.freeRayTerm p = ScopedTerm.fromTerm v r.value := by
  subst hv
  exact DiagramOver.freeRayTerm_witness ⟨p.val, r, hr, p.property⟩

/-- The free ray term of the contraction at a free port: the ray of the contracted star at its
position. -/
theorem freeRayTerm_contraction
    (q : {q // FreePort (presentedDiagramOver (contraction c hi hc hobj mono)) q}) :
    (presentedDiagramOver (contraction c hi hc hobj mono)).freeRayTerm q =
      ScopedTerm.fromTerm q.val.vertex ((V.starAt (c q.val.vertex).occurrence).2
        ⟨q.val.position, contraction_position_lt c hi hc hobj mono q.property.1⟩) :=
  freeRayTerm_of_ray _ q (v := q.val.vertex)
    (V.rayAt (c q.val.vertex).occurrence
      ⟨q.val.position, contraction_position_lt c hi hc hobj mono q.property.1⟩) rfl rfl

/-- The free ray term of `δ` at the lift of a free port of a part: the part's free ray, at the
part's vertex. -/
theorem freeRayTerm_lift (p : {p // FreePort (presentedDiagramOver δ) p}) (k : Fin P.partCount)
    (fq : {q // FreePort (P.decompositionPartOver k) q}) (hp : p.val = P.liftPort k fq.val) :
    (presentedDiagramOver δ).freeRayTerm p =
      ScopedTerm.fromTerm (P.partVertex k fq.val.vertex)
        ((P.decompositionPartOver k).freeRay fq).value :=
  freeRayTerm_of_ray _ p (v := P.partVertex k fq.val.vertex)
    ((P.decompositionPartOver k).freeRay fq) (congrArg RayPort.vertex hp)
    (((P.decompositionPartOver k).freeRay_index fq).trans (congrArg RayPort.position hp).symm)

/-- **The contraction's output goes to `δ`'s.** A principal solution of `δ`, carried to the
contracted stars (`exists_contractedSolution`), solves the contraction
(`contractedSolution_solves`), so it factors through the contraction's principal solution; at a
free port of the contraction, it gives `δ`'s output at the corresponding free port. -/
theorem contraction_output_instance (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (contraction c hi hc hobj mono)).PrincipalProblemSolution) :
    ∃ μ : Fin P.partCount → Nat → ScopedTerm σ (Fin δ.presentation.graph.vertexCount),
      ∀ q, ScopedTerm.substAcross μ (uE.actualisation q) =
        uD.actualisation ((contractionFreePorts c hi hc hobj mono).forward q) := by
  let κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount) := fun v y => .var v y
  obtain ⟨τ, hτ⟩ := exists_contractedSolution c uD.substitution uD.solves κ
  obtain ⟨μ, hμ⟩ := uE.factor_substAcross ⟨0, (contraction c hi hc hobj mono).connected.1⟩ τ
    (contractedSolution_solves c hi uD.substitution uD.solves κ τ hτ)
  refine ⟨μ, fun q => ?_⟩
  have hz := contraction_position_lt c hi hc hobj mono q.property.1
  have hμ' : (fun k z => ScopedTerm.substAcross μ (uE.substitution k z)) = τ :=
    funext fun k => funext fun z => (hμ k z).symm
  have hL : ScopedTerm.substAcross μ (uE.actualisation q) =
      ScopedTerm.subst uD.substitution (ScopedTerm.fromTerm
        (P.partVertex q.val.vertex
          ((contractedPort c q.val.vertex).forward ⟨q.val.position, hz⟩).val.vertex)
        ((P.decompositionPartOver q.val.vertex).freeRay
          ((contractedPort c q.val.vertex).forward ⟨q.val.position, hz⟩)).value) := by
    refine (ScopedTerm.substAcross_comp uE.substitution μ _).trans ?_
    rw [hμ', freeRayTerm_contraction c hi hc hobj mono q,
      contractedStar_value c q.val.vertex ⟨q.val.position, hz⟩]
    exact (hτ _ _ _).trans (ScopedTerm.substAcross_var _)
  exact hL.trans (congrArg (ScopedTerm.subst uD.substitution)
    (freeRayTerm_lift ((contractionFreePorts c hi hc hobj mono).forward q) q.val.vertex
      ((contractedPort c q.val.vertex).forward ⟨q.val.position, hz⟩)
      (portOrigin_of_lt c q.val.vertex hz))).symm

/-- **`δ`'s output goes to the contraction's.** The contraction's principal solution, read on
each part's variables through the variant of its contracted star, after the part's principal
solution, solves `δ`: the edges of a part by the part's solution, the links by the contraction's
(`linkEnd_underlying`). So it factors through `δ`'s principal solution; at a free port of `δ`, it
gives the contraction's output at the corresponding free port. -/
theorem lift_output_instance (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (contraction c hi hc hobj mono)).PrincipalProblemSolution) :
    ∃ ν : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin P.partCount),
      ∀ p, ScopedTerm.substAcross ν (uD.actualisation p) =
        uE.actualisation ((contractionFreePorts c hi hc hobj mono).backward p) := by
  let G : (k : Fin P.partCount) → Fin (P.decompositionPartOver k).graph.vertexCount → Nat →
      ScopedTerm σ (Fin P.partCount) := fun k b y =>
    uE.substitution k ((c k).variant.permutation.backward
      ((ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount).encode b y))
  let F : (Σ k : Fin P.partCount, Fin (P.partVertices k).length) → Nat →
      ScopedTerm σ (Fin P.partCount) := fun s x =>
    ScopedTerm.substAcross (G s.1) ((c s.1).solution.substitution s.2 x)
  let ζ : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin P.partCount) :=
    fun v x => F ⟨P.partOf v, P.localVertex v⟩ x
  have hZ : ∀ (k : Fin P.partCount) (a : Fin (P.partVertices k).length) (t : Term σ),
      ScopedTerm.substAcross ζ (ScopedTerm.fromTerm (P.partVertex k a) t) =
        ScopedTerm.substAcross (G k) (ScopedTerm.subst (c k).solution.substitution
          (ScopedTerm.fromTerm a t)) :=
    fun k a t => ScopedTerm.substAcross_fromTerm_of_eq ζ _ (c k).solution.substitution a (G k)
      (fun x => congrArg (fun s => F s x) (P.sigma_partVertex k a)) t
  have hpart : ∀ (k : Fin P.partCount) (f : Fin (P.partEdges k).length),
      ScopedTerm.substAcross ζ
          ((presentedDiagramOver δ).underlyingEquation (P.partEdgeAt k f)).lhs =
        ScopedTerm.substAcross ζ
          ((presentedDiagramOver δ).underlyingEquation (P.partEdgeAt k f)).rhs := by
    intro k f
    let L := Term.underlying (δ.presentation.map.edge (P.partEdgeAt k f)).left.value
    let R' := Term.underlying (δ.presentation.map.edge (P.partEdgeAt k f)).right.value
    exact ((congrArg (fun v => ScopedTerm.substAcross ζ (ScopedTerm.fromTerm v L))
      (P.partVertex_source k f).symm).trans
      ((hZ k _ L).trans
        ((congrArg (ScopedTerm.substAcross (G k)) ((c k).solution.solves f)).trans
          (hZ k _ R').symm))).trans
      (congrArg (fun v => ScopedTerm.substAcross ζ (ScopedTerm.fromTerm v R'))
        (P.partVertex_target k f))
  have hlink : ∀ j : Fin P.links.length,
      ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation (P.linkAt j)).lhs =
        ScopedTerm.substAcross ζ
          ((presentedDiagramOver δ).underlyingEquation (P.linkAt j)).rhs := by
    intro j
    have side : ∀ b : Bool, ScopedTerm.substAcross ζ (ScopedTerm.fromTerm (linkEndVertex P j b)
        (Term.underlying (linkEndRay P j b).value)) =
          ScopedTerm.subst uE.substitution (ScopedTerm.fromTerm (linkEndPart P j b)
            (Term.underlying (V.rayAt _ (linkEndPos c hi j b)).value)) := fun b =>
      (ScopedTerm.substAcross_fromTerm_of_eq ζ (linkEndVertex P j b)
        (c (linkEndPart P j b)).solution.substitution (linkEndLocal P j b).vertex
        (G (linkEndPart P j b)) (fun _ => rfl) _).trans
        ((ScopedTerm.substAcross_fromTerm_rename_toSource uE.substitution (linkEndPart P j b)
          (c (linkEndPart P j b)).variant.permutation.backward
          (ScopeCode.forFin (P.decompositionPartOver (linkEndPart P j b)).graph.vertexCount)
          (ScopedTerm.subst (c (linkEndPart P j b)).solution.substitution
            (ScopedTerm.fromTerm (linkEndLocal P j b).vertex
              (Term.underlying (linkEndRay P j b).value)))).symm.trans
          ((ScopedTerm.substAcross_sameScope uE.substitution _).trans
            (congrArg (fun T => ScopedTerm.subst uE.substitution
              (ScopedTerm.fromTerm (linkEndPart P j b) T)) (linkEnd_underlying c hi j b).symm)))
    exact (side true).trans ((uE.solves j).trans (side false).symm)
  have hζ : ∀ e, ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation e).lhs =
      ScopedTerm.substAcross ζ ((presentedDiagramOver δ).underlyingEquation e).rhs := by
    intro e
    by_cases he : P.inPart e
    · have hmem : e ∈ P.partEdges (P.partOf (δ.presentation.graph.source e)) :=
        FiniteMultigraph.mem_componentEdges.mpr ⟨he, rfl⟩
      rw [← P.partEdgeAt_backward _ e hmem]
      exact hpart _ _
    · rw [← P.linkAt_backward e (P.mem_links.mpr he)]
      exact hlink _
  obtain ⟨ν, hν⟩ := uD.factor_substAcross ⟨0, δ.connected.1⟩ ζ hζ
  refine ⟨ν, fun p => ?_⟩
  have hν' : (fun v x => ScopedTerm.substAcross ν (uD.substitution v x)) = ζ :=
    funext fun v => funext fun x => (hν v x).symm
  let k := P.partOf p.val.vertex
  let fq : {q // FreePort (P.decompositionPartOver k) q} := ⟨_, partPort_free P p⟩
  have hL : ScopedTerm.substAcross ν (uD.actualisation p) =
      ScopedTerm.substAcross (G k) (ScopedTerm.subst (c k).solution.substitution
        (ScopedTerm.fromTerm fq.val.vertex ((P.decompositionPartOver k).freeRay fq).value)) := by
    refine (ScopedTerm.substAcross_comp uD.substitution ν _).trans ?_
    rw [hν', freeRayTerm_lift p k fq (RayPort.ext (P.partVertex_localVertex _).symm rfl)]
    exact hZ k fq.val.vertex _
  have h1 := freeRayTerm_contraction c hi hc hobj mono
    ((contractionFreePorts c hi hc hobj mono).backward p)
  have h2 := contractedStar_value c k ((contractedPort c k).backward fq)
  have h3 : (contractedPort c k).forward ((contractedPort c k).backward fq) = fq :=
    (contractedPort c k).rightInv fq
  have hR : uE.actualisation ((contractionFreePorts c hi hc hobj mono).backward p) =
      ScopedTerm.substAcross (G k) (ScopedTerm.subst (c k).solution.substitution
        (ScopedTerm.fromTerm fq.val.vertex ((P.decompositionPartOver k).freeRay fq).value)) := by
    calc uE.actualisation ((contractionFreePorts c hi hc hobj mono).backward p)
        = ScopedTerm.subst uE.substitution (ScopedTerm.fromTerm k
            ((V.starAt (c k).occurrence).2 ((contractedPort c k).backward fq))) :=
          congrArg (ScopedTerm.subst uE.substitution) h1
      _ = ScopedTerm.subst uE.substitution (ScopedTerm.fromTerm k
            (Term.rename (c k).variant.permutation.backward
              ((ScopedTerm.subst (c k).solution.substitution
                (ScopedTerm.fromTerm fq.val.vertex
                  ((P.decompositionPartOver k).freeRay fq).value)).toSource
                (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount)))) := by
          rw [h2, h3]
      _ = _ := (ScopedTerm.substAcross_sameScope uE.substitution _).symm.trans
          (ScopedTerm.substAcross_fromTerm_rename_toSource uE.substitution k
            (c k).variant.permutation.backward
            (ScopeCode.forFin (P.decompositionPartOver k).graph.vertexCount) _)
  exact hL.trans hR.symm

/-- **The two outputs are equivalent along the bijection of free ports**, whichever principal
solutions are chosen. -/
theorem contraction_outputEquivalent (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (contraction c hi hc hobj mono)).PrincipalProblemSolution) :
    OutputEquivalentAlong (contractionFreePorts c hi hc hobj mono) uE.actualisation
      uD.actualisation :=
  ⟨contraction_output_instance c hi hc hobj mono uD uE,
    lift_output_instance c hi hc hobj mono uD uE⟩

end Outputs

end PartContraction

/-! ## The contracted stars of the `A`-components -/

namespace HidingContraction

/-- **The hypotheses of the contraction of a diagram `δ` over `X ⊎ W` for `B`**: those of
Lemma 2.2 (objective values meeting (W1) for `X`, `A` closed under `op` and contained in `B`, no
colour of `A` in `W`), and `δ` ray-injective, correct, and saturated against `O(X ⊎ W)`. -/
structure ComponentHypotheses (X W : EnrichedObject σ) (A B : Bool → Nat → Prop)
    (δ : PresentedDiagram (X.union W).values B) : Prop where
  objective : X.values.Objective
  wellLabelled : X.WellLabelled
  opClosed : OpClosed A
  subset : ∀ p f, A p f → B p f
  avoids : W.Avoids A
  rayInjective : DiagramRayInjective (presentedDiagramOver δ)
  correct : (presentedDiagramOver δ).correct2022
  saturated : (X.union W).SaturatedAt B (presentedDiagramOver δ)

variable {X W : EnrichedObject σ} {A B : Bool → Nat → Prop}
  {δ : PresentedDiagram (X.union W).values B}

variable (A δ) in
/-- The label of the first vertex of component `k`: even for a component at the stars of `X`, odd
for a vertex at a star of `W` (Step 0). -/
noncomputable abbrev firstLabel (k : Fin (hidingParts A δ).partCount) : Nat :=
  δ.presentation.map.vertex ((hidingParts A δ).partVertex k ((hidingParts A δ).firstLocal k))

section XStars

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (H : ComponentHypotheses X W A B δ)

include H in
/-- A component whose first vertex is at a star of `X` lies at stars of `X` (Step 0). -/
theorem xComponentAt {k : Fin (hidingParts A δ).partCount} (hk : firstLabel A δ k % 2 = 0) :
    ComponentAtX X W δ k :=
  componentAtX_of_even X W δ H.avoids hk

/-- **The class of an `A`-component at the stars of `X`** (Lemma 2.2, `componentClass`). For M5:
the component's class `κ`. -/
noncomputable def xClass (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    EnrichedClass X A :=
  componentClass X W δ H.objective H.wellLabelled H.opClosed H.subset H.avoids H.rayInjective
    H.correct H.saturated k (xComponentAt H hk)

/-- **The chosen isomorphism `φ_β`**, from the chosen presentation of the component's class onto
the component (the reverse of the paper's direction; isomorphisms invert). Both present the class.
For M5. -/
noncomputable def xIso (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    DiagramOverIsomorphism ((xClass H k hk).chosenPresentation hMGU).diagram
      (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))) :=
  Classical.choice (Quotient.exact ((xClass H k hk).chosenPresentation hMGU).represents)

/-- The chosen presentation's raw constellation is the values of `X`, renamed. -/
theorem exists_xRenaming (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    ∃ ρ : Nat → VariablePermutation,
      renameRawConstellation ρ ((xClass H k hk).chosenPresentation hMGU).diagram.raw = X.values :=
  (quotientOfRaw_eq_iff_renaming _ X.values).mp
    ((xClass H k hk).chosenPresentation hMGU).diagram.identifies

/-- **The component presents its class**, with the chosen presentation's principal solution
transported along the chosen isomorphism. -/
noncomputable def xPresentation (k : Fin (hidingParts A δ).partCount)
    (hk : firstLabel A δ k % 2 = 0) : (xClass H k hk).Presentation where
  diagram := presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))
  represents := rfl
  solution := (xIso hMGU H k hk).principalProblemSolution_transport
    (Classical.choose (exists_xRenaming hMGU H k hk))
    (Classical.choose_spec (exists_xRenaming hMGU H k hk))
    ((xClass H k hk).chosenPresentation hMGU).solution

/-- The component's principal solution, as one of the part: the component is the part
relabelled, with the same equations. -/
noncomputable def xPartSolution (k : Fin (hidingParts A δ).partCount)
    (hk : firstLabel A δ k % 2 = 0) :
    ((hidingParts A δ).decompositionPartOver k).PrincipalProblemSolution :=
  (componentMap X W δ k (xComponentAt H hk)).principalProblemSolutionBack (fun _ _ => Iff.rfl)
    (xPresentation hMGU H k hk).solution

/-- **The component's output star is a variant of the part's**: the same principal solution,
the free ports matched by `componentMap`, which keeps the rays. -/
noncomputable def xPartVariant (k : Fin (hidingParts A δ).partCount)
    (hk : firstLabel A δ k % 2 = 0) :
    (outputRawStar
        (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder
        (ScopeCode.forFin _) (xPresentation hMGU H k hk).solution.actualisation).VariantMap
      (outputRawStar ((hidingParts A δ).decompositionPartOver k).freePortOrder (ScopeCode.forFin _)
        (xPartSolution hMGU H k hk).actualisation) where
  rays := (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder.trans
    ((componentMap X W δ k (xComponentAt H hk)).freePortBijection.trans
      ((hidingParts A δ).decompositionPartOver k).freePortOrder.symm)
  permutation := VariablePermutation.identity
  maps i := by
    let q :=
      (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder.forward i
    have hray := (componentMap X W δ k (xComponentAt H hk)).freeRayTerm q.val
      (((componentMap X W δ k (xComponentAt H hk)).freePort_iff q.val).mp q.property) q.property
      (fun r hr => ⟨r.relabel (xComponentAt H hk q.val.vertex), hr, rfl⟩)
    change Term.rename id (((xPresentation hMGU H k hk).solution.actualisation q).toSource _) =
      ((xPartSolution hMGU H k hk).actualisation
        (((hidingParts A δ).decompositionPartOver k).freePortOrder.forward
          (((hidingParts A δ).decompositionPartOver k).freePortOrder.backward
            ((componentMap X W δ k (xComponentAt H hk)).freePortBijection.forward q)))).toSource _
    rw [((hidingParts A δ).decompositionPartOver k).freePortOrder.rightInv
      ((componentMap X W δ k (xComponentAt H hk)).freePortBijection.forward q), Term.rename_id]
    exact congrArg (fun t => (ScopedTerm.subst
      (xPresentation hMGU H k hk).solution.substitution t).toSource (ScopeCode.forFin _)) hray

/-- **The occurrence of `Hide_A(X) ⊎ W` at the component's class**, `2·natCode κ`. -/
noncomputable def xOcc (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    ((X.hide hMGU A).union W).values.Occurrence :=
  ⟨2 * (xClass H k hk).val.val.natCode, by
    rw [X.union_hide_values_natCode hMGU W (xClass H k hk)]
    rfl⟩

/-- The star there is the residual of the class's chosen presentation. -/
theorem xOcc_starAt (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0) :
    ((X.hide hMGU A).union W).values.starAt (xOcc hMGU H k hk) =
      ((xClass H k hk).chosenPresentation hMGU).residual.values :=
  Option.get_of_eq_some _ (X.union_hide_values_natCode hMGU W (xClass H k hk))

/-- **The contracted star of a component at the stars of `X`**: the residual `ρ_κ` of its class,
at `2·natCode κ`, a variant of the component's output star along the chosen isomorphism
(`DiagramOverIsomorphism.outputVariantMap`) and of the part's (`xPartVariant`). There is no
`execVariant`: the star of `Hide_A(X)` is the chosen residual itself. -/
noncomputable def xContracted (k : Fin (hidingParts A δ).partCount)
    (hk : firstLabel A δ k % 2 = 0) :
    ContractedStar ((hidingParts A δ).decompositionPartOver k)
      ((X.hide hMGU A).union W).values where
  occurrence := xOcc hMGU H k hk
  solution := xPartSolution hMGU H k hk
  variant := (RawStar.VariantMap.ofEq (xOcc_starAt hMGU H k hk)).trans
    (((xIso hMGU H k hk).outputVariantMap (Classical.choose (exists_xRenaming hMGU H k hk))
      (Classical.choose_spec (exists_xRenaming hMGU H k hk))
      ((xClass H k hk).chosenPresentation hMGU).solution
      ((xClass H k hk).chosenPresentation hMGU).diagram.freePortOrder
      (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder).trans
      (xPartVariant hMGU H k hk))

/-- **The rays of the contracted star are the component's free ports**: a position goes to the
free port of the chosen presentation there, carried to the component by the chosen isomorphism.
For M5. -/
theorem xContracted_port (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0)
    (z : Fin (((X.hide hMGU A).union W).values.starAt (xContracted hMGU H k hk).occurrence).1) :
    (((xContracted hMGU H k hk).variant.rays.trans
        ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val =
      mapRayPort (xIso hMGU H k hk).vertex
        (((xClass H k hk).chosenPresentation hMGU).diagram.freePortOrder.forward
          ((RawStar.VariantMap.ofEq (xOcc_starAt hMGU H k hk)).rays.forward z)).val := by
  let Wp := (xIso hMGU H k hk).freePortBijection.forward
    (((xClass H k hk).chosenPresentation hMGU).diagram.freePortOrder.forward
      ((RawStar.VariantMap.ofEq (xOcc_starAt hMGU H k hk)).rays.forward z))
  let O := (presentedDiagramOver (componentDiagram X W δ k (xComponentAt H hk))).freePortOrder
  have h1 := ((hidingParts A δ).decompositionPartOver k).freePortOrder.rightInv
    ((componentMap X W δ k (xComponentAt H hk)).freePortBijection.forward
      (O.forward (O.backward Wp)))
  have h2 := O.rightInv Wp
  exact (congrArg Subtype.val h1).trans (congrArg Subtype.val h2)

/-- **The rays of the contracted star have the labels of the component's free ports**: the
residual's labels are those of `X` at the chosen presentation's free ports
(`union_hide_label_natCode`), which the chosen isomorphism keeps (`starLabel`), and `X`'s label at
`i / 2` is the label of `X ⊎ W` at an even `i`. -/
theorem xContracted_label (k : Fin (hidingParts A δ).partCount) (hk : firstLabel A δ k % 2 = 0)
    (z : Fin (((X.hide hMGU A).union W).values.starAt (xContracted hMGU H k hk).occurrence).1) :
    ((X.hide hMGU A).union W).label (xContracted hMGU H k hk).occurrence.val z.val =
      (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
        (((xContracted hMGU H k hk).variant.rays.trans
          ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val := by
  rw [xContracted_port]
  let z' := (RawStar.VariantMap.ofEq (xOcc_starAt hMGU H k hk)).rays.forward z
  have hz : z'.val = z.val := RawStar.VariantMap.ofEq_rays_val _ z
  let q := ((xClass H k hk).chosenPresentation hMGU).diagram.freePortOrder.forward z'
  have hlabel : ((xClass H k hk).chosenPresentation hMGU).residual.labelAt z.val =
      X.label (((xClass H k hk).chosenPresentation hMGU).diagram.diagram.presentation.map.vertex
        q.val.vertex) q.val.position := by
    rw [← hz]
    exact dite_eq_left z'.isLt
  have hstar := (xIso hMGU H k hk).starLabel q.val.vertex
  have heven := X.component_even W H.avoids (presentedDiagramOver δ) hk
    ((xIso hMGU H k hk).vertex.forward q.val.vertex)
  change ((X.hide hMGU A).union W).label (2 * (xClass H k hk).val.val.natCode) z.val =
    (X.union W).label (δ.presentation.map.vertex
      ((hidingParts A δ).partVertex k ((xIso hMGU H k hk).vertex.forward q.val.vertex)))
      q.val.position
  rw [X.union_hide_label_natCode hMGU W, hlabel, hstar]
  exact (X.union_label_of_even W heven _).symm

end XStars

section WStars

variable (H : ComponentHypotheses X W A B δ)

/-- A part whose first vertex is not at a star of `X` is at a star of `W`. -/
theorem firstLabel_odd {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    firstLabel A δ k % 2 = 1 := by
  omega

include H in
/-- A part at a star of `W` has one vertex (Step 0). -/
theorem w_local {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0)
    (a : Fin ((hidingParts A δ).partVertices k).length) : a = (hidingParts A δ).firstLocal k :=
  Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq a.isLt
    (X.component_odd_vertexCount W H.avoids (presentedDiagramOver δ) (firstLabel_odd hk))))

include H in
/-- And no edge (Step 0). -/
theorem w_edgeCount {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    ((hidingParts A δ).decompositionPartOver k).graph.edgeCount = 0 :=
  X.component_odd_edgeCount W H.avoids (presentedDiagramOver δ) (firstLabel_odd hk)

/-- The occurrence of `W` at a part at a star of `W`: the star of its vertex. -/
noncomputable def wOcc {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    W.values.Occurrence :=
  ⟨firstLabel A δ k / 2, by
    have hd : (X.values.disjointUnion W.values (firstLabel A δ k)).isSome :=
      δ.presentation.map.vertexDefined _
    rwa [RawConstellation.disjointUnion_of_odd X.values W.values (firstLabel_odd hk)] at hd⟩

/-- The ray at a position of that star, as a ray of `X ⊎ W` at the part's vertex. -/
noncomputable def wRay {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0)
    (z : Fin (W.values.starAt (wOcc hk)).1) : IndexedRay (X.union W).values (firstLabel A δ k) :=
  (W.values.rayAt (wOcc hk) z).relabel
    (RawConstellation.disjointUnion_of_odd X.values W.values (firstLabel_odd hk))

include H in
/-- Every position of that star is a free port of the part, which has no edge. -/
theorem w_free {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0)
    (z : Fin (W.values.starAt (wOcc hk)).1) :
    FreePort ((hidingParts A δ).decompositionPartOver k) ⟨(hidingParts A δ).firstLocal k, z.val⟩ :=
  ⟨portAvailable_of_ray _ _ (wRay hk z) rfl, fun ⟨e, _⟩ =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq e.isLt (w_edgeCount H hk))⟩

include H in
private theorem w_position_lt {k : Fin (hidingParts A δ).partCount}
    (hk : ¬ firstLabel A δ k % 2 = 0)
    (p : {p // FreePort ((hidingParts A δ).decompositionPartOver k) p}) :
    p.val.position < (W.values.starAt (wOcc hk)).1 := by
  obtain ⟨r, hr⟩ := ((hidingParts A δ).decompositionPartOver k).rawRayAtAvailablePort p.val
    p.property.1
  let r' : IndexedRay (X.union W).values (firstLabel A δ k) :=
    r.castOcc (congrArg (fun a => δ.presentation.map.vertex ((hidingParts A δ).partVertex k a))
      (w_local H hk p.val.vertex))
  have hs : W.values.starAt (wOcc hk) = ⟨r'.count, r'.star⟩ :=
    Option.get_of_eq_some _
      ((RawConstellation.disjointUnion_of_odd X.values W.values (firstLabel_odd hk)).symm.trans
        r'.found)
  rw [hs, ← hr]
  exact r.index.isLt

/-- **The ray positions of that star are the part's free ports.** For M5. -/
noncomputable def wPorts {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    IndexBijection (Fin (W.values.starAt (wOcc hk)).1)
      {p // FreePort ((hidingParts A δ).decompositionPartOver k) p} where
  forward z := ⟨⟨(hidingParts A δ).firstLocal k, z.val⟩, w_free H hk z⟩
  backward p := ⟨p.val.position, w_position_lt H hk p⟩
  leftInv _ := rfl
  rightInv p := Subtype.ext (RayPort.ext (w_local H hk p.val.vertex).symm rfl)

/-- **The star of `W` at a part at a star of `W` is a variant of the part's output star**, with
no edge to solve (`PrincipalProblemSolution.ofNoEdges`): the same rays, at the part's free ports,
with the identity renaming, as the part has one vertex. -/
noncomputable def wVariant {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    (W.values.starAt (wOcc hk)).VariantMap
      (outputRawStar ((hidingParts A δ).decompositionPartOver k).freePortOrder (ScopeCode.forFin _)
        (DiagramOver.PrincipalProblemSolution.ofNoEdges ((hidingParts A δ).decompositionPartOver k)
          (w_edgeCount H hk)).actualisation) where
  rays := (wPorts H hk).trans ((hidingParts A δ).decompositionPartOver k).freePortOrder.symm
  permutation := VariablePermutation.identity
  maps z := by
    have hcode : ∀ t : Term σ,
        Term.rename ((ScopeCode.forFin
          ((hidingParts A δ).decompositionPartOver k).graph.vertexCount).encode
          ((hidingParts A δ).firstLocal k)) t = t := by
      intro t
      have h1 : (ScopeCode.forFin
          ((hidingParts A δ).decompositionPartOver k).graph.vertexCount).encode
          ((hidingParts A δ).firstLocal k) = id := funext fun x => by
        show ((hidingParts A δ).decompositionPartOver k).graph.vertexCount * x + 0 = x
        rw [show ((hidingParts A δ).decompositionPartOver k).graph.vertexCount = 1 from
          X.component_odd_vertexCount W H.avoids (presentedDiagramOver δ) (firstLabel_odd hk)]
        omega
      rw [h1, Term.rename_id]
    have hfree : ((hidingParts A δ).decompositionPartOver k).freeRayTerm ((wPorts H hk).forward z) =
        ScopedTerm.fromTerm (ι := Fin ((hidingParts A δ).decompositionPartOver k).graph.vertexCount)
          ((hidingParts A δ).firstLocal k) (wRay hk z).value :=
      DiagramOver.freeRayTerm_witness (δ := (hidingParts A δ).decompositionPartOver k)
        ⟨⟨(hidingParts A δ).firstLocal k, z.val⟩, wRay hk z, rfl, w_free H hk z⟩
    change Term.rename id ((W.values.starAt (wOcc hk)).2 z) =
      ((DiagramOver.PrincipalProblemSolution.ofNoEdges ((hidingParts A δ).decompositionPartOver k)
        (w_edgeCount H hk)).actualisation
          (((hidingParts A δ).decompositionPartOver k).freePortOrder.forward
            (((hidingParts A δ).decompositionPartOver k).freePortOrder.backward
              ((wPorts H hk).forward z)))).toSource (ScopeCode.forFin _)
    rw [((hidingParts A δ).decompositionPartOver k).freePortOrder.rightInv
        ((wPorts H hk).forward z),
      Term.rename_id, DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation
        ((hidingParts A δ).decompositionPartOver k) (w_edgeCount H hk) ((wPorts H hk).forward z),
      hfree, ScopedTerm.toSource_fromTerm
        (ScopeCode.forFin ((hidingParts A δ).decompositionPartOver k).graph.vertexCount)
        ((hidingParts A δ).firstLocal k) (wRay hk z).value, hcode]
    rfl

/-- **The contracted star of a part at a star of `W`**: that star, at the same odd index of
`Hide_A(X) ⊎ W`. -/
noncomputable def wContracted (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    ContractedStar ((hidingParts A δ).decompositionPartOver k)
      ((X.hide hMGU A).union W).values where
  occurrence := (RawConstellation.disjointUnionOccurrences (X.hide hMGU A).values W.values).backward
    (.inr (wOcc hk))
  solution := DiagramOver.PrincipalProblemSolution.ofNoEdges _ (w_edgeCount H hk)
  variant := (RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr _ _ _)).trans
    (wVariant H hk)

/-- It is at the vertex's own index. -/
theorem wContracted_occurrence (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0) :
    (wContracted H hMGU hk).occurrence.val = firstLabel A δ k := by
  change 2 * (firstLabel A δ k / 2) + 1 = firstLabel A δ k
  have := firstLabel_odd hk
  omega

/-- **Its rays have the labels of the part's free ports**: the labels of `W` there, in both
unions. -/
theorem wContracted_label (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {k : Fin (hidingParts A δ).partCount} (hk : ¬ firstLabel A δ k % 2 = 0)
    (z : Fin (((X.hide hMGU A).union W).values.starAt (wContracted H hMGU hk).occurrence).1) :
    ((X.hide hMGU A).union W).label (wContracted H hMGU hk).occurrence.val z.val =
      (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
        (((wContracted H hMGU hk).variant.rays.trans
          ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val := by
  have hport : (((wContracted H hMGU hk).variant.rays.trans
      ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val =
      ⟨(hidingParts A δ).firstLocal k,
        ((RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr
          (X.hide hMGU A).values W.values (wOcc hk))).rays.forward z).val⟩ :=
    congrArg Subtype.val (((hidingParts A δ).decompositionPartOver k).freePortOrder.rightInv
      ((wPorts H hk).forward ((RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr
        (X.hide hMGU A).values W.values (wOcc hk))).rays.forward z)))
  have hpos : ((RawStar.VariantMap.ofEq (RawConstellation.disjointUnion_starAt_inr
      (X.hide hMGU A).values W.values (wOcc hk))).rays.forward z).val = z.val :=
    RawStar.VariantMap.ofEq_rays_val _ z
  rw [hport]
  calc ((X.hide hMGU A).union W).label (wContracted H hMGU hk).occurrence.val z.val
      = ((X.hide hMGU A).union W).label (firstLabel A δ k) z.val := by
        rw [wContracted_occurrence H hMGU hk]
    _ = W.label (firstLabel A δ k / 2) z.val :=
        (X.hide hMGU A).union_label_of_odd W (firstLabel_odd hk) _
    _ = (X.union W).label (firstLabel A δ k) z.val :=
        (X.union_label_of_odd W (firstLabel_odd hk) _).symm
    _ = _ := congrArg ((X.union W).label (firstLabel A δ k)) hpos.symm

end WStars

/-! ### The contracted star of each component -/

section Stars

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (H : ComponentHypotheses X W A B δ)

/-- **The contracted star of component `k`**: for a component at the stars of `X`, the residual of
its class (`xContracted`); for a vertex at a star of `W`, that star (`wContracted`). For M5. -/
noncomputable def contractedStar (k : Fin (hidingParts A δ).partCount) :
    ContractedStar ((hidingParts A δ).decompositionPartOver k) ((X.hide hMGU A).union W).values :=
  if hk : firstLabel A δ k % 2 = 0 then xContracted hMGU H k hk else wContracted H hMGU hk

theorem contractedStar_of_even {k : Fin (hidingParts A δ).partCount}
    (hk : firstLabel A δ k % 2 = 0) : contractedStar hMGU H k = xContracted hMGU H k hk :=
  dite_eq_left hk

theorem contractedStar_of_odd {k : Fin (hidingParts A δ).partCount}
    (hk : ¬ firstLabel A δ k % 2 = 0) : contractedStar hMGU H k = wContracted H hMGU hk :=
  dite_eq_right hk

/-- **The rays of a contracted star have the labels of its component's free ports**, as
`PartContraction.contractedPort` matches them: "the reattached edges join ports with the same
labels as before". -/
theorem contractedStar_label (k : Fin (hidingParts A δ).partCount)
    (z : Fin (((X.hide hMGU A).union W).values.starAt (contractedStar hMGU H k).occurrence).1) :
    ((X.hide hMGU A).union W).label (contractedStar hMGU H k).occurrence.val z.val =
      (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
        ((PartContraction.contractedPort (contractedStar hMGU H) k).forward z).val := by
  revert z
  show ∀ z, ((X.hide hMGU A).union W).label (contractedStar hMGU H k).occurrence.val z.val =
    (X.union W).portLabel ((hidingParts A δ).decompositionPartOver k)
      ((((contractedStar hMGU H k)).variant.rays.trans
        ((hidingParts A δ).decompositionPartOver k).freePortOrder).forward z).val
  by_cases hk : firstLabel A δ k % 2 = 0
  · rw [contractedStar_of_even hMGU H hk]
    exact xContracted_label hMGU H k hk
  · rw [contractedStar_of_odd hMGU H hk]
    exact wContracted_label H hMGU hk

end Stars

theorem contractedStars : ContractedStars (σ := σ) := by
  intro hMGU X W A B δ hobj hwl hA hAB hW hi hc hs k
  let H : ComponentHypotheses X W A B δ := ⟨hobj, hwl, hA, hAB, hW, hi, hc, hs⟩
  refine ⟨contractedStar hMGU H k, contractedStar_label hMGU H k, fun hk => ?_, fun hk hg => ?_⟩
  · rw [contractedStar_of_odd hMGU H (fun h => Nat.zero_ne_one (h.symm.trans hk)),
      wContracted_occurrence]
  · exact ⟨xClass H k hk, rfl, by rw [contractedStar_of_even hMGU H hk]; rfl⟩

/-! ## Lemma 2.3: the contraction -/

section Contraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (H : ComponentHypotheses X W A B δ) (hWobj : W.values.Objective)

/-- **The contraction `con(δ)`** (Lemma 2.3): one vertex per `A`-component, at its contracted
star (`contractedStar`), and one edge per link, at the positions of the contracted stars that
correspond to its ends (`PartContraction.contraction`). For M5. -/
noncomputable def con : PresentedDiagram ((X.hide hMGU A).union W).values B :=
  PartContraction.contraction (contractedStar hMGU H) H.rayInjective H.correct
    (EnrichedObject.union_objective H.objective hWobj) H.subset

/-- **The free ports of `con(δ)` are those of `δ`** (`PartContraction.contractionFreePorts`): a
position of a contracted star goes to the free port of its component that the star's variant
gives it (`PartContraction.contractedPort`). For M5. -/
noncomputable def conFreePorts :
    IndexBijection {q // FreePort (presentedDiagramOver (con hMGU H hWobj)) q}
      {p // FreePort (presentedDiagramOver δ) p} :=
  PartContraction.contractionFreePorts (contractedStar hMGU H) H.rayInjective H.correct
    (EnrichedObject.union_objective H.objective hWobj) H.subset

/-- One vertex per `A`-component. -/
theorem con_vertexCount :
    (con hMGU H hWobj).presentation.graph.vertexCount = (hidingParts A δ).partCount :=
  rfl

/-- One edge per link. -/
theorem con_edgeCount :
    (con hMGU H hWobj).presentation.graph.edgeCount = (hidingParts A δ).links.length :=
  rfl

/-- **`con(δ)` is ray-injective** (`PartContraction.contraction_rayInjective`). -/
theorem con_rayInjective : DiagramRayInjective (presentedDiagramOver (con hMGU H hWobj)) :=
  PartContraction.contraction_rayInjective (contractedStar hMGU H) H.rayInjective H.correct
    (EnrichedObject.union_objective H.objective hWobj) H.subset

/-- **`con(δ)` is correct** (`PartContraction.contraction_correct`): one substitution solves
the equations of all its edges. -/
theorem con_correct : (presentedDiagramOver (con hMGU H hWobj)).correct2022 :=
  PartContraction.contraction_correct (contractedStar hMGU H) H.rayInjective H.correct
    (EnrichedObject.union_objective H.objective hWobj) H.subset

/-- **A free port of `con(δ)` has the label of the free port of `δ` it corresponds to**
(`contractedStar_label`). -/
theorem con_portLabel (q : {q // FreePort (presentedDiagramOver (con hMGU H hWobj)) q}) :
    ((X.hide hMGU A).union W).portLabel (presentedDiagramOver (con hMGU H hWobj)) q.val =
      (X.union W).portLabel (presentedDiagramOver δ) ((conFreePorts hMGU H hWobj).forward q).val :=
  (contractedStar_label hMGU H q.val.vertex ⟨q.val.position,
      PartContraction.contraction_position_lt (contractedStar hMGU H) H.rayInjective H.correct
        (EnrichedObject.union_objective H.objective hWobj) H.subset q.property.1⟩).trans
    (congrArg (fun p => (X.union W).portLabel (presentedDiagramOver δ) p)
      (PartContraction.contractionFreePorts_forward (contractedStar hMGU H) H.rayInjective
        H.correct (EnrichedObject.union_objective H.objective hWobj) H.subset q).symm)

/-- **`con(δ)` is saturated against `O(Hide_A(X) ⊎ W)`**: its free ports are those of `δ`, with
the same labels (`con_portLabel`), and the two unions have the same obligations
(`EnrichedObject.obligation_hide_union_iff`). -/
theorem con_saturated :
    ((X.hide hMGU A).union W).SaturatedAt B (presentedDiagramOver (con hMGU H hWobj)) := by
  intro q hq t ht hd
  exact H.saturated _ ((conFreePorts hMGU H hWobj).forward ⟨q, hq⟩).property t
    ((X.obligation_hide_union_iff hMGU W A).mp ht)
    (Eq.mp (congrArg (fun x => Dual B x t) (con_portLabel hMGU H hWobj ⟨q, hq⟩)) hd)

/-- **`con(δ)` has the output of `δ`, along their free ports**
(`PartContraction.contraction_outputEquivalent`). -/
theorem con_outputEquivalent (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uE : (presentedDiagramOver (con hMGU H hWobj)).PrincipalProblemSolution) :
    OutputEquivalentAlong (conFreePorts hMGU H hWobj) uE.actualisation uD.actualisation :=
  PartContraction.contraction_outputEquivalent (contractedStar hMGU H) H.rayInjective H.correct
    (EnrichedObject.union_objective H.objective hWobj) H.subset uD uE

end Contraction

/-- **Lemma 2.3.** -/
theorem contractionLemma : ContractionLemma (σ := σ) := by
  intro hMGU X W A B δ H hi hc hs
  let H' : ComponentHypotheses X W A B δ :=
    ⟨H.objective, H.wellLabelled, H.opClosed_left, H.subset, H.avoids, hi, hc, hs⟩
  exact ⟨con hMGU H' H.contextObjective, conFreePorts hMGU H' H.contextObjective, rfl, rfl,
    con_rayInjective hMGU H' H.contextObjective, con_correct hMGU H' H.contextObjective,
    con_saturated hMGU H' H.contextObjective, con_portLabel hMGU H' H.contextObjective,
    con_outputEquivalent hMGU H' H.contextObjective⟩

end HidingContraction

/-! ## Lemma 2.3 on classes -/

/-- **Reifying commutes with substituting across scopes**, for the scopes of the vertices of a
diagram: the substitution acts on the codes through their decoding (`ScopeCode.forFinDecode`). -/
theorem ScopedTerm.toSource_substAcross_forFin {V : Type} {n : Nat} (hn : 0 < n)
    (c : ScopeCode V) (μ : Fin n → Nat → ScopedTerm σ V) (t : ScopedTerm σ (Fin n)) :
    (ScopedTerm.substAcross μ t).toSource c =
      Term.subst (fun k => (μ (ScopeCode.forFinDecode n hn k).1
        (ScopeCode.forFinDecode n hn k).2).toSource c) (t.toSource (ScopeCode.forFin n)) := by
  induction t with
  | var v x =>
      change (μ v x).toSource c =
        (μ (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v x)).1
          (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v x)).2).toSource c
      rw [ScopeCode.forFinDecode_encode]
  | app head args ih =>
      change Term.app head (fun i => (ScopedTerm.substAcross μ (args i)).toSource c) =
        Term.app head (fun i => Term.subst _ ((args i).toSource (ScopeCode.forFin n)))
      exact congrArg (Term.app head) (funext ih)

/-- **Residuals along free ports.** Two diagrams whose free ports correspond along `F`, with the
same labels, and whose principal solutions have outputs equivalent along `F`, have isomorphic
labelled residuals: the positions correspond along `F` (through `freePortOrder`), the values are
mutual instances (reified by `ScopedTerm.toSource_substAcross_forFin`), so one permutation of the
variables renames the ones into the others (`Term.exists_rename_of_mutual_instances`), and the
labels are equal. -/
theorem DiagramOver.labelledResidual_iso_along {Ψ Ψ' : Constellation σ} {B : Bool → Nat → Prop}
    {γ : DiagramOver Ψ B} {δ : DiagramOver Ψ' B} (labelγ labelδ : Nat → Nat → Term σ)
    (F : IndexBijection {q // FreePort γ q} {p // FreePort δ p})
    (hlabel : ∀ q, labelγ (γ.diagram.presentation.map.vertex q.val.vertex) q.val.position =
      labelδ (δ.diagram.presentation.map.vertex (F.forward q).val.vertex)
        (F.forward q).val.position)
    (uE : γ.PrincipalProblemSolution) (uD : δ.PrincipalProblemSolution)
    (h : OutputEquivalentAlong F uE.actualisation uD.actualisation) :
    (γ.labelledResidual labelγ uE).Iso (δ.labelledResidual labelδ uD) := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := h
  let π : IndexBijection (Fin γ.freePortList.length) (Fin δ.freePortList.length) :=
    γ.freePortOrder.trans (F.trans δ.freePortOrder.symm)
  have hπ : ∀ k, δ.freePortOrder.forward (π.forward k) = F.forward (γ.freePortOrder.forward k) :=
    fun k => δ.freePortOrder.rightInv _
  have hlab : ∀ k, ∃ τ : VariablePermutation,
      Term.rename τ.forward ((γ.labelledResidual labelγ uE).label k) =
        (δ.labelledResidual labelδ uD).label (π.forward k) := by
    intro k
    refine ⟨VariablePermutation.identity, ?_⟩
    change Term.rename id (labelγ (γ.diagram.presentation.map.vertex
        (γ.freePortOrder.forward k).val.vertex) (γ.freePortOrder.forward k).val.position) =
      labelδ (δ.diagram.presentation.map.vertex (δ.freePortOrder.forward (π.forward k)).val.vertex)
        (δ.freePortOrder.forward (π.forward k)).val.position
    rw [Term.rename_id, hπ k]
    exact hlabel _
  rcases Nat.eq_zero_or_pos γ.freePortList.length with h0 | hpos
  · have hnone : ∀ k : Fin γ.freePortList.length, False := fun k => by
      have := k.isLt
      omega
    exact ⟨π, VariablePermutation.identity, fun k => (hnone k).elim, hlab⟩
  · let q₀ := γ.freePortOrder.forward ⟨0, hpos⟩
    have hγ : 0 < γ.graph.vertexCount := Nat.lt_of_le_of_lt (Nat.zero_le _) q₀.val.vertex.isLt
    have hδ : 0 < δ.graph.vertexCount :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (F.forward q₀).val.vertex.isLt
    have hs : ∀ k, Term.subst (fun x => (μ (ScopeCode.forFinDecode _ hγ x).1
        (ScopeCode.forFinDecode _ hγ x).2).toSource (ScopeCode.forFin δ.graph.vertexCount))
        ((γ.labelledResidual labelγ uE).value k) =
          (δ.labelledResidual labelδ uD).value (π.forward k) := by
      intro k
      change Term.subst _ ((uE.actualisation (γ.freePortOrder.forward k)).toSource
          (ScopeCode.forFin _)) =
        (uD.actualisation (δ.freePortOrder.forward (π.forward k))).toSource (ScopeCode.forFin _)
      rw [hπ k, ← hμ (γ.freePortOrder.forward k), ScopedTerm.toSource_substAcross_forFin hγ]
    have ht : ∀ k, Term.subst (fun x => (ν (ScopeCode.forFinDecode _ hδ x).1
        (ScopeCode.forFinDecode _ hδ x).2).toSource (ScopeCode.forFin γ.graph.vertexCount))
        ((δ.labelledResidual labelδ uD).value (π.forward k)) =
          (γ.labelledResidual labelγ uE).value k := by
      intro k
      change Term.subst _ ((uD.actualisation (δ.freePortOrder.forward (π.forward k))).toSource
          (ScopeCode.forFin _)) =
        (uE.actualisation (γ.freePortOrder.forward k)).toSource (ScopeCode.forFin _)
      rw [hπ k, ← ScopedTerm.toSource_substAcross_forFin hδ, hν, F.leftInv]
    obtain ⟨ρ, hρ⟩ := Term.exists_rename_of_mutual_instances hs ht
    exact ⟨π, ρ, hρ, hlab⟩

namespace HidingContraction

/-- **Lemma 2.3 on classes**: a class `d` of `X ⊎ W` for `B` contracts to the class of `con(δ)`,
for a representative `δ` of `d` (`DiagramOver.onRaw`, a choice of a representative); the residuals
are isomorphic (`DiagramOver.labelledResidual_iso_along`), so the entries and the labelled entries
are the same. -/
theorem contractionClasses : ContractionClasses (σ := σ) := by
  intro hMGU X W A B H d
  obtain ⟨δ₀, hδ₀⟩ := Quotient.exists_rep d.val.val
  have hclass : sourceDiagramOf (presentedDiagramOver δ₀.onRaw) = d.val.val :=
    δ₀.onRaw_class.trans hδ₀
  have hi : DiagramRayInjective (presentedDiagramOver δ₀.onRaw) := by
    have h := d.val.property
    rw [← hclass] at h
    exact h
  have hs : (X.union W).SaturatedAt B (presentedDiagramOver δ₀.onRaw) := by
    have h := d.property.1
    rw [← hclass] at h
    exact h
  have hc : (presentedDiagramOver δ₀.onRaw).correct2022 := by
    have h := d.property.2
    rw [← hclass] at h
    exact h
  let H' : ComponentHypotheses X W A B δ₀.onRaw :=
    ⟨H.objective, H.wellLabelled, H.opClosed_left, H.subset, H.avoids, hi, hc, hs⟩
  let c : EnrichedClass ((X.hide hMGU A).union W) B :=
    ⟨⟨sourceDiagramOf (presentedDiagramOver (con hMGU H' H.contextObjective)),
      con_rayInjective hMGU H' H.contextObjective⟩,
      con_saturated hMGU H' H.contextObjective, con_correct hMGU H' H.contextObjective⟩
  obtain ⟨uE⟩ := DiagramOver.principalProblemSolution_exists_of_singleMGU
    (presentedDiagramOver (con hMGU H' H.contextObjective))
    (con_correct hMGU H' H.contextObjective) (hMGU _)
  obtain ⟨uD⟩ := (presentedDiagramOver δ₀.onRaw).principalProblemSolution_exists_of_singleMGU hc
    (hMGU _)
  let Pc : c.Presentation := ⟨presentedDiagramOver (con hMGU H' H.contextObjective), rfl, uE⟩
  let Pd : d.Presentation := ⟨presentedDiagramOver δ₀.onRaw, hclass, uD⟩
  have hiso : Pc.residual.Iso Pd.residual :=
    DiagramOver.labelledResidual_iso_along _ _ (conFreePorts hMGU H' H.contextObjective)
      (con_portLabel hMGU H' H.contextObjective) uE uD
      (con_outputEquivalent hMGU H' H.contextObjective uD uE)
  refine ⟨c, fun s => ?_, fun s => ?_⟩
  · rw [EnrichedClass.hasEntry_iff Pc, EnrichedClass.hasEntry_iff Pd,
      Quotient.sound hiso.values_variant]
  · rw [EnrichedClass.hasLabelledEntry_iff Pc, EnrichedClass.hasLabelledEntry_iff Pd]
    exact ⟨fun h => hiso.symm.trans h, fun h => hiso.trans h⟩

end HidingContraction

end TranscendentalSyntax.SourceStellar
