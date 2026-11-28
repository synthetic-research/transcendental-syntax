import TranscendentalSyntax.ClassLinearity
import TranscendentalSyntax.ExecutionLinkPaths
import TranscendentalSyntax.LinearFreezing
import TranscendentalSyntax.PartialExecutionTreeComponents

/-!
# The localised stellar model: the contraction of a solvable forest

The correct saturated classes of a raw constellation whose links make a forest and are jointly
solvable, and an explicit presentation of its execution, for any signature and any selection of
colours. The localised stellar model ((V0) in #58, C3) uses them for partial execution: executing a
constellation for the colours of some sites contracts each tree of its links there to one star.
Nothing here is about the model's rays, universe or behaviours. Like the modules that use it, this
is in `Experiments` as part of an experimental alternative (role X); (c) stays the established
reconstruction in the main library.

**What it proves.** Let `R` be a raw constellation and `B` a selection. `R` is a *solvable forest*
for `B` (`SolvableForest R B N`) when its support is bounded by `N`, every ray has at most one
partner, its dependency graph is acyclic, and one substitution per star solves every link
(`RawConstellation.LinksSolvedBySubstitutions`).
- *The classes of a solvable forest are its components.* Every star lies in exactly one correct
  saturated class (`forestClass`, `forestClass_hasVertexAt`, `eq_forestClass`). Two stars lie in one
  class exactly when they reach each other (`forestClass_eq_iff`), and every class is the class of a
  star (`exists_eq_forestClass`). So the classes are the components, those of one star included. The
  representative of a class on `R` has one vertex at each of its stars (`forestVertex`,
  `eq_forestVertex`, `onRaw_vertex_injective`), and its free ports are the rays with no partner
  (`onRaw_freePort_iff`).
- *The contracted constellation* (`contracted hMGU R B`) has one star at the code of each correct
  saturated class: the free rays of the class's representative on `R`, each under the chosen
  principal solution of that representative (`classSolution`), read at its vertex and reified
  (`vertexSubst`). For every `R`, with no forest hypothesis, it presents the execution:
  ```lean
  theorem execution_equiv_contracted :
      (rayInjectiveExecutionRaw hMGU R B).PresentationEquivalent (contracted hMGU R B)
  ```
  The main library's free-ray presentation `R.freeRayExecution B` has the free rays uninstantiated.
  The two have rays at the same references, and those of the contracted constellation are plain
  instances (`contracted_rayRef_of_freeRayExecution`, `freeRayExecution_rayRef_of_contracted`).
- *The rays behind its rays* (`freeRayRef d q`, the star and position in `R` of the `q`-th free ray
  of the class `d`). They have no partner (`not_dual_freeRayRef`). In a solvable forest, two free
  rays at one reference are one free ray (`freeRayRef_inj`), and every ray with no partner is one
  (`exists_freeRayRef`).
- *Principal solutions.* The solution of a class solves the links of its stars
  (`vertexSubst_solves`), and every family of substitutions, one per star, that solves the links of
  `R` is a substitution of it on the stars of the class (`exists_factor_vertexSubst`). In a solvable
  forest these are read per star (`principalSubst`, `principalSubst_solves`,
  `exists_factor_principalSubst`), and the rays of the contracted constellation are the rays of `R`
  with no partner under them, each at its place (`exists_freeRayRef_of_contracted_rayRef`,
  `contracted_rayRef_of_free`).
- *Support.* The contracted constellation of a solvable forest has bounded support
  (`exists_supportBelow_contracted`).

**The proof** (#58 issuecomment-7124715434, §3, and issuecomment-7127004433). The rays with no
partner can be colour-erased without changing any link (the main library's
`RawConstellation.linkCorrespondence_eraseUnlinked`), which leaves exactly one partner per coloured
ray; there #207's uniqueness for tree components applies, and the classes move back. #151's forest
lemma gives one vertex per star. A solution of the links of `R`, read at the vertices of a
representative, satisfies its equations, so it factors through the principal solution.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution and its correct saturated classes.
No other item is used, as no site, ray shape or behaviour enters. Most general unifiers (`hMGU`, as
in the library's execution) are used for the contracted constellation, so in everything that
mentions `contracted`, `vertexSubst` or `principalSubst`; the classes do not use them.

**Changes from the research proofs.** The statements are those of the probes, with these renamings:
`onRaw_correct_saturated` (the probe's `onRaw_facts`), `exists_onRaw_vertex_of_linkReach`
(`exists_vertex_of_reach`), `linkReach_of_onRaw_vertices` (`linkReach_of_vertices`),
`onRaw_freePort_iff` (`freePort_iff`), `SolvableForest.diagramsCorrect_eraseUnlinked`
(`SolvableForest.erasedCorrect`), `erasedOccurrence` (`toErased`), `forestClass` and its lemmas
(`classOf`), `classCode` (`codeOf`), `forestVertex` and its lemmas (`vertexOf`), `ofFamily_eq_none`
(`ofFamily_none`), `ofFamily_isSome_iff` (`isSome_ofFamily_iff`), `rayRef_of_eq_none`
(`rayRef_of_none`), `classSolution` (`solutionOf`), `freePortCount` (`freeCount`),
`execution_equiv_contracted` (`execution_presentationEquivalent`), `freeRayExecution_code`,
`freeRayExecution_rayRef_iff`, `contracted_rayRef_of_freeRayExecution` and
`freeRayExecution_rayRef_of_contracted` (`freeRay_code`, `freeRay_rayRef_iff`,
`contracted_rayRef_of_freeRay` and `freeRay_rayRef_of_contracted`), `freeRayRef` and its lemmas
(`portRef`), `linksSolvedBySubstitutions_refs` and `linksSolvedBySubstitutions_of_refs`
(`LinksSolved.refs` and `LinksSolved.of_refs`), `exists_factor_vertexSubst` (`exists_factor`),
`principalSubst` and its lemmas (`theta`), `contracted_rayRef_freeRayRef`
(`contracted_ray_portRef`), `contractedStar_freeRayRef` (`contractedStar_theta`),
`exists_freeRayRef_of_contracted_rayRef` (`contracted_ray_origin`), `contracted_rayRef_of_free`
(`contracted_ray_of_free`) and `exists_supportBelow_contracted` (`contracted_supportBelow`). Four
statements change: `ofFamily_isSome_iff`, `exists_supportBelow_contracted` and `classCode` are for
any signature, and the last for any selection, where the probes' are for the model's, and
`supportBelow_ofFamily` states its bound by `List.max?`, where the probe's is a fold of `max`. The
probes' `rayRef_of_eq` and `hcE` are the main library's `RawConstellation.rayRef_of_eq` and
`RawConstellation.linkCorrespondence_eraseUnlinked`.

**Scope.** Counting classes on the library's ray-injective execution. Not ES2022 as printed. The
forest hypotheses are sufficient, and not claimed to be necessary; nothing is claimed about the
components of a constellation whose links are not jointly solvable. Without a solution of the links
a ray with no partner can be lost (`survival_needs_solvable`, in
`LocalisedStellar.ContractionCounterexamples`).

**Not here.** What the classes and the contracted constellation give beside another constellation:
`LocalisedStellar.UnionContraction` and `LocalisedStellar.ForestExecution`. Statements of the
research probes `Probe/TreeExecutionClasses.lean` and `Probe/TreeExecutionContracted.lean`, and
parts of `Probe/TreeExecutionContraction.lean`, `Probe/TreeExecutionPreservation.lean`,
`Probe/TreeExecutionFreeze.lean` and `Probe/FrozenCutStages.lean` (branch
`research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-! ## A class's representative -/

section Representative

variable {R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- **A class at a star moves across a link-for-link correspondence**, with its star: the
representative moved across keeps its vertex labels. An alias of the main library's
`SourceStellar.ClassLinearity.hasVertexAt_across`, kept for this module's two uses. -/
theorem hasVertexAt_across (h : R.LinkCorrespondence R' S S')
    {c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S} {j : Nat} (hc : c.HasVertexAt j) :
    (c.across h).HasVertexAt j := by
  exact SourceStellar.ClassLinearity.hasVertexAt_across h c hc

/-- The representative of a class on `R` is correct, and saturated as no free port is linkable. -/
theorem onRaw_correct_saturated (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    (∃ θ : Fin d.onRaw.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin d.onRaw.presentation.graph.vertexCount),
      ∀ e, ScopedEquation.Satisfied θ ((presentedDiagramOver d.onRaw).underlyingEquation e)) ∧
    ∀ q, ¬ PortIncident (presentedDiagramOver d.onRaw) q →
      ¬ (presentedDiagramOver d.onRaw).Linkable q :=
  ⟨d.onRaw_correct,
    (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated⟩

/-- **A class's representative has a vertex at every star its stars reach.** -/
theorem exists_onRaw_vertex_of_linkReach (hone : R.AtMostOnePartner B)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    {v : Fin d.onRaw.presentation.graph.vertexCount} {j : Nat}
    (hj : R.LinkReach B (d.onRaw.presentation.map.vertex v) j) :
    ∃ w, d.onRaw.presentation.map.vertex w = j := by
  obtain ⟨⟨θ, hθ⟩, hsat⟩ := onRaw_correct_saturated d
  exact PresentedDiagram.exists_vertex_of_reach hone d.onRaw hθ hsat rfl hj

/-- **The stars of a class's representative reach each other.** -/
theorem linkReach_of_onRaw_vertices (hN : R.SupportBelow N)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (v w : Fin d.onRaw.presentation.graph.vertexCount) :
    R.LinkReach B (d.onRaw.presentation.map.vertex v) (d.onRaw.presentation.map.vertex w) :=
  (R.mem_component.mp (R.mem_component_of_vertex hN d.onRaw (v₀ := v) rfl w)).2.2

/-- **A class's representative on `R` uses each star once** (#151's forest lemma). -/
theorem onRaw_vertex_injective (hacyc : DependencyAcyclic R B)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    Function.Injective d.onRaw.presentation.map.vertex :=
  (presentedDiagramOver d.onRaw).vertex_injective_of_acyclic hacyc d.onRaw_rayInjective

/-- **A port of a class's representative is free exactly when its ray has no partner**: a ray
with a partner is used by an edge, since the diagram is saturated, and a ray used by an edge has a
partner, the ray at the edge's other end. -/
theorem onRaw_freePort_iff (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    {v : Fin d.onRaw.presentation.graph.vertexCount}
    (r : IndexedRay R (d.onRaw.presentation.map.vertex v)) :
    FreePort (presentedDiagramOver d.onRaw) ⟨v, r.index.val⟩ ↔
      ∀ (j : Nat) (s : IndexedRay R j), ¬ Dual B r.value s.value := by
  obtain ⟨⟨θ, hθ⟩, hsat⟩ := onRaw_correct_saturated d
  constructor
  · rintro ⟨-, hinc⟩ j s hd
    exact hinc (d.onRaw.portIncident_of_dual hsat r s hd)
  · intro h
    refine ⟨portAvailable_of_ray (presentedDiagramOver d.onRaw) _ r rfl, fun hinc => ?_⟩
    obtain ⟨w, s, hd, -⟩ := d.onRaw.exists_edge_of_portIncident hθ r hinc
    exact h _ s (hd.elim id Dual.symm)

end Representative

/-! ## Solvable forests, and the class of a star -/

/-- **A solvable forest**, for the selection `B`: bounded support, at most one partner per ray, an
acyclic dependency graph, so that each component is a tree, and one substitution per star that
solves every link. The substitutions are per star, so solving the links of each component on its own
is the same. -/
structure SolvableForest (R : RawConstellation σ) (B : Bool → Nat → Prop) (N : Nat) : Prop where
  support : R.SupportBelow N
  partner : R.AtMostOnePartner B
  acyclic : DependencyAcyclic R B
  solvable : ∃ κ : Nat → Nat → Term σ, R.LinksSolvedBySubstitutions B κ

section Classes

variable (H : SolvableForest R B N)

/-- Every diagram of the colour erasure of the rays with no partner is correct. -/
theorem SolvableForest.diagramsCorrect_eraseUnlinked (H : SolvableForest R B N) :
    (R.eraseUnlinked B).DiagramsCorrect B :=
  H.solvable.elim fun _ hκ => RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect
    hκ.eraseUnlinked

/-- A star of `R` is a star of its colour erasure. -/
def erasedOccurrence (o : R.Occurrence) : (R.eraseUnlinked B).Occurrence :=
  ⟨o.val, RawConstellation.occurs_of_shape
    (RawConstellation.linkCorrespondence_eraseUnlinked (Φ := R) (B := B)).shape o.property⟩

/-- **The class of a star**: the class of its component in the colour erasure of the rays with no
partner (which has unique partners), moved back to `R`. -/
noncomputable def forestClass (o : R.Occurrence) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B :=
  ((R.eraseUnlinked B).componentClassOf (RawConstellation.SupportBelow.eraseUnlinked H.support)
    (RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked H.partner)
    H.diagramsCorrect_eraseUnlinked (erasedOccurrence o)).across
    (RawConstellation.linkCorrespondence_eraseUnlinked (Φ := R) (B := B)).symm

/-- **The class of a star has a vertex at it.** -/
theorem forestClass_hasVertexAt (o : R.Occurrence) : (forestClass H o).HasVertexAt o.val :=
  hasVertexAt_across _ (((R.eraseUnlinked B).componentClassOf_hasVertexAt_iff
    (RawConstellation.SupportBelow.eraseUnlinked H.support)
    (RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked H.partner)
    H.diagramsCorrect_eraseUnlinked (erasedOccurrence o)).mpr
    ((R.eraseUnlinked B).self_mem_component
      (RawConstellation.SupportBelow.eraseUnlinked H.support) (erasedOccurrence o).property))

/-- **A class with a vertex at a star is the class of that star** (#207's uniqueness for tree
components, in the colour erasure). -/
theorem eq_forestClass {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B}
    {o : R.Occurrence} (hd : d.HasVertexAt o.val) : d = forestClass H o := by
  have hE := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := R) (B := B)
  have hacycE : DependencyAcyclic (R.eraseUnlinked B) B :=
    DependencyAcyclic.of_linkCorrespondence hE.symm H.acyclic
  have h := (hacycE.treeComponent N (erasedOccurrence o).val).eq_componentClassOf
    (o := erasedOccurrence o) (RawConstellation.SupportBelow.eraseUnlinked H.support)
    (RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked H.partner)
    H.diagramsCorrect_eraseUnlinked (hasVertexAt_across hE hd)
  calc d = (d.across hE).across hE.symm :=
        (RayInjectiveCorrectSaturatedDiagram.across_across _ d).symm
    _ = forestClass H o := by rw [h]; rfl

/-- **Two stars have one class exactly when they reach each other**: the classes are the components
for `B`. -/
theorem forestClass_eq_iff (o o' : R.Occurrence) :
    forestClass H o = forestClass H o' ↔ R.LinkReach B o.val o'.val := by
  constructor
  · intro h
    have h₁ := forestClass_hasVertexAt H o
    have h₂ := forestClass_hasVertexAt H o'
    rw [← h] at h₂
    obtain ⟨v, hv⟩ : ∃ v, (forestClass H o).onRaw.presentation.map.vertex v = o.val :=
      h₁.of_class (presentedDiagramOver (forestClass H o).onRaw) (forestClass H o).onRaw_class
    obtain ⟨w, hw⟩ : ∃ w, (forestClass H o).onRaw.presentation.map.vertex w = o'.val :=
      h₂.of_class (presentedDiagramOver (forestClass H o).onRaw) (forestClass H o).onRaw_class
    have := linkReach_of_onRaw_vertices H.support (forestClass H o) v w
    rwa [hv, hw] at this
  · intro h
    obtain ⟨v, hv⟩ : ∃ v, (forestClass H o).onRaw.presentation.map.vertex v = o.val :=
      (forestClass_hasVertexAt H o).of_class (presentedDiagramOver (forestClass H o).onRaw)
        (forestClass H o).onRaw_class
    obtain ⟨w, hw⟩ := exists_onRaw_vertex_of_linkReach H.partner (forestClass H o) (v := v) (hv ▸ h)
    exact eq_forestClass H ⟨presentedDiagramOver (forestClass H o).onRaw,
      (forestClass H o).onRaw_class, w, hw⟩

/-- **Every class is the class of a star**: the label of any vertex of its representative. -/
theorem exists_eq_forestClass (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    ∃ o : R.Occurrence, d = forestClass H o := by
  let v : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  refine ⟨⟨d.onRaw.presentation.map.vertex v, d.onRaw.presentation.map.vertexDefined v⟩, ?_⟩
  exact eq_forestClass H ⟨presentedDiagramOver d.onRaw, d.onRaw_class, v, rfl⟩

/-- **The code of the class of a star.** -/
noncomputable def classCode (o : R.Occurrence) : Nat :=
  (forestClass H o).val.val.natCode

/-- **The vertex of a star** in its class's representative. -/
noncomputable def forestVertex (o : R.Occurrence) :
    Fin (forestClass H o).onRaw.presentation.graph.vertexCount :=
  Classical.choose ((forestClass_hasVertexAt H o).of_class
    (presentedDiagramOver (forestClass H o).onRaw) (forestClass H o).onRaw_class)

theorem forestVertex_spec (o : R.Occurrence) :
    (forestClass H o).onRaw.presentation.map.vertex (forestVertex H o) = o.val :=
  Classical.choose_spec ((forestClass_hasVertexAt H o).of_class
    (presentedDiagramOver (forestClass H o).onRaw) (forestClass H o).onRaw_class)

/-- **A vertex at a star is that star's vertex**, in that star's class: any function of a class
and one of its vertices takes the same value. -/
theorem eq_forestVertex {β : Type}
    (F : (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) →
      Fin d.onRaw.presentation.graph.vertexCount → β)
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B}
    {w : Fin d.onRaw.presentation.graph.vertexCount} {o : R.Occurrence}
    (hw : d.onRaw.presentation.map.vertex w = o.val) :
    F d w = F (forestClass H o) (forestVertex H o) := by
  have hd : d = forestClass H o :=
    eq_forestClass H ⟨presentedDiagramOver d.onRaw, d.onRaw_class, w, hw⟩
  subst hd
  rw [onRaw_vertex_injective H.acyclic _ (hw.trans (forestVertex_spec H o).symm)]

end Classes

/-! ## Families placed at codes -/

section Family

variable {ι : Type} {code : ι → Nat} {star : ι → RawStar σ}

/-- **The star at the code of an index**, when the codes are injective. -/
theorem ofFamily_code (hc : Function.Injective code) (i : ι) :
    RawConstellation.ofFamily code star (code i) = some (star i) := by
  unfold RawConstellation.ofFamily
  have h : ∃ j, code j = code i := ⟨i, rfl⟩
  rw [dite_eq_left h]
  exact congrArg (fun j => some (star j)) (hc (Classical.choose_spec h))

/-- **No star at a number that is no code.** -/
theorem ofFamily_eq_none {k : Nat} (h : ∀ i, code i ≠ k) :
    RawConstellation.ofFamily code star k = none := by
  unfold RawConstellation.ofFamily
  rw [dite_eq_right (fun ⟨i, hi⟩ => h i hi)]

/-- **The stars are at the codes.** -/
theorem ofFamily_isSome_iff {k : Nat} :
    (RawConstellation.ofFamily code star k).isSome ↔ ∃ i, code i = k := by
  unfold RawConstellation.ofFamily
  constructor
  · intro h
    split at h
    · assumption
    · cases h
  · intro h
    rw [dite_eq_left h]
    rfl

/-- **A family with finitely many indices has bounded support.** -/
theorem supportBelow_ofFamily {l : List ι} (hl : ∀ i, i ∈ l) :
    (RawConstellation.ofFamily code star).SupportBelow ((l.map code).max?.getD 0 + 1) := by
  intro k hk
  obtain ⟨i, rfl⟩ := ofFamily_isSome_iff.mp hk
  exact Nat.lt_succ_of_le (List.le_max?_getD_of_mem (List.mem_map_of_mem (hl i)))

/-- **Mapping the rays of a family of stars is the family of the mapped stars.** -/
theorem mapRays_ofFamily (f : Term σ → Term σ) :
    (RawConstellation.ofFamily code star).mapRays f =
      RawConstellation.ofFamily code fun i => RawStar.mapRays f (star i) := by
  funext k
  unfold RawConstellation.mapRays RawConstellation.ofFamily
  split <;> rfl

/-- No ray where there is no star. -/
theorem rayRef_of_eq_none {Φ : RawConstellation σ} {k : Nat} (h : Φ k = none) (p : Nat) :
    Φ.rayRef k p = none := by
  unfold RawConstellation.rayRef
  rw [h]

end Family

/-! ## The contracted constellation -/

section Contracted

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The chosen principal solution** of a class's representative on `R`. -/
noncomputable def classSolution (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    (presentedDiagramOver d.onRaw).PrincipalProblemSolution :=
  Classical.choice ((presentedDiagramOver d.onRaw).principalProblemSolution_exists_of_singleMGU
    d.onRaw_correct (hMGU _))

/-- **The solution at a vertex, as a substitution of terms**: its value at each variable, reified
with the vertices' codes. Its values are plain (`plainTerm_vertexSubst`). -/
noncomputable def vertexSubst (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (v : Fin d.onRaw.presentation.graph.vertexCount) : Nat → Term σ :=
  fun x => ((classSolution hMGU d).substitution v x).toSource (ScopeCode.forFin _)

theorem plainTerm_vertexSubst (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (v : Fin d.onRaw.presentation.graph.vertexCount) (x : Nat) :
    PlainTerm (vertexSubst hMGU d v x) :=
  PlainScopedTerm.toSource _ ((classSolution hMGU d).plain_substitution _ _)

/-- The number of free ports of a class's representative. -/
noncomputable abbrev freePortCount
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) : Nat :=
  (presentedDiagramOver d.onRaw).freePortList.length

/-- The `q`-th free port of a class's representative. -/
noncomputable abbrev freePortAt (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freePortCount d)) : {p : RayPort (presentedDiagramOver d.onRaw).graph //
      FreePort (presentedDiagramOver d.onRaw) p} :=
  (presentedDiagramOver d.onRaw).freePortOrder.forward q

/-- **The star of a class in the contraction**: the free rays of its representative, each under
the chosen principal solution. -/
noncomputable def contractedStar (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    RawStar σ :=
  outputRawStar (presentedDiagramOver d.onRaw).freePortOrder (ScopeCode.forFin _)
    (classSolution hMGU d).actualisation

/-- **The contracted constellation**: one star for each correct saturated class for `B`, at its
code, made of the free rays of the class, instantiated by the class's principal solution. -/
noncomputable def contracted (R : RawConstellation σ) (B : Bool → Nat → Prop) :
    RawConstellation σ :=
  RawConstellation.ofFamily
    (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B => d.val.val.natCode)
    (contractedStar hMGU)

/-- **The contracted constellation presents the execution**: `Ex_B(R)` and `contracted hMGU R B` are
equivalent presentations, with no hypothesis on `R`. Each star of the latter is the output star of a
presentation of its class. -/
theorem execution_equiv_contracted :
    (rayInjectiveExecutionRaw hMGU R B).PresentationEquivalent (contracted hMGU R B) :=
  rayInjectiveExecutionRaw_presentationEquivalent_of hMGU
    RayInjectiveCorrectSaturatedDiagram.natCode_injective fun d =>
      (rayInjectiveExecution_eq hMGU ⟨presentedDiagramOver d.onRaw, d.onRaw_class,
        classSolution hMGU d⟩).symm

/-- **A ray of a class's star**: its free ray, under the solution at its vertex. -/
theorem contractedStar_ray (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freePortCount d)) :
    (contractedStar hMGU d).2 q = Term.subst (vertexSubst hMGU d (freePortAt d q).val.vertex)
      ((presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q)) :=
  SourceDualDescent.toSource_subst_fromTerm _ _ _ _

/-- The star of the contracted constellation at the code of a class. -/
theorem contracted_code (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    contracted hMGU R B d.val.val.natCode = some (contractedStar hMGU d) :=
  ofFamily_code RayInjectiveCorrectSaturatedDiagram.natCode_injective d

/-- The star of the free-ray presentation at the code of a class. -/
theorem freeRayExecution_code (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    R.freeRayExecution B d.val.val.natCode = some (presentedDiagramOver d.onRaw).freeRayStar :=
  ofFamily_code RayInjectiveCorrectSaturatedDiagram.natCode_injective d

/-- **The rays of the contracted constellation**, by reference. -/
theorem contracted_rayRef_iff {k p : Nat} {y : Term σ} :
    (contracted hMGU R B).rayRef k p = some y ↔
      ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freePortCount d)),
        d.val.val.natCode = k ∧ q.val = p ∧
        y = Term.subst (vertexSubst hMGU d (freePortAt d q).val.vertex)
          ((presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q)) := by
  constructor
  · intro h
    by_cases hk : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B,
        d.val.val.natCode = k
    · obtain ⟨d, rfl⟩ := hk
      rw [RawConstellation.rayRef_of_eq (contracted_code hMGU d)] at h
      by_cases hp : p < (contractedStar hMGU d).1
      · rw [dite_eq_left hp] at h
        refine ⟨d, ⟨p, hp⟩, rfl, rfl, ?_⟩
        rw [← Option.some.inj h]
        exact contractedStar_ray hMGU d ⟨p, hp⟩
      · rw [dite_eq_right hp] at h
        cases h
    · rw [rayRef_of_eq_none (Φ := contracted hMGU R B)
        (ofFamily_eq_none fun d hd => hk ⟨d, hd⟩)] at h
      cases h
  · rintro ⟨d, q, rfl, rfl, rfl⟩
    rw [RawConstellation.rayRef_of_eq (contracted_code hMGU d),
      dite_eq_left (show q.val < (contractedStar hMGU d).1 from q.isLt)]
    exact congrArg some (contractedStar_ray hMGU d q)

omit hMGU in
/-- **The rays of the free-ray presentation**, by reference. -/
theorem freeRayExecution_rayRef_iff {k p : Nat} {x : Term σ} :
    (R.freeRayExecution B).rayRef k p = some x ↔
      ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freePortCount d)),
        d.val.val.natCode = k ∧ q.val = p ∧
        x = (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q) := by
  constructor
  · intro h
    by_cases hk : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B,
        d.val.val.natCode = k
    · obtain ⟨d, rfl⟩ := hk
      rw [RawConstellation.rayRef_of_eq (freeRayExecution_code d)] at h
      by_cases hp : p < (presentedDiagramOver d.onRaw).freeRayStar.1
      · rw [dite_eq_left hp] at h
        exact ⟨d, ⟨p, hp⟩, rfl, rfl, (Option.some.inj h).symm⟩
      · rw [dite_eq_right hp] at h
        cases h
    · rw [rayRef_of_eq_none (Φ := R.freeRayExecution B)
        (ofFamily_eq_none fun d hd => hk ⟨d, hd⟩)] at h
      cases h
  · rintro ⟨d, q, rfl, rfl, rfl⟩
    rw [RawConstellation.rayRef_of_eq (freeRayExecution_code d),
      dite_eq_left (show q.val < (presentedDiagramOver d.onRaw).freeRayStar.1 from q.isLt)]
    rfl

/-- **At each ray of the free-ray presentation, the contracted constellation has a plain instance of
it.** -/
theorem contracted_rayRef_of_freeRayExecution {k p : Nat} {x : Term σ}
    (h : (R.freeRayExecution B).rayRef k p = some x) :
    ∃ α : Nat → Term σ, (∀ z, PlainTerm (α z)) ∧
      (contracted hMGU R B).rayRef k p = some (Term.subst α x) := by
  obtain ⟨d, q, rfl, rfl, rfl⟩ := freeRayExecution_rayRef_iff.mp h
  exact ⟨_, plainTerm_vertexSubst hMGU d _, (contracted_rayRef_iff hMGU).mpr ⟨d, q, rfl, rfl, rfl⟩⟩

/-- **Each ray of the contracted constellation is a plain instance of the ray of the free-ray
presentation at its reference.** -/
theorem freeRayExecution_rayRef_of_contracted {k p : Nat} {y : Term σ}
    (h : (contracted hMGU R B).rayRef k p = some y) :
    ∃ (x : Term σ) (α : Nat → Term σ), (∀ z, PlainTerm (α z)) ∧
      (R.freeRayExecution B).rayRef k p = some x ∧ y = Term.subst α x := by
  obtain ⟨d, q, rfl, rfl, rfl⟩ := (contracted_rayRef_iff hMGU).mp h
  exact ⟨_, _, plainTerm_vertexSubst hMGU d _,
    freeRayExecution_rayRef_iff.mpr ⟨d, q, rfl, rfl, rfl⟩, rfl⟩

end Contracted

/-! ## The references of the free rays -/

section References

/-- **The reference in `R` of the `q`-th free ray of a class**: the star of its vertex and its
position. -/
noncomputable def freeRayRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freePortCount d)) : Nat × Nat :=
  (d.onRaw.presentation.map.vertex (freePortAt d q).val.vertex, (freePortAt d q).val.position)

/-- **The free ray is the ray of `R` at its reference.** -/
theorem rayRef_freeRayRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freePortCount d)) :
    R.rayRef (freeRayRef d q).1 (freeRayRef d q).2 =
      some ((presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q)) := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort (freePortAt d q).val
    (freePortAt d q).property.1
  rw [(presentedDiagramOver d.onRaw).freeRayValue_eq _ r hr]
  have := r.rayRef_eq
  rw [hr] at this
  exact this

/-- **The ray of `R` at a free ray's reference has no partner.** -/
theorem not_dual_freeRayRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freePortCount d)) {x y : Term σ} {b : Nat × Nat}
    (hx : R.rayRef (freeRayRef d q).1 (freeRayRef d q).2 = some x)
    (hy : R.rayRef b.1 b.2 = some y) : ¬ Dual B x y := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort (freePortAt d q).val
    (freePortAt d q).property.1
  have hfree := (freePortAt d q).property
  have e : (freePortAt d q).val = ⟨(freePortAt d q).val.vertex, r.index.val⟩ :=
    RayPort.ext' rfl hr.symm
  rw [e] at hfree
  have hno := (onRaw_freePort_iff d r).mp hfree
  obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  have hrx : r.value = x := by
    have h1 := r.rayRef_eq
    rw [hr] at h1
    exact Option.some.inj (h1.symm.trans hx)
  rw [← hrx]
  exact hno _ s

variable (H : SolvableForest R B N)

include H in
/-- **Two free rays at one reference of `R` are one free ray**, of one class at one port: the class
is the star's class (`eq_forestClass`), the vertex is the star's vertex (#151's forest lemma), and
the position is the reference's. -/
theorem freeRayRef_inj {d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B}
    {q : Fin (freePortCount d)} {q' : Fin (freePortCount d')}
    (h : freeRayRef d q = freeRayRef d' q') : d = d' ∧ q.val = q'.val := by
  have hocc : (R (freeRayRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
  let o : R.Occurrence := ⟨(freeRayRef d q).1, hocc⟩
  have hd : d = forestClass H o :=
    eq_forestClass H ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d q).val.vertex, rfl⟩
  have hd' : d' = forestClass H o :=
    eq_forestClass H ⟨presentedDiagramOver d'.onRaw, d'.onRaw_class, (freePortAt d' q').val.vertex,
      (congrArg Prod.fst h).symm⟩
  have e : d' = d := hd'.trans hd.symm
  subst e
  refine ⟨rfl, ?_⟩
  have hv : (freePortAt d' q).val.vertex = (freePortAt d' q').val.vertex :=
    onRaw_vertex_injective H.acyclic _ (congrArg Prod.fst h)
  have hport : freePortAt d' q = freePortAt d' q' :=
    Subtype.ext (RayPort.ext' hv (congrArg Prod.snd h))
  have := congrArg (presentedDiagramOver d'.onRaw).freePortOrder.backward hport
  rw [(presentedDiagramOver d'.onRaw).freePortOrder.leftInv,
    (presentedDiagramOver d'.onRaw).freePortOrder.leftInv] at this
  rw [this]

/-- **Every ray of `R` with no partner is a free ray of its star's class.** -/
theorem exists_freeRayRef {a : Nat × Nat} {x : Term σ} (hx : R.rayRef a.1 a.2 = some x)
    (hno : ∀ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y → ¬ Dual B x y) :
    ∃ q : Fin (freePortCount (forestClass H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩)),
      freeRayRef (forestClass H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩) q = a := by
  let o : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩
  let d := forestClass H o
  let v := forestVertex H o
  obtain ⟨r, hri, hrv⟩ := RawConstellation.exists_ray_of_rayRef hx
  have hv : d.onRaw.presentation.map.vertex v = a.1 := forestVertex_spec H o
  let r' : IndexedRay R (d.onRaw.presentation.map.vertex v) := r.castOcc hv.symm
  have hfree : FreePort (presentedDiagramOver d.onRaw) ⟨v, r'.index.val⟩ := by
    refine (onRaw_freePort_iff d r').mpr fun j s hd => ?_
    exact hno (j, s.index.val) s.value s.rayRef_eq (hrv ▸ hd)
  refine ⟨(presentedDiagramOver d.onRaw).freePortOrder.backward ⟨_, hfree⟩, ?_⟩
  unfold freeRayRef freePortAt
  rw [(presentedDiagramOver d.onRaw).freePortOrder.rightInv]
  exact Prod.ext hv hri

include H in
/-- **Every ray of `R` with no partner is a free ray of any class at its star.** -/
theorem exists_freeRayRef_of_hasVertexAt
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B} {a : Nat × Nat} {x : Term σ}
    (hx : R.rayRef a.1 a.2 = some x) (hd : d.HasVertexAt a.1)
    (hno : ∀ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y → ¬ Dual B x y) :
    ∃ q : Fin (freePortCount d), freeRayRef d q = a := by
  have e := eq_forestClass H (o := ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩) hd
  subst e
  exact exists_freeRayRef H hx hno

end References

/-! ## Solved links, by reference -/

section Solved

variable {Φ : RawConstellation σ} {S : Bool → Nat → Prop} {κ : Nat → Nat → Term σ}

/-- **The links solved, at two references.** -/
theorem linksSolvedBySubstitutions_refs (h : Φ.LinksSolvedBySubstitutions S κ) {a b : Nat × Nat}
    {v w : Term σ} (ha : Φ.rayRef a.1 a.2 = some v) (hb : Φ.rayRef b.1 b.2 = some w)
    (hd : Dual S v w) :
    Term.subst (κ a.1) (Term.underlying v) = Term.subst (κ b.1) (Term.underlying w) := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
  obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
  exact h r s hd

/-- **The links are solved when they are at every two references.** -/
theorem linksSolvedBySubstitutions_of_refs
    (h : ∀ (a b : Nat × Nat) (v w : Term σ), Φ.rayRef a.1 a.2 = some v →
      Φ.rayRef b.1 b.2 = some w → Dual S v w →
        Term.subst (κ a.1) (Term.underlying v) = Term.subst (κ b.1) (Term.underlying w)) :
    Φ.LinksSolvedBySubstitutions S κ :=
  fun s s' hd => h (_, s.index.val) (_, s'.index.val) _ _ s.rayRef_eq s'.rayRef_eq hd

end Solved

/-! ## The principal solution solves the links, and factors every solution -/

section Principal

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The solution of a class solves the links of its stars**: a ray at a vertex, linked to a ray
of a star, is joined by an edge to a vertex at that star (saturation, and at most one partner), and
the solution, reified, makes their colour-erased terms one. -/
theorem vertexSubst_solves (hone : R.AtMostOnePartner B)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    {v : Fin d.onRaw.presentation.graph.vertexCount} {p j p' : Nat} {x y : Term σ}
    (hx : R.rayRef (d.onRaw.presentation.map.vertex v) p = some x) (hy : R.rayRef j p' = some y)
    (hd : Dual B x y) :
    ∃ w : Fin d.onRaw.presentation.graph.vertexCount, d.onRaw.presentation.map.vertex w = j ∧
      Term.subst (vertexSubst hMGU d v) (Term.underlying x) =
        Term.subst (vertexSubst hMGU d w) (Term.underlying y) := by
  obtain ⟨-, hsat⟩ := onRaw_correct_saturated d
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  obtain ⟨s, hsi, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
  obtain ⟨w', q, hdq, he⟩ :=
    d.onRaw.exists_edge_of_portIncident (classSolution hMGU d).solves r
      (d.onRaw.portIncident_of_dual hsat r s hd)
  have hdq' : Dual B r.value q.value := hdq.elim id Dual.symm
  obtain ⟨hj, hidx⟩ := hone r s q hd hdq'
  refine ⟨w', hj.symm, ?_⟩
  subst hj
  have hqs : q.value = s.value := by
    have h1 := q.rayRef_eq
    have h2 := s.rayRef_eq
    rw [hidx] at h2
    exact Option.some.inj (h1.symm.trans h2)
  have f := (SourceDualDescent.toSource_subst_fromTerm (ScopeCode.forFin _) _ _ _).symm.trans
    ((congrArg (ScopedTerm.toSource (ScopeCode.forFin _)) he).trans
      (SourceDualDescent.toSource_subst_fromTerm (ScopeCode.forFin _) _ _ _))
  rw [hqs] at f
  exact f

/-- Forgetting the scope of a term placed at one scope gives the term back. -/
theorem forget_fromTerm {V : Type} (w : V) (t : Term σ) :
    ScopedTerm.forget (ScopedTerm.fromTerm w t) = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => ScopedTerm.forget (ScopedTerm.fromTerm w (args i))) =
        Term.app head args
      exact congrArg (Term.app head) (funext ih)

/-- Decoding the reified variables, then substituting, is substituting in the scoped term and
forgetting the scopes. -/
theorem subst_toSource_forFin {n : Nat} (hn : 0 < n) (μ : Fin n → Nat → ScopedTerm σ (Fin n)) :
    ∀ s : ScopedTerm σ (Fin n),
      Term.subst (fun k => ScopedTerm.forget (μ (ScopeCode.forFinDecode n hn k).1
          (ScopeCode.forFinDecode n hn k).2)) (s.toSource (ScopeCode.forFin n)) =
        ScopedTerm.forget (ScopedTerm.subst μ s)
  | .var w y => by
      show ScopedTerm.forget (μ (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode w y)).1
          (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode w y)).2) = _
      rw [ScopeCode.forFinDecode_encode]
      rfl
  | .app head args => by
      change Term.app head (fun i => Term.subst _ ((args i).toSource (ScopeCode.forFin n))) =
        Term.app head (fun i => ScopedTerm.forget (ScopedTerm.subst μ (args i)))
      exact congrArg (Term.app head) (funext fun i => subst_toSource_forFin hn μ (args i))

/-- **The principal solution factors every solution**: if a family `κ` of star substitutions solves
the links of `R`, then on the stars of a class it is a substitution `τ` of the class's solution,
read at their vertices. -/
theorem exists_factor_vertexSubst (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    {κ : Nat → Nat → Term σ} (hκ : R.LinksSolvedBySubstitutions B κ) :
    ∃ τ : Nat → Term σ, ∀ (v : Fin d.onRaw.presentation.graph.vertexCount) (x : Nat),
      Term.subst τ (vertexSubst hMGU d v x) = κ (d.onRaw.presentation.map.vertex v) x := by
  let δ' := presentedDiagramOver d.onRaw
  have hn : 0 < δ'.graph.vertexCount := δ'.diagram.connected.1
  let w₀ : Fin δ'.graph.vertexCount := ⟨0, hn⟩
  let η : Fin δ'.graph.vertexCount → Nat → ScopedTerm σ (Fin δ'.graph.vertexCount) :=
    fun w x => ScopedTerm.fromTerm w₀ (κ (δ'.diagram.presentation.map.vertex w) x)
  have hη : ∀ e, ScopedEquation.Satisfied η (δ'.underlyingEquation e) := by
    intro e
    change ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.source e) _) =
      ScopedTerm.subst _ (ScopedTerm.fromTerm (δ'.graph.target e) _)
    rw [ScopedTerm.subst_fromTerm_fromTerm (fun w => κ (δ'.diagram.presentation.map.vertex w)),
      ScopedTerm.subst_fromTerm_fromTerm (fun w => κ (δ'.diagram.presentation.map.vertex w))]
    congr 1
    rw [← δ'.diagram.presentation.map.preservesSource e,
      ← δ'.diagram.presentation.map.preservesTarget e]
    exact hκ _ _ (δ'.diagram.presentation.map.edge e).dual
  obtain ⟨μ, hμ⟩ := (classSolution hMGU d).principal η hη
  refine ⟨fun k => ScopedTerm.forget (μ (ScopeCode.forFinDecode _ hn k).1
    (ScopeCode.forFinDecode _ hn k).2), fun v x => ?_⟩
  unfold vertexSubst
  rw [subst_toSource_forFin hn μ, ← hμ v x]
  exact forget_fromTerm _ _

end Principal

/-! ## The principal substitution of a star -/

section Substitution

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (H : SolvableForest R B N)

/-- **The principal substitution of a star** of a solvable forest: its class's principal solution at
its vertex (and the identity where there is no star). -/
noncomputable def principalSubst (i : Nat) : Nat → Term σ :=
  if h : (R i).isSome then vertexSubst hMGU (forestClass H ⟨i, h⟩) (forestVertex H ⟨i, h⟩)
  else Term.var

/-- **The substitution at a vertex is the principal substitution of its star.** -/
theorem vertexSubst_eq_principalSubst {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B}
    {w : Fin d.onRaw.presentation.graph.vertexCount} {o : R.Occurrence}
    (hw : d.onRaw.presentation.map.vertex w = o.val) :
    vertexSubst hMGU d w = principalSubst hMGU H o.val := by
  unfold principalSubst
  rw [dite_eq_left o.property]
  exact eq_forestVertex H (fun d w => vertexSubst hMGU d w) hw

theorem plainTerm_principalSubst (i z : Nat) : PlainTerm (principalSubst hMGU H i z) := by
  unfold principalSubst
  split
  · exact plainTerm_vertexSubst hMGU _ _ _
  · exact PlainTerm.var z

/-- **The principal substitutions solve the links of `B`**: a ray and a partner of it have one
colour-erased term under the substitutions of their stars. -/
theorem principalSubst_solves {a b : Nat × Nat} {x y : Term σ} (ha : R.rayRef a.1 a.2 = some x)
    (hb : R.rayRef b.1 b.2 = some y) (hd : Dual B x y) :
    Term.subst (principalSubst hMGU H a.1) (Term.underlying x) =
      Term.subst (principalSubst hMGU H b.1) (Term.underlying y) := by
  let oa : R.Occurrence := ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩
  let ob : R.Occurrence := ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩
  have hx : R.rayRef ((forestClass H oa).onRaw.presentation.map.vertex (forestVertex H oa)) a.2 =
      some x := by
    rw [forestVertex_spec H oa]
    exact ha
  obtain ⟨w, hw, he⟩ := vertexSubst_solves hMGU H.partner (forestClass H oa) hx hb hd
  rw [vertexSubst_eq_principalSubst hMGU H (o := oa) (forestVertex_spec H oa)] at he
  rw [he, vertexSubst_eq_principalSubst hMGU H (o := ob) hw]

/-- **The principal substitutions are a family of substitutions, one per star, that solves the links
of `B`.** -/
theorem principalSubst_linksSolved :
    R.LinksSolvedBySubstitutions B (principalSubst hMGU H) :=
  linksSolvedBySubstitutions_of_refs fun a b _ _ hx hz hd =>
    principalSubst_solves hMGU H (a := a) (b := b) hx hz hd

/-- **The principal substitutions factor every solution**: for a solution of the links of `B`, the
substitutions of the stars of one class compose with one further substitution to it. -/
theorem exists_factor_principalSubst {κ : Nat → Nat → Term σ}
    (hκ : R.LinksSolvedBySubstitutions B κ) (o : R.Occurrence) :
    ∃ τ : Nat → Term σ, ∀ o' : R.Occurrence, forestClass H o' = forestClass H o →
      ∀ z, Term.subst τ (principalSubst hMGU H o'.val z) = κ o'.val z := by
  obtain ⟨τ, hτ⟩ := exists_factor_vertexSubst hMGU (forestClass H o) hκ
  refine ⟨τ, fun o' hcl z => ?_⟩
  have hv : (forestClass H o).HasVertexAt o'.val := by
    rw [← hcl]
    exact forestClass_hasVertexAt H o'
  obtain ⟨w, hw⟩ : ∃ w, (forestClass H o).onRaw.presentation.map.vertex w = o'.val :=
    hv.of_class (presentedDiagramOver (forestClass H o).onRaw) (forestClass H o).onRaw_class
  rw [← vertexSubst_eq_principalSubst hMGU H (o := o') hw, hτ w z, hw]

end Substitution

/-! ## The rays of the contracted constellation of a forest -/

section Rays

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (H : SolvableForest R B N)

/-- **The contracted ray of a free port** is its ray of `R` under the principal substitution of its
star. -/
theorem contracted_rayRef_freeRayRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freePortCount d)) {x : Term σ}
    (hx : R.rayRef (freeRayRef d q).1 (freeRayRef d q).2 = some x) :
    (contracted hMGU R B).rayRef d.val.val.natCode q.val =
      some (Term.subst (principalSubst hMGU H (freeRayRef d q).1) x) := by
  have hval : (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q) = x := by
    have := rayRef_freeRayRef d q
    rw [hx] at this
    exact (Option.some.inj this).symm
  have hocc : (R (freeRayRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
  have hθ : vertexSubst hMGU d (freePortAt d q).val.vertex =
      principalSubst hMGU H (freeRayRef d q).1 :=
    vertexSubst_eq_principalSubst hMGU H (o := ⟨(freeRayRef d q).1, hocc⟩) rfl
  rw [(contracted_rayRef_iff hMGU).mpr ⟨d, q, rfl, rfl, rfl⟩, hval, hθ]

/-- **The ray of a class's star in the contracted constellation**, at its free port: the ray of `R`
there under its star's principal substitution. -/
theorem contractedStar_freeRayRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freePortCount d)) {x : Term σ}
    (hx : R.rayRef (freeRayRef d q).1 (freeRayRef d q).2 = some x) :
    (contractedStar hMGU d).2 q = Term.subst (principalSubst hMGU H (freeRayRef d q).1) x := by
  have hval : (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d q) = x := by
    have := rayRef_freeRayRef d q
    rw [hx] at this
    exact (Option.some.inj this).symm
  have hocc : (R (freeRayRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
  have hθ : vertexSubst hMGU d (freePortAt d q).val.vertex =
      principalSubst hMGU H (freeRayRef d q).1 :=
    vertexSubst_eq_principalSubst hMGU H (o := ⟨(freeRayRef d q).1, hocc⟩) rfl
  rw [contractedStar_ray, hval, hθ]

include H in
/-- **Each ray of the contracted constellation is the principal instance of a ray of `R` with no
partner.** -/
theorem exists_freeRayRef_of_contracted_rayRef {k p : Nat} {y : Term σ}
    (hy : (contracted hMGU R B).rayRef k p = some y) :
    ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freePortCount d))
      (x : Term σ), d.val.val.natCode = k ∧ q.val = p ∧
        R.rayRef (freeRayRef d q).1 (freeRayRef d q).2 = some x ∧
        y = Term.subst (principalSubst hMGU H (freeRayRef d q).1) x ∧
        ∀ (b : Nat × Nat) (z : Term σ), R.rayRef b.1 b.2 = some z → ¬ Dual B x z := by
  obtain ⟨d, q, hk, hp, rfl⟩ := (contracted_rayRef_iff hMGU).mp hy
  have hx := rayRef_freeRayRef d q
  refine ⟨d, q, _, hk, hp, hx, ?_, fun b z hz => not_dual_freeRayRef d q hx hz⟩
  have hocc : (R (freeRayRef d q).1).isSome := d.onRaw.presentation.map.vertexDefined _
  rw [vertexSubst_eq_principalSubst hMGU H (o := ⟨(freeRayRef d q).1, hocc⟩) rfl]

/-- **A ray of `R` with no partner has its principal instance in the contracted constellation**, at
the code of its star's class and the position of its free port. -/
theorem contracted_rayRef_of_free {a : Nat × Nat} {x : Term σ} (hx : R.rayRef a.1 a.2 = some x)
    (hfree : ∀ (b : Nat × Nat) (z : Term σ), R.rayRef b.1 b.2 = some z → ¬ Dual B x z) :
    ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freePortCount d)),
      freeRayRef d q = a ∧ d = forestClass H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩ ∧
        (contracted hMGU R B).rayRef d.val.val.natCode q.val =
          some (Term.subst (principalSubst hMGU H a.1) x) := by
  obtain ⟨q, hq⟩ := exists_freeRayRef H hx hfree
  refine ⟨_, q, hq, rfl, ?_⟩
  have hx' : R.rayRef (freeRayRef _ q).1 (freeRayRef _ q).2 = some x := by
    rw [hq]; exact hx
  rw [contracted_rayRef_freeRayRef hMGU H _ q hx', hq]

include H in
/-- **The contracted constellation of a solvable forest has bounded support**: one star per class,
finitely many. -/
theorem exists_supportBelow_contracted : ∃ M, (contracted hMGU R B).SupportBelow M := by
  obtain ⟨κ, hκ⟩ := H.solvable
  obtain ⟨l, hl⟩ := RawConstellation.AtMostOnePartner.finiteClasses_of_linksSolvedBySubstitutions
    H.support H.partner hκ H.acyclic
  exact ⟨_, supportBelow_ofFamily hl⟩

end Rays

end TranscendentalSyntax.MLL.LocalisedStellar
