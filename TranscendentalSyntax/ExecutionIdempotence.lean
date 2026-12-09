import TranscendentalSyntax.ExecutedColours

/-!
# Executing again changes nothing

Thesis §49.55 proves that execution is idempotent for objective constellations,
and §49.57 warns that it can be lost with internal colours, as in the example of
§§49.50–49.53. Here, on the ray-injective domain, with ES2022's correctness and
structural saturation, under `hMGU`, it holds for every constellation, because of
how this library executes: underlying equations erase every colour
(`DiagramOver.underlyingEquation`, the formal `⌊·⌋` of thesis §48.7), so
principal solutions are plain (`PrincipalProblemSolution.plain_substitution`),
and execution leaves no link for its selection (#176). The thesis's worked
examples keep inner colours instead; that discrepancy is open on #30 ("The thesis
defines ⌊·⌋ two ways"), and nothing here settles the thesis's behaviour with
internal colours, or its iterated and hyper execution (§§49.50–49.61).

- **no links, no change**: if a raw constellation `R` has no link for `S`, no
  presentation of it has one (`DiagramOver.no_edge_of_unlinked`), so every
  diagram over it is one star (`DiagramOver.vertexCount_eq_one_of_unlinked`,
  `DiagramOver.vertex_eq_of_unlinked`), isomorphic to the one-vertex diagram on
  that star (`DiagramOver.singleIsoOfUnlinked`).
  The correct saturated classes are then the occurrences of `R`
  (`unlinkedCensus`), each entry is the star at its occurrence
  (`rayInjectiveExecution_unlinked`), and the execution is `R` again, up to
  equivalence of presentations (`rayInjectiveExecutionRaw_unlinked`). The entry
  of a class of the one-vertex diagram on a star is that star even when other
  stars are linked (`rayInjectiveExecution_of_single`), the star's positions
  are that diagram's free ports (`PresentedDiagram.singleFreePorts`, moved here
  from `StagedExecutionExpansion` by #58 record 7540818610), and a diagram with
  one vertex, at that star, and no edge is isomorphic to it
  (`PresentedDiagram.singleIsomorphism`, the part isomorphism at such a part in
  the round trips of staged execution and of hiding adequacy, and the
  isomorphism of `DiagramOver.singleIsoOfUnlinked`);
- **idempotence**: the execution for `B` has no link for `B`
  (`rayInjectiveExecutionRaw_no_dependencyEdge`), so executing it again for `B`
  gives it back (`rayInjectiveExecutionRaw_idempotent`), and so does executing it
  for any `A` contained in `B` (`rayInjectiveExecutionRaw_execute_sub`), since a
  link for `A` is a link for `B` (`Dual.mono`).

No objectivity hypothesis is needed, since the absence of links for `B` needs
none. In this calculus, the case `A ⊆ B` of ES2022 Lemma 3.17 with `Φ′ = ∅`,
`Ex_{A∪B}(Ex_B(Φ)) = Ex_{A∪B}(Φ)`, is an instance: `A ∪ B` is then `B`. Lemma 5.2
uses Lemma 3.17 with `A ∪ B` all colours. Lemma 3.17 for disjoint `A` and `B` is
a separate matter.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## No links, no change -/

section Unlinked

variable {R : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **With no link in `R`, no presentation of it has one**, so no diagram over it
has an edge. -/
theorem DiagramOver.no_edge_of_unlinked (hR : DependencyEdge R S → False)
    (ε : DiagramOver (quotientOfRaw R) S) (e : Fin ε.graph.edgeCount) :
    False :=
  let ⟨f⟩ := RawConstellation.presentationEquivalent_of_quotient_eq ε.identifies
  hR (f.edge (ε.diagram.presentation.map.edge e))

/-- **So a diagram over it is one star**, being connected. -/
theorem DiagramOver.vertexCount_eq_one_of_unlinked (hR : DependencyEdge R S → False)
    (ε : DiagramOver (quotientOfRaw R) S) : ε.graph.vertexCount = 1 := by
  obtain ⟨hpos, hwalk⟩ := ε.diagram.connected
  have hall : ∀ u v : Fin ε.graph.vertexCount, u = v := by
    intro u v
    have w := hwalk u v
    induction w with
    | refl => rfl
    | step e _ _ _ => exact (DiagramOver.no_edge_of_unlinked hR ε e).elim
  rcases Nat.lt_or_ge 1 ε.graph.vertexCount with h | h
  · have h01 : (0 : Nat) = 1 := congrArg Fin.val (hall ⟨0, hpos⟩ ⟨1, h⟩)
    exact absurd h01 (by decide)
  · have hpos : 0 < ε.graph.vertexCount := hpos
    omega

/-- **With no link, a diagram has one vertex**: any two of its vertices are equal. -/
theorem DiagramOver.vertex_eq_of_unlinked (hR : DependencyEdge R S → False)
    (ε : DiagramOver (quotientOfRaw R) S) (v w : Fin ε.graph.vertexCount) :
    v = w :=
  Fin.ext (by
    have h := DiagramOver.vertexCount_eq_one_of_unlinked hR ε
    have hv := v.isLt
    have hw := w.isLt
    omega)

variable (S) in
/-- The one-vertex diagram on an occurrence, presented on `R`. -/
def PresentedDiagram.single (o : R.Occurrence) : PresentedDiagram R S where
  presentation :=
    { graph := ⟨1, 0, Fin.elim0, Fin.elim0⟩
      map :=
        { vertex := fun _ => o.val
          vertexDefined := fun _ => o.property
          edge := Fin.elim0
          preservesSource := fun f => Fin.elim0 f
          preservesTarget := fun f => Fin.elim0 f } }
  connected := FiniteMultigraph.singleton_connected
  rayLinksSimple := ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩

variable (S) in
/-- The one-vertex diagram on an occurrence. -/
def DiagramOver.single (o : R.Occurrence) : DiagramOver (quotientOfRaw R) S :=
  presentedDiagramOver (PresentedDiagram.single S o)

theorem DiagramOver.single_rayInjective (o : R.Occurrence) :
    DiagramRayInjective (DiagramOver.single S o) :=
  fun _ f => Fin.elim0 f

theorem DiagramOver.single_correct (o : R.Occurrence) : (DiagramOver.single S o).correct2022 :=
  ⟨fun v x => .var v x, fun f => Fin.elim0 f⟩

/-- **A diagram with one vertex, at `o`, and no edge is the one-vertex diagram on `o`**
(`PresentedDiagram.single`), up to isomorphism: the one vertex goes to the one vertex. It is the
part isomorphism at a part with one vertex and no edge, in the round trips of staged execution
(`StagedContraction.singletonPartIso`) and of hiding adequacy (`HidingRoundTrip.wPartIso`), and
the isomorphism onto a diagram over a constellation with no link
(`DiagramOver.singleIsoOfUnlinked`). -/
def PresentedDiagram.singleIsomorphism {R : RawConstellation σ} {S : Bool → Nat → Prop}
    (o : R.Occurrence) {ε : DiagramOver (quotientOfRaw R) S} {v : Fin ε.graph.vertexCount}
    (hv : ∀ w, w = v) (hedge : ε.graph.edgeCount = 0)
    (ho : o.val = ε.diagram.presentation.map.vertex v) :
    DiagramOverIsomorphism (presentedDiagramOver (PresentedDiagram.single S o)) ε where
  vertex :=
    { forward := fun _ => v
      backward := fun _ => ⟨0, Nat.zero_lt_one⟩
      leftInv := fun a => Fin.ext (Nat.lt_one_iff.mp (show a.val < 1 from a.isLt)).symm
      rightInv := fun b => (hv b).symm }
  edge :=
    { forward := fun f => Fin.elim0 f
      backward := fun f => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq f.isLt hedge)).elim
      leftInv := fun f => Fin.elim0 f
      rightInv := fun f => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq f.isLt hedge)).elim }
  starLabel _ := ho
  rayLink f := Fin.elim0 f

/-- **With no link, a diagram whose vertex is at `o` is the one-vertex diagram on `o`**, up to
isomorphism: it has one vertex (`DiagramOver.vertex_eq_of_unlinked`) and no edge
(`DiagramOver.no_edge_of_unlinked`), so `PresentedDiagram.singleIsomorphism` applies. -/
def DiagramOver.singleIsoOfUnlinked (hR : DependencyEdge R S → False) (o : R.Occurrence)
    (ε : DiagramOver (quotientOfRaw R) S) (hlabel : ∀ v, ε.diagram.presentation.map.vertex v = o.val) :
    DiagramOverIsomorphism (DiagramOver.single S o) ε :=
  PresentedDiagram.singleIsomorphism o
    (v := ⟨0, by have := DiagramOver.vertexCount_eq_one_of_unlinked hR ε; omega⟩)
    (fun w => DiagramOver.vertex_eq_of_unlinked hR ε w _)
    (by
      rcases Nat.eq_zero_or_pos ε.graph.edgeCount with h | h
      · exact h
      · exact (DiagramOver.no_edge_of_unlinked hR ε ⟨0, h⟩).elim)
    (hlabel _).symm

/-- **A one-vertex diagram is saturated**: an extension has no edge either, so it
is the same one vertex. -/
theorem DiagramOver.single_saturated (hR : DependencyEdge R S → False) (o : R.Occurrence) :
    RayInjectiveSaturated (⟨sourceDiagramOf (DiagramOver.single S o),
      DiagramOver.single_rayInjective o⟩ : RayInjectiveDiagram (quotientOfRaw R) S) := by
  intro e hext
  obtain ⟨ε, hε⟩ := Quotient.exists_rep e.val
  obtain ⟨f⟩ := sourceExtension_all_presentations hext (DiagramOver.single S o) ε rfl hε
  have hlabel : ∀ v, ε.diagram.presentation.map.vertex v = o.val := by
    intro v
    rw [DiagramOver.vertex_eq_of_unlinked hR ε v (f.vertex.forward ⟨0, Nat.zero_lt_one⟩)]
    exact (f.starLabel ⟨0, Nat.zero_lt_one⟩).symm
  have heq : e.val = sourceDiagramOf (DiagramOver.single S o) :=
    hε.symm.trans (sourceDiagram_eq_of_iso (DiagramOver.singleIsoOfUnlinked hR o ε hlabel)).symm
  change SourceExtension e.val (sourceDiagramOf (DiagramOver.single S o))
  rw [heq]
  exact sourceExtension_refl _

/-- Every presentation has stars at the same indices as `R`. -/
private theorem isSome_raw (ε : DiagramOver (quotientOfRaw R) S) (j : Nat) :
    (ε.raw j).isSome = (R j).isSome := by
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming R ε.raw).mp ε.identifies.symm
  rw [← hρ]
  simp [renameRawConstellation]

/-- The occurrence labelling a class's one vertex. -/
private noncomputable def label (hR : DependencyEdge R S → False)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) : R.Occurrence :=
  ⟨d.val.val.rep.diagram.presentation.map.vertex
      ⟨0, by rw [DiagramOver.vertexCount_eq_one_of_unlinked hR d.val.val.rep]; decide⟩, by
    have h := d.val.val.rep.diagram.presentation.map.vertexDefined
      ⟨0, by rw [DiagramOver.vertexCount_eq_one_of_unlinked hR d.val.val.rep]; decide⟩
    unfold Occurs at h
    rwa [isSome_raw] at h⟩

/-- The correct saturated class of the one-vertex diagram on `o`. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.single (hR : DependencyEdge R S → False)
    (o : R.Occurrence) : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S :=
  ⟨⟨sourceDiagramOf (DiagramOver.single S o), DiagramOver.single_rayInjective o⟩,
    DiagramOver.single_saturated hR o, DiagramOver.single_correct o⟩

/-- **With no link, the correct saturated classes are the occurrences**: each is
the one-vertex diagram on its star. -/
noncomputable def unlinkedCensus (hR : DependencyEdge R S → False) :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) R.Occurrence where
  forward := label hR
  backward := RayInjectiveCorrectSaturatedDiagram.single hR
  leftInv d := Subtype.ext (Subtype.ext (by
    change sourceDiagramOf (DiagramOver.single S (label hR d)) = d.val.val
    rw [← d.val.val.rep_class]
    exact sourceDiagram_eq_of_iso (DiagramOver.singleIsoOfUnlinked hR _ d.val.val.rep fun v =>
      congrArg d.val.val.rep.diagram.presentation.map.vertex
        (DiagramOver.vertex_eq_of_unlinked hR _ _ _))))
  rightInv o := by
    obtain ⟨iso⟩ := Quotient.exact (SourceDiagram.rep_class
      (sourceDiagramOf (DiagramOver.single S o)))
    exact Subtype.ext (iso.starLabel _)

/-! ### Entries -/

/-- Every position of the star is a free port of the one-vertex diagram. -/
private theorem single_free (o : R.Occurrence) (k : Fin (R.starAt o).1) :
    FreePort (DiagramOver.single S o) ⟨⟨0, Nat.zero_lt_one⟩, k.val⟩ :=
  ⟨((DiagramOver.single S o).portAvailable_iff _).mpr k.isLt, fun ⟨f, _⟩ => Fin.elim0 f⟩

/-- The free ports of the one-vertex diagram are the positions of its star. -/
private def singlePorts (o : R.Occurrence) :
    IndexBijection {p : RayPort (DiagramOver.single S o).graph //
      FreePort (DiagramOver.single S o) p} (Fin (R.starAt o).1) where
  forward p := ⟨p.val.position, ((DiagramOver.single S o).portAvailable_iff p.val).mp p.property.1⟩
  backward k := ⟨⟨⟨0, Nat.zero_lt_one⟩, k.val⟩, single_free o k⟩
  leftInv p := by
    obtain ⟨⟨v, k⟩, hp⟩ := p
    have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
      have := v.isLt
      change v.val < 1 at this
      change v.val = 0
      omega)
    subst hv
    rfl
  rightInv _ := rfl

private theorem substAcross_fromTerm {V W : Type} (v : V) (w : W) (t : Term σ) :
    ScopedTerm.substAcross (fun _ x => ScopedTerm.var w x) (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm w t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross (fun _ x => ScopedTerm.var w x)
          (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.fromTerm w (args i))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- A class of the one-vertex diagram on `o`, presented by that diagram, with no
edge to solve. -/
private noncomputable def singlePresentation
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S} {o : R.Occurrence}
    (hd : sourceDiagramOf (DiagramOver.single S o) = d.val.val) : d.Presentation :=
  ⟨DiagramOver.single S o, hd, .ofNoEdges _ rfl⟩

/-- Its output is the star on `o`, ray by ray. -/
private theorem single_output {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S}
    {o : R.Occurrence} (hd : sourceDiagramOf (DiagramOver.single S o) = d.val.val) :
    OutputEquivalent (singlePresentation hd).output
      (fun k : Fin (R.starAt o).1 => ScopedTerm.fromTerm (0 : Fin 1) ((R.starAt o).2 k)) := by
  have hout : ∀ p, (singlePresentation hd).output p =
      ScopedTerm.fromTerm p.val.vertex ((R.starAt o).2 ((singlePorts o).forward p)) :=
    fun p => (DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation
      (DiagramOver.single S o) rfl p).trans (DiagramOver.freeRayTerm_eq _ p)
  refine ⟨singlePorts o, ⟨fun _ x => .var 0 x, fun p => ?_⟩,
    ⟨fun _ x => .var ⟨0, Nat.zero_lt_one⟩ x, fun k => ?_⟩⟩
  · rw [hout]
    exact substAcross_fromTerm _ _ _
  · exact (substAcross_fromTerm _ _ _).trans (hout ((singlePorts o).backward k)).symm

/-- **The entry of a class of the one-vertex diagram on `o` is the star at `o`**,
whatever links the other stars have. -/
theorem rayInjectiveExecution_of_single
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S} {o : R.Occurrence}
    (hd : sourceDiagramOf (DiagramOver.single S o) = d.val.val) :
    rayInjectiveExecution hMGU d = Quotient.mk _ (R.starAt o) := by
  have hcode : (ScopeCode.forFin 1).encode (0 : Fin 1) = id := funext fun x => by
    show 1 * x + 0 = x
    omega
  have hstar : outputRawStar (IndexBijection.identity (Fin (R.starAt o).1)) (ScopeCode.forFin 1)
      (fun k => ScopedTerm.fromTerm (0 : Fin 1) ((R.starAt o).2 k)) = R.starAt o :=
    congrArg (Sigma.mk (R.starAt o).1) (funext fun k =>
      (ScopedTerm.toSource_fromTerm (ScopeCode.forFin 1) (0 : Fin 1) ((R.starAt o).2 k)).trans
        (by rw [hcode, Term.rename_id]; rfl))
  have h := (single_output hd).variant.outputRawStar_variant
    (DiagramOver.single S o).freePortOrder (IndexBijection.identity _) (ScopeCode.forFin _)
    (ScopeCode.forFin 1)
  rw [hstar] at h
  exact (rayInjectiveExecution_eq hMGU (singlePresentation hd)).trans (Quotient.sound h)

/-- **With no link, the entry of the class on `o` is the star at `o`.** -/
theorem rayInjectiveExecution_single
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hR : DependencyEdge R S → False) (o : R.Occurrence) :
    rayInjectiveExecution hMGU (RayInjectiveCorrectSaturatedDiagram.single hR o) =
      Quotient.mk _ (R.starAt o) :=
  rayInjectiveExecution_of_single hMGU rfl

/-- **So the entry of each class is the star at its occurrence.** -/
theorem rayInjectiveExecution_unlinked
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hR : DependencyEdge R S → False) (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    rayInjectiveExecution hMGU d = Quotient.mk _ (R.starAt ((unlinkedCensus hR).forward d)) := by
  have h := rayInjectiveExecution_single hMGU hR ((unlinkedCensus hR).forward d)
  rwa [show RayInjectiveCorrectSaturatedDiagram.single hR ((unlinkedCensus hR).forward d) = d
    from (unlinkedCensus hR).leftInv d] at h

/-- **With no link, the execution is `R` again**, up to equivalence of
presentations: one class for each star, whose entry is that star. -/
noncomputable def rayInjectiveExecutionRaw_unlinked
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hR : DependencyEdge R S → False) :
    (rayInjectiveExecutionRaw hMGU R S).PresentationEquiv R where
  occurrence := (RawConstellation.ofFamilyOccurrences
    RayInjectiveCorrectSaturatedDiagram.natCode_injective _).trans (unlinkedCensus hR)
  star o := (RawStar.VariantMap.ofEq (RawConstellation.ofFamily_starAt o)).trans
    (Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans
      (rayInjectiveExecution_unlinked hMGU hR _))).toVariantMap

end Unlinked

/-- **The positions of a star are the free ports of the one-vertex diagram on it**
(`PresentedDiagram.single`). -/
def PresentedDiagram.singleFreePorts {R : RawConstellation σ} (S : Bool → Nat → Prop)
    (o : R.Occurrence) :
    IndexBijection (Fin (R.starAt o).1)
      {p // FreePort (presentedDiagramOver (PresentedDiagram.single S o)) p} where
  forward k := ⟨⟨⟨0, Nat.zero_lt_one⟩, k.val⟩,
    ((DiagramOver.single S o).portAvailable_iff _).mpr k.isLt, fun ⟨f, _⟩ => Fin.elim0 f⟩
  backward p := ⟨p.val.position,
    ((DiagramOver.single S o).portAvailable_iff p.val).mp p.property.1⟩
  leftInv _ := rfl
  rightInv p := by
    obtain ⟨⟨v, k⟩, hp⟩ := p
    have hv : v = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
      have := v.isLt
      change v.val < 1 at this
      change v.val = 0
      omega)
    subst hv
    rfl

/-! ## Idempotence -/

variable {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **Executing again for `B` gives the execution for `B` back**, up to
equivalence of presentations: it has no link for `B`. -/
noncomputable def rayInjectiveExecutionRaw_idempotent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Φ : RawConstellation σ) (B : Bool → Nat → Prop) :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ B) B).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φ B) :=
  rayInjectiveExecutionRaw_unlinked hMGU (rayInjectiveExecutionRaw_no_dependencyEdge hMGU Φ B)

/-- **And so does executing it for a smaller selection**: a link for `A` would be
a link for `B`. -/
noncomputable def rayInjectiveExecutionRaw_execute_sub
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hAB : ∀ p f, A p f → B p f) (Φ : RawConstellation σ) :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ B) A).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φ B) :=
  rayInjectiveExecutionRaw_unlinked hMGU fun e =>
    rayInjectiveExecutionRaw_no_dependencyEdge hMGU Φ B
      { source := e.source, target := e.target, left := e.left, right := e.right,
        dual := Dual.mono hAB e.dual }

/-- **The same for the execution as a constellation.** -/
theorem rayInjectiveExecutionConstellation_execute_sub
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hAB : ∀ p f, A p f → B p f) (Φ : RawConstellation σ) :
    (rayInjectiveExecutionConstellation hMGU (rayInjectiveExecutionRaw hMGU Φ B) A).PresentationEquivalent
      (rayInjectiveExecutionConstellation hMGU Φ B) :=
  ⟨_, _, rfl, rfl, ⟨rayInjectiveExecutionRaw_execute_sub hMGU hAB Φ⟩⟩

end TranscendentalSyntax.SourceStellar
