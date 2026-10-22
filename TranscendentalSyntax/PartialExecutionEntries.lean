import TranscendentalSyntax.PartialExecutionExpansion

/-!
# Equal entries: a diagram over the execution and its expansion

A ray-injective, correct diagram `Δ` over `Ex_B(Φ)` and its expansion (#186), a
diagram over `Φ` for `A ∪ B`, have the same entry in the execution when both are
saturated: actualising in stages, first the classes for `B` at `Δ`'s vertices and
then `Δ`, is actualising at once, the comparison whose equation side is #181. This
is the entry side of the correspondence in the proofs of ES2022 Lemma 3.17 and
thesis Lemma 64.9, with `Φ′ = ∅`, for the repaired version planned on #135
(gate 5, core part 4d).
- **Free ports.** A free port of `Δ` is a free port of the aligned part at its
  vertex (`partPortOf`) that no link of the expansion uses, and conversely, so the
  free ports of `Δ` are those of its expansion (`expansionFreePorts`).
- **Free rays.** `Δ`'s free ray at a free port is the part's output there, renamed
  by the variant of the star (`freeRayTerm_presented`); the expansion's is the
  part's free ray (`freeRayTerm_expanded`).
- **Outputs.** Each output is an instance of the other at corresponding free
  ports, whichever principal solutions are chosen. A principal solution of the
  expansion factors through each part's, and the factors, read through the
  variants of the stars, solve `Δ` (`expansion_output_instance`). Conversely, the
  parts' principal solutions followed by `Δ`'s (`liftSolution`) solve the
  expansion (`liftSolution_solves`), once `Δ`'s variables are coded injectively at
  one vertex, which decoding undoes (`presented_output_instance`). So the outputs
  are equivalent along the bijection of free ports (`expansion_outputEquivalent`),
  hence variants (`expansion_outputVariant`).
- **Equal entries.** When `Δ` and its expansion are saturated, their classes
  (`presentedClass`, `expandedClass`) have equal entries in `rayInjectiveExecution`,
  as α-classes of stars up to reindexing (`rayInjectiveExecution_expansion`). In
  #184's fragment, under separation (H1) and normalisation for `B` (H2), the
  expansion's saturation follows from `Δ`'s
  (`rayInjectiveExecution_expansion_of_fragment`, by `expandedDiagram_saturated`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for a
diagram presented on the raw `Ex_B(Φ)`. It is new mathematics. The proofs of ES2022
Lemma 3.17 and thesis Lemma 64.9 build a bijection of classes and do not compare
entries; they appeal to the confluence of contraction (ES2022 Thm 2.25, thesis
Corollary 49.36) for the inverse. Here the entries are compared through principal
solutions, without contraction. Not here: that isomorphic diagrams have isomorphic
expansions, and the correspondence of classes (#135, core part 4d).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- Substituting across scopes into a reified scoped term, renamed and tagged at one
vertex, is substituting across scopes into the scoped term. -/
theorem ScopedTerm.substAcross_fromTerm_rename_toSource {ι κ W : Type}
    (τ : κ → Nat → ScopedTerm σ W) (v : κ) (ρ : Nat → Nat) (c : ScopeCode ι)
    (U : ScopedTerm σ ι) :
    ScopedTerm.substAcross τ (ScopedTerm.fromTerm v (Term.rename ρ (U.toSource c))) =
      ScopedTerm.substAcross (fun b y => τ v (ρ (c.encode b y))) U := by
  induction U with
  | var b y => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross τ
            (ScopedTerm.fromTerm v (Term.rename ρ ((args i).toSource c)))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.substAcross (fun b y => τ v (ρ (c.encode b y))) (args i))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- Encoding a finite scope's variables at one vertex of another, then decoding them,
gives them back. -/
theorem ScopedTerm.substAcross_encode_decode {m N : Nat} (hm : 0 < m) (w : Fin N)
    (t : ScopedTerm σ (Fin m)) :
    ScopedTerm.substAcross
        (fun _ k => ScopedTerm.var (ScopeCode.forFinDecode m hm k).1
          (ScopeCode.forFinDecode m hm k).2)
        (ScopedTerm.substAcross (fun v z => ScopedTerm.var w ((ScopeCode.forFin m).encode v z)) t) =
      t := by
  rw [ScopedTerm.substAcross_substAcross]
  conv => rhs; rw [← ScopedTerm.substAcross_var t]
  congr 1
  funext v z
  change ScopedTerm.var (ScopeCode.forFinDecode m hm ((ScopeCode.forFin m).encode v z)).1
    (ScopeCode.forFinDecode m hm ((ScopeCode.forFin m).encode v z)).2 = .var v z
  rw [ScopeCode.forFinDecode_encode]

section Entries

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}
  (δ : PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f))

/-! ## Free ports -/

/-- A position of the star of the execution at an occurrence, as a ray. -/
private noncomputable def starRay (o : (rayInjectiveExecutionRaw hMGU Φ B).Occurrence)
    (k : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt o).1) :
    IndexedRay (rayInjectiveExecutionRaw hMGU Φ B) o.val :=
  { count := ((rayInjectiveExecutionRaw hMGU Φ B).starAt o).1
    star := ((rayInjectiveExecutionRaw hMGU Φ B).starAt o).2
    found := (Option.some_get o.property).symm
    index := k }

/-- An available port of `Δ` is a position of the star at its vertex. -/
theorem position_lt_of_available {v : Fin δ.presentation.graph.vertexCount} {k : Nat}
    (h : PortAvailable (presentedDiagramOver δ) ⟨v, k⟩) :
    k < ((rayInjectiveExecutionRaw hMGU Φ B).starAt (vertexOcc hMGU δ v)).1 := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort ⟨v, k⟩ h
  have hs : (rayInjectiveExecutionRaw hMGU Φ B).starAt (vertexOcc hMGU δ v) = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  rw [hs]
  show k < r.count
  have hk : r.index.val = k := hr
  exact hk ▸ r.index.isLt

/-- The position of the star at a free port of `Δ`. -/
noncomputable def freePosition (p : {p // FreePort (presentedDiagramOver δ) p}) :
    Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (vertexOcc hMGU δ p.val.vertex)).1 :=
  ⟨p.val.position, position_lt_of_available hMGU δ p.property.1⟩

/-- The free port of the aligned part at a free port of `Δ`. -/
noncomputable def partPortOf (p : {p // FreePort (presentedDiagramOver δ) p}) :
    {q // FreePort ((vertexClass hMGU δ p.val.vertex).aligned hMGU).diagram q} :=
  (execPort hMGU (vertexOcc hMGU δ p.val.vertex)).forward (freePosition hMGU δ p)

/-- The origin of an end of a link at a free port of a part is the position of
that free port. -/
private theorem endOrigin_partPort (v : Fin δ.presentation.graph.vertexCount)
    (q : {q // FreePort ((vertexClass hMGU δ v).aligned hMGU).diagram q}) :
    endOrigin hMGU δ (⟨v, q.val.vertex⟩, q.val.position) =
      (v, ((execPort hMGU (vertexOcc hMGU δ v)).backward q).val) := by
  change (v, portPosition hMGU δ v ⟨q.val.vertex, q.val.position⟩) = _
  unfold portPosition
  split
  · rfl
  · exact absurd q.property ‹_›

/-- **A free port of `Δ` gives a free port of its expansion.** -/
noncomputable def expansionPort (hi : DiagramRayInjective (presentedDiagramOver δ))
    (p : {p // FreePort (presentedDiagramOver δ) p}) :
    {q // FreePort (expandedDiagram hMGU δ hi) q} :=
  ⟨⟨(expansion hMGU δ hi).embed p.val.vertex (partPortOf hMGU δ p).val.vertex,
      (partPortOf hMGU δ p).val.position⟩,
    ((expansion hMGU δ hi).freePort_embed_iff rfl _ _ _).mpr ⟨(partPortOf hMGU δ p).property,
      fun g b hg => by
        have h' : (endVertex hMGU δ g b,
            (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position) =
            (p.val.vertex, ((execPort hMGU _).backward (partPortOf hMGU δ p)).val) :=
          (endOrigin_linkEnd hMGU δ g b).symm.trans
            ((congrArg (endOrigin hMGU δ) hg).trans (endOrigin_partPort hMGU δ _ _))
        have hk : ((execPort hMGU (vertexOcc hMGU δ p.val.vertex)).backward
            (partPortOf hMGU δ p)).val = p.val.position := by
          unfold partPortOf
          rw [(execPort hMGU _).leftInv]
          rfl
        have h : (endVertex hMGU δ g b,
            (cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g)).position) =
            (p.val.vertex, p.val.position) := h'.trans (congrArg (Prod.mk _) hk)
        apply p.property.2
        refine ⟨g, ?_⟩
        have hport : cond b (δ.presentation.leftPort g) (δ.presentation.rightPort g) = p.val :=
          RayPort.ext (by cases b <;> exact congrArg Prod.fst h) (congrArg Prod.snd h)
        cases b
        · exact Or.inr hport
        · exact Or.inl hport⟩⟩

/-- The free port of `Δ` behind a free port of a part that no link uses. -/
private theorem back_free (v : Fin δ.presentation.graph.vertexCount)
    (q : {q // FreePort ((vertexClass hMGU δ v).aligned hMGU).diagram q})
    (hnolink : ∀ g b, (expansionData hMGU δ).linkEnd g b ≠ (⟨v, q.val.vertex⟩, q.val.position)) :
    FreePort (presentedDiagramOver δ) ⟨v, ((execPort hMGU (vertexOcc hMGU δ v)).backward q).val⟩ :=
  ⟨portAvailable_of_ray _ _ (starRay hMGU (vertexOcc hMGU δ v) _) rfl,
    port_free_of_noLink hMGU δ v q hnolink⟩

/-- **A free port of the expansion comes from a free port of `Δ`.** -/
noncomputable def expansionPortBack (hi : DiagramRayInjective (presentedDiagramOver δ))
    (q : {q // FreePort (expandedDiagram hMGU δ hi) q}) :
    {p // FreePort (presentedDiagramOver δ) p} :=
  let x := (expansion hMGU δ hi).vertexNumbering.forward q.val.vertex
  have hx : (expansion hMGU δ hi).embed x.1 x.2 = q.val.vertex :=
    (expansion hMGU δ hi).vertexNumbering.leftInv q.val.vertex
  have hq : FreePort (expandedDiagram hMGU δ hi)
      ⟨(expansion hMGU δ hi).embed x.1 x.2, q.val.position⟩ := hx ▸ q.property
  have hparts := ((expansion hMGU δ hi).freePort_embed_iff rfl x.1 x.2 q.val.position).mp hq
  ⟨⟨x.1, ((execPort hMGU (vertexOcc hMGU δ x.1)).backward ⟨⟨x.2, q.val.position⟩, hparts.1⟩).val⟩,
    back_free hMGU δ x.1 ⟨⟨x.2, q.val.position⟩, hparts.1⟩ hparts.2⟩

/-- Reading a free port back at a glued vertex, known to be a given part's vertex. -/
private theorem back_eq (hi : DiagramRayInjective (presentedDiagramOver δ))
    (x : (expansion hMGU δ hi).Vertex) (v : Fin δ.presentation.graph.vertexCount)
    (a : Fin ((vertexClass hMGU δ v).alignedDiagram hMGU).presentation.graph.vertexCount)
    (hx : x = ⟨v, a⟩) (pos : Nat)
    (h₁ : FreePort ((vertexClass hMGU δ x.1).aligned hMGU).diagram ⟨x.2, pos⟩)
    (h₂ : FreePort ((vertexClass hMGU δ v).aligned hMGU).diagram ⟨a, pos⟩) :
    (⟨x.1, ((execPort hMGU (vertexOcc hMGU δ x.1)).backward ⟨⟨x.2, pos⟩, h₁⟩).val⟩ :
      RayPort δ.presentation.graph) =
      ⟨v, ((execPort hMGU (vertexOcc hMGU δ v)).backward ⟨⟨a, pos⟩, h₂⟩).val⟩ := by
  subst hx
  rfl

/-- Reading back the expansion's free port gives `Δ`'s. -/
theorem expansionPortBack_expansionPort (hi : DiagramRayInjective (presentedDiagramOver δ))
    (p : {p // FreePort (presentedDiagramOver δ) p}) :
    expansionPortBack hMGU δ hi (expansionPort hMGU δ hi p) = p := by
  apply Subtype.ext
  have hx : (expansion hMGU δ hi).vertexNumbering.forward
      ((expansion hMGU δ hi).embed p.val.vertex (partPortOf hMGU δ p).val.vertex) =
      ⟨p.val.vertex, (partPortOf hMGU δ p).val.vertex⟩ :=
    (expansion hMGU δ hi).vertexNumbering.rightInv _
  refine (back_eq hMGU δ hi _ _ _ hx _ _ (partPortOf hMGU δ p).property).trans ?_
  have hk : (execPort hMGU (vertexOcc hMGU δ p.val.vertex)).backward
      ⟨⟨(partPortOf hMGU δ p).val.vertex, (partPortOf hMGU δ p).val.position⟩,
        (partPortOf hMGU δ p).property⟩ = freePosition hMGU δ p :=
    (execPort hMGU (vertexOcc hMGU δ p.val.vertex)).leftInv _
  exact RayPort.ext rfl (congrArg Fin.val hk)

/-- And the other way round. -/
theorem expansionPort_expansionPortBack (hi : DiagramRayInjective (presentedDiagramOver δ))
    (q : {q // FreePort (expandedDiagram hMGU δ hi) q}) :
    expansionPort hMGU δ hi (expansionPortBack hMGU δ hi q) = q := by
  apply Subtype.ext
  let x := (expansion hMGU δ hi).vertexNumbering.forward q.val.vertex
  have hx : (expansion hMGU δ hi).embed x.1 x.2 = q.val.vertex :=
    (expansion hMGU δ hi).vertexNumbering.leftInv _
  have hq : FreePort (expandedDiagram hMGU δ hi)
      ⟨(expansion hMGU δ hi).embed x.1 x.2, q.val.position⟩ := by
    rw [hx]
    exact q.property
  have hp := (((expansion hMGU δ hi).freePort_embed_iff rfl x.1 x.2 q.val.position).mp hq).1
  have hval : (partPortOf hMGU δ (expansionPortBack hMGU δ hi q)).val = ⟨x.2, q.val.position⟩ :=
    congrArg Subtype.val
      ((execPort hMGU (vertexOcc hMGU δ x.1)).rightInv ⟨⟨x.2, q.val.position⟩, hp⟩)
  have hv := (congrArg ((expansion hMGU δ hi).embed x.1) (congrArg RayPort.vertex hval)).trans hx
  have hpos := congrArg RayPort.position hval
  exact RayPort.ext hv hpos

/-- **The free ports of `Δ` are those of its expansion.** -/
noncomputable def expansionFreePorts (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    IndexBijection {p // FreePort (presentedDiagramOver δ) p}
      {q // FreePort (expandedDiagram hMGU δ hi) q} where
  forward := expansionPort hMGU δ hi
  backward := expansionPortBack hMGU δ hi
  leftInv := expansionPortBack_expansionPort hMGU δ hi
  rightInv := expansionPort_expansionPortBack hMGU δ hi

/-! ## Free rays -/

/-- **A free ray of `Δ` is the output of its part, renamed**: the ray of the star of
the execution at a free port, as the variant of the star renames the output of the
corresponding free port of the aligned part. -/
theorem freeRayTerm_presented (p : {p // FreePort (presentedDiagramOver δ) p}) :
    (presentedDiagramOver δ).freeRayTerm p = ScopedTerm.fromTerm p.val.vertex
      (Term.rename (execVariant hMGU (vertexOcc hMGU δ p.val.vertex)).permutation.backward
        ((((vertexClass hMGU δ p.val.vertex).aligned hMGU).output (partPortOf hMGU δ p)).toSource
          (ScopeCode.forFin _))) := by
  have hval : ((presentedDiagramOver δ).freeRay p).value =
      ((rayInjectiveExecutionRaw hMGU Φ B).starAt (vertexOcc hMGU δ p.val.vertex)).2
        (freePosition hMGU δ p) :=
    IndexedRay.value_eq_of_position _ (starRay hMGU _ (freePosition hMGU δ p))
      ((presentedDiagramOver δ).freeRay_index p)
  change ScopedTerm.fromTerm p.val.vertex ((presentedDiagramOver δ).freeRay p).value = _
  rw [hval]
  exact congrArg (ScopedTerm.fromTerm p.val.vertex)
    ((Term.rename_backward_forward _ _).symm.trans
      (congrArg (Term.rename _) (execPort_value hMGU _ (freePosition hMGU δ p))))

/-- A ray at an index, under another name of the index. -/
private def IndexedRay.reindexEq {R : RawConstellation σ} {i j : Nat} (h : i = j)
    (r : IndexedRay R i) : IndexedRay R j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

/-- **A free ray of the expansion is the free ray of its part**, at the
corresponding free port. -/
theorem freeRayTerm_expanded (hi : DiagramRayInjective (presentedDiagramOver δ))
    (p : {p // FreePort (presentedDiagramOver δ) p}) :
    (expandedDiagram hMGU δ hi).freeRayTerm (expansionPort hMGU δ hi p) =
      ScopedTerm.fromTerm
        ((expansion hMGU δ hi).embed p.val.vertex (partPortOf hMGU δ p).val.vertex)
        (((vertexClass hMGU δ p.val.vertex).aligned hMGU).diagram.freeRay
          (partPortOf hMGU δ p)).value := by
  have hlabel := (expansion hMGU δ hi).label_embed p.val.vertex (partPortOf hMGU δ p).val.vertex
  have hval : ((expandedDiagram hMGU δ hi).freeRay (expansionPort hMGU δ hi p)).value =
      (((vertexClass hMGU δ p.val.vertex).aligned hMGU).diagram.freeRay
        (partPortOf hMGU δ p)).value :=
    IndexedRay.value_eq_of_position _
      (IndexedRay.reindexEq hlabel.symm
        (((vertexClass hMGU δ p.val.vertex).aligned hMGU).diagram.freeRay (partPortOf hMGU δ p)))
      (((expandedDiagram hMGU δ hi).freeRay_index (expansionPort hMGU δ hi p)).trans
        (DiagramOver.freeRay_index ((vertexClass hMGU δ p.val.vertex).aligned hMGU).diagram
          (partPortOf hMGU δ p)).symm)
  change ScopedTerm.fromTerm _
    ((expandedDiagram hMGU δ hi).freeRay (expansionPort hMGU δ hi p)).value = _
  rw [hval]
  rfl

/-! ## The two outputs -/

/-- An edge's ray at its end, without colours, is the part's actualised source ray,
without colours, renamed. -/
theorem endRay_underlying (g : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    Term.underlying (endRay hMGU δ g b).value = Term.rename
      (execVariant hMGU (vertexOcc hMGU δ (endVertex hMGU δ g b))).permutation.backward
      ((ScopedTerm.subst
        ((vertexClass hMGU δ (endVertex hMGU δ g b)).aligned hMGU).solution.substitution
        (ScopedTerm.fromTerm (endPort hMGU δ g b).val.vertex
          (Term.underlying (endSource hMGU δ g b).value))).toSource
        (ScopeCode.forFin (partSize hMGU δ (endVertex hMGU δ g b)))) := by
  let P := (vertexClass hMGU δ (endVertex hMGU δ g b)).aligned hMGU
  let ρ := (execVariant hMGU (vertexOcc hMGU δ (endVertex hMGU δ g b))).permutation
  have hray : (endRay hMGU δ g b).value = Term.rename ρ.backward
      ((ScopedTerm.subst P.solution.substitution
        (ScopedTerm.fromTerm (endPort hMGU δ g b).val.vertex (endSource hMGU δ g b).value)).toSource
          (ScopeCode.forFin (partSize hMGU δ (endVertex hMGU δ g b)))) := by
    rw [← Term.rename_backward_forward ρ (endRay hMGU δ g b).value, endRay_value,
      SourceDualDescent.toSource_subst_fromTerm]
  rw [hray, Term.underlying_rename, ScopedTerm.toSource_underlying,
    ScopedTerm.underlying_subst_plain _ P.solution.plain_substitution,
    ScopedTerm.fromTerm_underlying]

/-- **The expansion's output is an instance of `Δ`'s output.** A principal solution
of the expansion, moved to a part, factors through the part's principal solution;
the factors, read through the variants of the stars of the execution, solve `Δ`, so
they are an instance of `Δ`'s principal solution, and so is the expansion's output
of `Δ`'s. -/
theorem expansion_output_instance (hi : DiagramRayInjective (presentedDiagramOver δ))
    (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uX : (expandedDiagram hMGU δ hi).PrincipalProblemSolution) :
    ∃ l : Fin δ.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount),
      ∀ p, ScopedTerm.substAcross l (uD.actualisation p) =
        uX.actualisation (expansionPort hMGU δ hi p) := by
  classical
  let G := expansion hMGU δ hi
  have hsol := (G.satisfied_iff rfl uX.substitution).mp uX.solves
  have hfac : ∀ v : Fin δ.presentation.graph.vertexCount,
      ∃ μ : Fin (partSize hMGU δ v) → Nat → ScopedTerm σ (Fin G.graph.vertexCount),
        ∀ a x, uX.substitution (G.embed v a) x = ScopedTerm.substAcross μ
          (((vertexClass hMGU δ v).aligned hMGU).solution.substitution a x) := by
    intro v
    let θ : ScopedEquation.PrincipalFamilySolution
        (fun f => ((vertexClass hMGU δ v).aligned hMGU).diagram.underlyingEquation f) :=
      { substitution := ((vertexClass hMGU δ v).aligned hMGU).solution.substitution
        solves := ((vertexClass hMGU δ v).aligned hMGU).solution.solves
        principal := ((vertexClass hMGU δ v).aligned hMGU).solution.principal }
    exact θ.factor_substAcross
      ⟨0, ((vertexClass hMGU δ v).aligned hMGU).diagram.diagram.connected.1⟩
      (fun a x => uX.substitution (G.embed v a) x) (fun f => hsol.1 v f)
  let μ := fun v => Classical.choose (hfac v)
  have hμ : ∀ v a x, uX.substitution (G.embed v a) x = ScopedTerm.substAcross (μ v)
      (((vertexClass hMGU δ v).aligned hMGU).solution.substitution a x) :=
    fun v => Classical.choose_spec (hfac v)
  have hpos : ∀ v, 0 < partSize hMGU δ v :=
    fun v => ((vertexClass hMGU δ v).aligned hMGU).diagram.diagram.connected.1
  let ν : Fin δ.presentation.graph.vertexCount → Nat → ScopedTerm σ (Fin G.graph.vertexCount) :=
    fun v z => μ v
      (ScopeCode.forFinDecode (partSize hMGU δ v) (hpos v)
        ((execVariant hMGU (vertexOcc hMGU δ v)).permutation.forward z)).1
      (ScopeCode.forFinDecode (partSize hMGU δ v) (hpos v)
        ((execVariant hMGU (vertexOcc hMGU δ v)).permutation.forward z)).2
  have hA : ∀ v (U : ScopedTerm σ (Fin (partSize hMGU δ v))),
      ScopedTerm.substAcross
        (fun b y => ν v ((execVariant hMGU (vertexOcc hMGU δ v)).permutation.backward
          ((ScopeCode.forFin (partSize hMGU δ v)).encode b y))) U =
        ScopedTerm.substAcross (μ v) U := by
    intro v U
    congr 1
    funext b y
    simp only [ν, VariablePermutation.rightInv, ScopeCode.forFinDecode_encode]
  have hB : ∀ g, ScopedTerm.substAcross ν ((presentedDiagramOver δ).underlyingEquation g).lhs =
      ScopedTerm.substAcross ν ((presentedDiagramOver δ).underlyingEquation g).rhs := by
    intro g
    have side : ∀ b, ScopedTerm.substAcross ν (ScopedTerm.fromTerm (endVertex hMGU δ g b)
          (Term.underlying (endRay hMGU δ g b).value)) =
        ScopedTerm.subst uX.substitution (ScopedTerm.fromTerm
          (G.embed (endVertex hMGU δ g b) (endPort hMGU δ g b).val.vertex)
          (Term.underlying (endSource hMGU δ g b).value)) := by
      intro b
      refine (congrArg
        (fun t => ScopedTerm.substAcross ν (ScopedTerm.fromTerm (endVertex hMGU δ g b) t))
        (endRay_underlying hMGU δ g b)).trans ?_
      refine (ScopedTerm.substAcross_fromTerm_rename_toSource _ _ _ _ _).trans ?_
      refine (hA _ _).trans ?_
      exact (ScopedTerm.subst_fromTerm_of_eq uX.substitution _ _ _ (μ _) (hμ _ _) _).symm
    have hlink := hsol.2 g
    rw [G.underlyingEquation_linkEdge rfl g] at hlink
    exact (side true).trans (hlink.trans (side false).symm)
  let uDfam : ScopedEquation.PrincipalFamilySolution
      (fun g => (presentedDiagramOver δ).underlyingEquation g) :=
    { substitution := uD.substitution, solves := uD.solves, principal := uD.principal }
  obtain ⟨l, hl⟩ := uDfam.factor_substAcross ⟨0, δ.connected.1⟩ ν hB
  refine ⟨l, fun p => ?_⟩
  have hν : (fun v x => ScopedTerm.substAcross l (uD.substitution v x)) = ν :=
    funext fun v => funext fun x => (hl v x).symm
  refine (ScopedTerm.substAcross_comp uD.substitution l _).trans ?_
  rw [hν]
  refine (congrArg (ScopedTerm.substAcross ν) (freeRayTerm_presented hMGU δ p)).trans ?_
  refine (ScopedTerm.substAcross_fromTerm_rename_toSource _ _ _ _ _).trans ?_
  refine (hA _ _).trans ?_
  refine Eq.trans ?_
    (congrArg (ScopedTerm.subst uX.substitution) (freeRayTerm_expanded hMGU δ hi p)).symm
  exact (ScopedTerm.subst_fromTerm_of_eq uX.substitution _ _ _ (μ _) (hμ _ _) _).symm

/-- **The parts' principal solutions, followed by a substitution `τ` on `Δ`'s
vertices** read through the variants of the stars and moved to the expansion's
scope by `κ`: at a vertex of a part, the part's principal solution, then `τ`. -/
noncomputable def liftSolution (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount)) :
    Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount) :=
  fun w x => ScopedTerm.substAcross
    (partLift hMGU δ τ κ ((expansion hMGU δ hi).vertexNumbering.forward w).1)
    (((vertexClass hMGU δ ((expansion hMGU δ hi).vertexNumbering.forward w).1).aligned
      hMGU).solution.substitution ((expansion hMGU δ hi).vertexNumbering.forward w).2 x)

/-- At a vertex of a part, it is the part's principal solution followed by `partLift`. -/
theorem liftSolution_embed (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount))
    (v : Fin δ.presentation.graph.vertexCount) (a : Fin (partSize hMGU δ v)) (x : Nat) :
    liftSolution hMGU δ hi τ κ ((expansion hMGU δ hi).embed v a) x =
      ScopedTerm.substAcross (partLift hMGU δ τ κ v)
        (((vertexClass hMGU δ v).aligned hMGU).solution.substitution a x) := by
  show ScopedTerm.substAcross
      (partLift hMGU δ τ κ ((expansion hMGU δ hi).vertexNumbering.forward
        ((expansion hMGU δ hi).vertexNumbering.backward ⟨v, a⟩)).1)
      (((vertexClass hMGU δ ((expansion hMGU δ hi).vertexNumbering.forward
        ((expansion hMGU δ hi).vertexNumbering.backward ⟨v, a⟩)).1).aligned
          hMGU).solution.substitution
        ((expansion hMGU δ hi).vertexNumbering.forward
          ((expansion hMGU δ hi).vertexNumbering.backward ⟨v, a⟩)).2 x) = _
  rw [(expansion hMGU δ hi).vertexNumbering.rightInv]

/-- **It solves the expansion** when `τ` solves `Δ`, whatever `κ` is. -/
theorem liftSolution_solves (hi : DiagramRayInjective (presentedDiagramOver δ))
    (τ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (hτ : ∀ g, ScopedEquation.Satisfied τ ((presentedDiagramOver δ).underlyingEquation g))
    (κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount)) :
    ∀ e, ScopedEquation.Satisfied (liftSolution hMGU δ hi τ κ)
      ((expandedDiagram hMGU δ hi).underlyingEquation e) := by
  let G := expansion hMGU δ hi
  let θ := fun v : Fin δ.presentation.graph.vertexCount =>
    ((vertexClass hMGU δ v).aligned hMGU).solution.substitution
  have hΘ := liftSolution_embed hMGU δ hi τ κ
  refine (G.satisfied_iff rfl _).mpr ⟨fun v f => ?_, fun g => ?_⟩
  · have hfun : (fun a x => liftSolution hMGU δ hi τ κ (G.embed v a) x) =
        fun a x => ScopedTerm.substAcross (partLift hMGU δ τ κ v) (θ v a x) := by
      funext a x
      exact hΘ v a x
    rw [hfun]
    exact (ScopedTerm.substAcross_comp (θ v) (partLift hMGU δ τ κ v) _).symm.trans
      ((congrArg (ScopedTerm.substAcross (partLift hMGU δ τ κ v))
        (((vertexClass hMGU δ v).aligned hMGU).solution.solves f)).trans
        (ScopedTerm.substAcross_comp (θ v) (partLift hMGU δ τ κ v) _))
  · rw [G.underlyingEquation_linkEdge rfl g]
    change ScopedTerm.subst (liftSolution hMGU δ hi τ κ)
        (ScopedTerm.fromTerm (G.embed _ (endPort hMGU δ g true).val.vertex)
          (Term.underlying (endSource hMGU δ g true).value)) =
      ScopedTerm.subst (liftSolution hMGU δ hi τ κ)
        (ScopedTerm.fromTerm (G.embed _ (endPort hMGU δ g false).val.vertex)
          (Term.underlying (endSource hMGU δ g false).value))
    exact (ScopedTerm.subst_fromTerm_of_eq _ _ (θ _) _ _ (hΘ _ _) _).trans
      ((endEquation_side hMGU δ τ κ g true).symm.trans
        ((congrArg (ScopedTerm.substAcross κ) (hτ g)).trans
          ((endEquation_side hMGU δ τ κ g false).trans
            (ScopedTerm.subst_fromTerm_of_eq _ _ (θ _) _ _ (hΘ _ _) _).symm)))

/-- **`Δ`'s output is an instance of the expansion's output.** The parts' principal
solutions followed by `Δ`'s, moved to one vertex of the expansion by an injective
code of `Δ`'s variables, solve the expansion, so they are an instance of its
principal solution; decoding gives `Δ`'s output back. -/
theorem presented_output_instance (hi : DiagramRayInjective (presentedDiagramOver δ))
    (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uX : (expandedDiagram hMGU δ hi).PrincipalProblemSolution) :
    ∃ l : Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin δ.presentation.graph.vertexCount),
      ∀ p, ScopedTerm.substAcross l (uX.actualisation (expansionPort hMGU δ hi p)) =
        uD.actualisation p := by
  let G := expansion hMGU δ hi
  have hN : 0 < (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount :=
    (G.graph_connected G.skeleton_connected).1
  have hm : 0 < δ.presentation.graph.vertexCount := δ.connected.1
  let κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount) :=
    fun v z => .var ⟨0, hN⟩ ((ScopeCode.forFin δ.presentation.graph.vertexCount).encode v z)
  let κ' : Fin (expandedDiagram hMGU δ hi).diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount) :=
    fun _ k => .var (ScopeCode.forFinDecode _ hm k).1 (ScopeCode.forFinDecode _ hm k).2
  obtain ⟨μ, hμ⟩ := uX.principal (liftSolution hMGU δ hi uD.substitution κ)
    (liftSolution_solves hMGU δ hi uD.substitution uD.solves κ)
  refine ⟨fun w x => ScopedTerm.substAcross κ' (μ w x), fun p => ?_⟩
  have hE : ScopedTerm.substAcross κ (uD.actualisation p) =
      ScopedTerm.subst μ (uX.actualisation (expansionPort hMGU δ hi p)) := by
    have lhs : ScopedTerm.substAcross κ (uD.actualisation p) =
        ScopedTerm.substAcross (partLift hMGU δ uD.substitution κ p.val.vertex)
          (((vertexClass hMGU δ p.val.vertex).aligned hMGU).output (partPortOf hMGU δ p)) := by
      refine (congrArg (fun t => ScopedTerm.substAcross κ (ScopedTerm.subst uD.substitution t))
        (freeRayTerm_presented hMGU δ p)).trans ?_
      exact (congrArg (ScopedTerm.substAcross κ)
        (ScopedTerm.subst_fromTerm_rename_toSource _ _ _ _ _)).trans
        (ScopedTerm.substAcross_substAcross _ _ _)
    have rhs : ScopedTerm.subst μ (uX.actualisation (expansionPort hMGU δ hi p)) =
        ScopedTerm.substAcross (partLift hMGU δ uD.substitution κ p.val.vertex)
          (((vertexClass hMGU δ p.val.vertex).aligned hMGU).output (partPortOf hMGU δ p)) := by
      refine (congrArg (fun t => ScopedTerm.subst μ (ScopedTerm.subst uX.substitution t))
        (freeRayTerm_expanded hMGU δ hi p)).trans ?_
      refine (ScopedTerm.subst_comp uX.substitution μ _).trans ?_
      exact ScopedTerm.subst_fromTerm_of_eq _ _ _ _ _
        (fun x => (hμ _ x).symm.trans (liftSolution_embed hMGU δ hi _ κ _ _ x)) _
    exact lhs.trans rhs.symm
  refine (ScopedTerm.substAcross_comp μ κ' _).symm.trans ?_
  rw [← hE]
  exact ScopedTerm.substAcross_encode_decode hm _ _

/-! ## Equal entries -/

/-- **The two outputs are equivalent along the bijection of free ports**, whichever
principal solutions are chosen. -/
theorem expansion_outputEquivalent (hi : DiagramRayInjective (presentedDiagramOver δ))
    (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uX : (expandedDiagram hMGU δ hi).PrincipalProblemSolution) :
    OutputEquivalentAlong (expansionFreePorts hMGU δ hi) uD.actualisation uX.actualisation := by
  obtain ⟨l, hl⟩ := expansion_output_instance hMGU δ hi uD uX
  obtain ⟨l', hl'⟩ := presented_output_instance hMGU δ hi uD uX
  exact ⟨⟨l, hl⟩, ⟨l', fun q =>
    (congrArg (fun q => ScopedTerm.substAcross l' (uX.actualisation q))
      ((expansionFreePorts hMGU δ hi).rightInv q)).symm.trans (hl' _)⟩⟩

/-- **So they are variants.** -/
theorem expansion_outputVariant (hi : DiagramRayInjective (presentedDiagramOver δ))
    (uD : (presentedDiagramOver δ).PrincipalProblemSolution)
    (uX : (expandedDiagram hMGU δ hi).PrincipalProblemSolution) :
    OutputVariant uD.actualisation uX.actualisation :=
  OutputEquivalent.variant ⟨_, expansion_outputEquivalent hMGU δ hi uD uX⟩

/-- `Δ`'s class, when `Δ` is correct and saturated. -/
noncomputable def presentedClass (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => A p f ∨ B p f))) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (rayInjectiveExecutionRaw hMGU Φ B))
      (fun p f => A p f ∨ B p f) :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩, hsat, hc⟩

/-- The expansion's class, when the expansion is saturated. It is correct when `Δ`
is (`expandedDiagram_correct`). -/
noncomputable def expandedClass (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022)
    (hsatX : RayInjectiveSaturated (⟨sourceDiagramOf (expandedDiagram hMGU δ hi),
      expandedDiagram_rayInjective hMGU δ hi⟩ :
        RayInjectiveDiagram (quotientOfRaw Φ) (fun p f => A p f ∨ B p f))) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) (fun p f => A p f ∨ B p f) :=
  ⟨⟨sourceDiagramOf (expandedDiagram hMGU δ hi), expandedDiagram_rayInjective hMGU δ hi⟩,
    hsatX, expandedDiagram_correct hMGU δ hi hc⟩

/-- **Equal entries.** A ray-injective, correct, saturated diagram over `Ex_B(Φ)` and
its expansion, when the expansion is saturated, have the same entry in the
execution: actualising in stages is actualising at once. -/
theorem rayInjectiveExecution_expansion (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => A p f ∨ B p f)))
    (hsatX : RayInjectiveSaturated (⟨sourceDiagramOf (expandedDiagram hMGU δ hi),
      expandedDiagram_rayInjective hMGU δ hi⟩ :
        RayInjectiveDiagram (quotientOfRaw Φ) (fun p f => A p f ∨ B p f))) :
    rayInjectiveExecution hMGU (presentedClass hMGU δ hi hc hsat) =
      rayInjectiveExecution hMGU (expandedClass hMGU δ hi hc hsatX) := by
  obtain ⟨uD⟩ := DiagramOver.principalProblemSolution_exists_of_singleMGU _ hc (hMGU _)
  obtain ⟨uX⟩ := DiagramOver.principalProblemSolution_exists_of_singleMGU _
    (expandedDiagram_correct hMGU δ hi hc) (hMGU _)
  exact (rayInjectiveExecution_eq hMGU (d := presentedClass hMGU δ hi hc hsat)
      ⟨presentedDiagramOver δ, rfl, uD⟩).trans
    ((Quotient.sound
      ((expansion_outputVariant hMGU δ hi uD uX).outputRawStar_variant _ _ _ _)).trans
      (rayInjectiveExecution_eq hMGU (d := expandedClass hMGU δ hi hc hsatX)
        ⟨expandedDiagram hMGU δ hi, rfl, uX⟩).symm)

/-- **Equal entries in the fragment**: with objective stars, disjoint op-closed
selections, and `Φ` separated and normalising, the expansion of a saturated diagram
is saturated (`expandedDiagram_saturated`). -/
theorem rayInjectiveExecution_expansion_of_fragment
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hc : (presentedDiagramOver δ).correct2022)
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => A p f ∨ B p f)))
    (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (hsep : Φ.Separated A B) (hnorm : Φ.Normalising B) :
    rayInjectiveExecution hMGU (presentedClass hMGU δ hi hc hsat) =
      rayInjectiveExecution hMGU (expandedClass hMGU δ hi hc
        (expandedDiagram_saturated hMGU δ hi hobj hA hB hdisj hsep hnorm hsat)) :=
  rayInjectiveExecution_expansion hMGU δ hi hc hsat _

end Entries

end TranscendentalSyntax.SourceStellar
