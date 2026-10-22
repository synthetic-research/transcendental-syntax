import TranscendentalSyntax.DiagramDecomposition
import TranscendentalSyntax.PartialExecutionExpansion

/-!
# Contracting a diagram into the execution

A ray-injective, correct and saturated diagram `δ` over `Φ` for `A ∪ B`
contracts into a diagram over `Ex_B(Φ)`, the ray-injective execution for `B`
(`rayInjectiveExecutionRaw`): each part of `δ` for `B` (#183) is a correct
saturated class for `B`, so it occurs in `Ex_B(Φ)`, and the contraction has one
vertex per part, at its occurrence, and one edge per link. This is the inverse
map of the proofs of ES2022 Lemma 3.17 (`ϕ⁻¹`, which contracts first the stars
of `Φ` by fusion along `B`) and thesis Lemma 64.9 (`φ⁻¹`, which fuses first along
`D`), with `Φ′ = ∅`, for the repaired version planned on #135 (gate 5, core part
4c); the expansion (#186) goes the other way.
- **Parts are classes.** A part is correct when `δ` is
  (`contractionPart_correct`), and saturated for `B` when `δ` is saturated for
  `A ∪ B` (`contractionPart_saturated`): a free port of the part is free in `δ`,
  or ends a link of `δ`, which is for `A`, so its ray has no colour in `B`. The
  part presents its class (`contractionClass`, `contractionPresentation`), at an
  occurrence of `Ex_B(Φ)` (`contractionOcc`).
- **Ports.** The part is isomorphic to its class's aligned diagram
  (`contractionPartIso`), and presents the class with that diagram's principal
  solution, transported (`contractionPresentation`). The star of `Ex_B(Φ)` at the
  occurrence is a variant of the aligned diagram's output star (`execVariant`),
  so of the part's too (`contractionVariant`), as the two outputs are variants
  along the isomorphism (`DiagramOverIsomorphism.outputVariantMap`). So its ray
  positions are the part's free ports (`contractionPort`), numbered as the
  expansion numbers them, through the isomorphism (`contractionPort_forward`),
  and each ray, renamed, is the output there (`contractionPort_value`). The ends
  of the links of `δ` are free ports of their parts (`linkEndLocal_free`).
- **One solution at the links.** A solution of `δ`, moved to a part, factors
  through the part's principal solution
  (`ScopedEquation.PrincipalFamilySolution.factor_substAcross`), and the factors,
  read through the variants of the stars, unify the underlying rays of `Ex_B(Φ)`
  at the two ends of every link (`exists_linkSolution`).
- **The contraction.** Every link of `δ` is for `A` (`linkEnd_dualA`), so it joins
  a colour and its opposite applied to plain arguments (`ObjectiveRay.dual_prefix`).
  The rays of `Ex_B(Φ)` at its ends are plain instances of its rays, renamed
  (`linkEnd_value_subst`), and one solution unifies their underlying terms, so
  they are dual (`contractionEdge_dual`, `dual_prefix_of_erased_instances`). The
  graph is the skeleton of the decomposition, which is connected, and no two ends
  of links share a port, since `δ` is ray-injective (`contraction_ends_distinct`,
  `contraction_simple`); so the contraction is a diagram (`contraction`), and it
  is ray-injective (`contraction_rayInjective`).
- **Correctness.** The same solution solves the contraction's equations
  (`contraction_correct`).
- **Saturation.** If `δ` is saturated, so is its contraction
  (`contraction_saturated`): no free port of the contraction can be linked
  (`rayInjectiveSaturated_of_not_linkable`, #185). Such a port comes from a free
  port of `δ` (`portOrigin`, `portOrigin_injective`), and a link there would join
  the free ray at that port to a ray of `Φ`, the free ray of some class that the
  partner ray actualises, as in #176 (`SourceDualDescent.dual_of_subst`); so `δ`
  would be linkable at a free port.

Scope: the ray-injective reconstruction of ES2022's execution (ES2020 Def 18,
ES2022 Defs 2.19 and 2.23), under `hMGU`, for a diagram presented on the raw `Φ`
(any diagram over `Φ` can be re-presented there, `DiagramOver.onRaw`), with `Φ`
objective and `A` and `B` disjoint and closed under `op`, the fragment of #184
(`ContractionHypotheses`). Neither separation (H1) nor normalisation (H2) is
needed. So the failure of Lemma 3.17 in #180 lies entirely in the expansion: that
constellation is in the fragment, though not separated, and has no correct
saturated diagram for `A ∪ B` to contract. It is new mathematics, not a source
definition: both proofs fuse along `B` first, by the confluence of fusion (which
ES2022 derives from its Thm 2.25; thesis Corollary 49.36), and assert that the
result is correct and saturated. Expanding the contraction gives `δ` back, up to
isomorphism (`PartialExecutionRoundTrip`). Not here: that isomorphic diagrams have
isomorphic contractions. The isomorphisms `contractionPartIso` are chosen part by
part, and nothing relates the choices for isomorphic diagrams (#135, core part
4d).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Substitutions across scopes -/

/-- Substituting across scopes into a ray tagged at one vertex, where the
substitution there is another substitution moved across scopes. -/
theorem ScopedTerm.substAcross_fromTerm_of_eq {ι κ W : Type} (ζ : ι → Nat → ScopedTerm σ W)
    (a : ι) (θ : κ → Nat → ScopedTerm σ κ) (v : κ) (η : κ → Nat → ScopedTerm σ W)
    (h : ∀ x, ζ a x = ScopedTerm.substAcross η (θ v x)) (t : Term σ) :
    ScopedTerm.substAcross ζ (ScopedTerm.fromTerm a t) =
      ScopedTerm.substAcross η (ScopedTerm.subst θ (ScopedTerm.fromTerm v t)) := by
  induction t with
  | var x => exact h x
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross ζ (ScopedTerm.fromTerm a (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.substAcross η
          (ScopedTerm.subst θ (ScopedTerm.fromTerm v (args i))))
      exact congrArg (ScopedTerm.app head) (funext ih)

/-- A ray at an index, under another name of the index. -/
private def IndexedRay.atIndex {R : RawConstellation σ} {i j : Nat} (h : i = j)
    (r : IndexedRay R i) : IndexedRay R j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

/-! ## Prefix rays -/

/-- **Objective rays dual for `S` are a colour and its opposite**, both in `S`,
applied to plain arguments. -/
theorem ObjectiveRay.dual_prefix {S : Bool → Nat → Prop} {r s : Term σ} (hr : ObjectiveRay r)
    (hs : ObjectiveRay s) (h : Dual S r s) :
    ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f) (u v : Fin (σ.arity f) → Term σ),
      r = .app (.colour pol f hf) u ∧ s = .app (.colour (!pol) f hf) v ∧
        (∀ i, PlainTerm (u i)) ∧ (∀ i, PlainTerm (v i)) ∧ S pol f ∧ S (!pol) f := by
  rcases hr with hr | ⟨p, f, hf, u, rfl, hu⟩
  · exact (PlainTerm.not_hasSelectedColour hr h.1).elim
  rcases hs with hs | ⟨q, g, hg, v, rfl, hv⟩
  · exact (PlainTerm.not_hasSelectedColour hs h.2.1).elim
  obtain ⟨hcr, hcs, θ, heq⟩ := h
  have hhead := heq
  injection hhead with hhead
  injection hhead with hpq hfg
  subst hfg
  have hq : q = !p := by rw [hpq, Bool.not_not]
  subst hq
  refine ⟨p, f, hf, u, v, rfl, rfl, hu, hv, ?_, ?_⟩
  · rcases hcr with hc | ⟨i, hi⟩
    · exact hc
    · exact (PlainTerm.not_hasSelectedColour (hu i) hi).elim
  · rcases hcs with hc | ⟨i, hi⟩
    · exact hc
    · exact (PlainTerm.not_hasSelectedColour (hv i) hi).elim

/-- **A colour of `S` and its opposite, applied to plain arguments, are dual when
some instances of their underlying terms agree**: the two instances, on even and
on odd variables, unify the rays renamed apart (`dual_prefix_of_erased_unifiable`,
`SourceDualDescent.dual_of_subst`). -/
theorem dual_prefix_of_erased_instances (S : Bool → Nat → Prop) (pol : Bool) (f : Nat)
    (hf : σ.colourable f) (u v : Fin (σ.arity f) → Term σ) (hu : ∀ i, PlainTerm (u i))
    (hv : ∀ i, PlainTerm (v i)) (hp : S pol f) (hn : S (!pol) f) (η₁ η₂ : Nat → Term σ)
    (h : Term.subst η₁ (Term.underlying (.app (.colour pol f hf) u)) =
      Term.subst η₂ (Term.underlying (.app (.colour (!pol) f hf) v))) :
    Dual S (.app (.colour pol f hf) u) (.app (.colour (!pol) f hf) v) := by
  have hargs : (fun i => Term.subst η₁ (Term.underlying (u i))) =
      (fun i => Term.subst η₂ (Term.underlying (v i))) := by
    change Term.app (.plain f) (fun i => Term.subst η₁ (Term.underlying (u i))) =
      Term.app (.plain f) (fun i => Term.subst η₂ (Term.underlying (v i))) at h
    injection h
  let μ : Nat → Term σ := fun x => .var (2 * x)
  let ν : Nat → Term σ := fun x => .var (2 * x + 1)
  let η : Nat → Term σ := fun z => if z % 2 = 0 then η₁ (z / 2) else η₂ (z / 2)
  have hμ : ∀ x, PlainTerm (μ x) := fun x => .var _
  have hν : ∀ x, PlainTerm (ν x) := fun x => .var _
  have hημ : (fun x => Term.subst η (μ x)) = η₁ := funext fun x => by
    have h2 : 2 * x % 2 = 0 := by omega
    have h3 : 2 * x / 2 = x := by omega
    show (if 2 * x % 2 = 0 then η₁ (2 * x / 2) else η₂ (2 * x / 2)) = η₁ x
    simp only [h2, h3, ite_true]
  have hην : (fun x => Term.subst η (ν x)) = η₂ := funext fun x => by
    have h2 : (2 * x + 1) % 2 ≠ 0 := by omega
    have h3 : (2 * x + 1) / 2 = x := by omega
    show (if (2 * x + 1) % 2 = 0 then η₁ ((2 * x + 1) / 2) else η₂ ((2 * x + 1) / 2)) = η₂ x
    simp only [h2, h3, ite_false]
  refine SourceDualDescent.dual_of_subst S μ ν (.app (.colour pol f hf) u)
    (.app (.colour (!pol) f hf) v) (Or.inl hp) (Or.inl hn) ?_
  refine dual_prefix_of_erased_unifiable S pol f hf (fun i => Term.subst μ (u i))
    (fun i => Term.subst ν (v i)) (fun i => (hu i).subst_closed μ hμ)
    (fun i => (hv i).subst_closed ν hν) hp hn ⟨η, ?_⟩
  change Term.app (.plain f) (fun i => Term.subst η (Term.underlying (Term.subst μ (u i)))) =
    Term.app (.plain f) (fun i => Term.subst η (Term.underlying (Term.subst ν (v i))))
  refine congrArg (Term.app (.plain f)) (funext fun i => ?_)
  have hi := congrFun hargs i
  rw [(hu i).underlying_eq, (hv i).underlying_eq] at hi
  rw [((hu i).subst_closed μ hμ).underlying_eq, ((hv i).subst_closed ν hν).underlying_eq,
    SourceDualDescent.subst_subst, SourceDualDescent.subst_subst, hημ, hην]
  exact hi

/-! ## Outputs of isomorphic diagrams -/

/-- Renaming every star by the identity leaves a raw constellation as it is. -/
theorem renameRawConstellation_identity (Φ : RawConstellation σ) :
    renameRawConstellation (fun _ => VariablePermutation.identity) Φ = Φ := by
  funext i
  change (Φ i).map (renameRawStar VariablePermutation.identity) = Φ i
  cases Φ i with
  | none => rfl
  | some s => exact congrArg some (congrArg (Sigma.mk s.1) (renameStar_id s.2))

/-- Encoding a decoded code gives the code back. -/
theorem ScopeCode.forFin_encode_forFinDecode (n : Nat) (hn : 0 < n) (k : Nat) :
    (ScopeCode.forFin n).encode (ScopeCode.forFinDecode n hn k).1
      (ScopeCode.forFinDecode n hn k).2 = k :=
  Nat.div_add_mod k n

/-- **The codes of variables, moved along a bijection of the scopes and local
renamings**: the code of variable `x` of scope `v` goes to that of variable `ν v x`
of scope `f v`. -/
def ScopeCode.forFinPermutation {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (f : IndexBijection (Fin n) (Fin m)) (ν : Fin n → VariablePermutation) :
    VariablePermutation where
  forward k := (ScopeCode.forFin m).encode (f.forward (ScopeCode.forFinDecode n hn k).1)
    ((ν (ScopeCode.forFinDecode n hn k).1).forward (ScopeCode.forFinDecode n hn k).2)
  backward k := (ScopeCode.forFin n).encode (f.backward (ScopeCode.forFinDecode m hm k).1)
    ((ν (f.backward (ScopeCode.forFinDecode m hm k).1)).backward
      (ScopeCode.forFinDecode m hm k).2)
  leftInv k := by
    simp only [ScopeCode.forFinDecode_encode, IndexBijection.leftInv,
      VariablePermutation.leftInv]
    exact ScopeCode.forFin_encode_forFinDecode n hn k
  rightInv k := by
    simp only [ScopeCode.forFinDecode_encode, IndexBijection.rightInv,
      VariablePermutation.rightInv]
    exact ScopeCode.forFin_encode_forFinDecode m hm k

theorem ScopeCode.forFinPermutation_encode {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (f : IndexBijection (Fin n) (Fin m)) (ν : Fin n → VariablePermutation) (v : Fin n)
    (x : Nat) :
    (ScopeCode.forFinPermutation hn hm f ν).forward ((ScopeCode.forFin n).encode v x) =
      (ScopeCode.forFin m).encode (f.forward v) ((ν v).forward x) := by
  show (ScopeCode.forFin m).encode (f.forward (ScopeCode.forFinDecode n hn _).1)
    ((ν (ScopeCode.forFinDecode n hn _).1).forward (ScopeCode.forFinDecode n hn _).2) = _
  rw [ScopeCode.forFinDecode_encode]

/-- Moving a scoped term along a bijection of the scopes and local renamings, then
reifying it, renames the reified term by `ScopeCode.forFinPermutation`. -/
theorem ScopedTerm.toSource_representativeTransport {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (f : IndexBijection (Fin n) (Fin m)) (ν : Fin n → VariablePermutation)
    (t : ScopedTerm σ (Fin n)) :
    (ScopedTerm.representativeTransport f ν t).toSource (ScopeCode.forFin m) =
      Term.rename (ScopeCode.forFinPermutation hn hm f ν).forward
        (t.toSource (ScopeCode.forFin n)) := by
  induction t with
  | var v x => exact congrArg Term.var (ScopeCode.forFinPermutation_encode hn hm f ν v x).symm
  | app head args ih =>
      change Term.app head
          (fun i => (ScopedTerm.representativeTransport f ν (args i)).toSource _) =
        Term.app head (fun i => Term.rename _ ((args i).toSource _))
      exact congrArg (Term.app head) (funext ih)

section OutputVariant

variable {Ψ : Constellation σ} {S : Bool → Nat → Prop} {δ ε : DiagramOver Ψ S}

/-- **The reified outputs of isomorphic diagrams are variant stars**, with the
first's principal solution transported to the second: rays correspond along the
free-port bijection, and variables by `ScopeCode.forFinPermutation`
(`DiagramOverIsomorphism.actualisation_transport`). -/
def DiagramOverIsomorphism.outputVariantMap (h : DiagramOverIsomorphism δ ε)
    (ρ : Nat → VariablePermutation) (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (u : δ.PrincipalProblemSolution) {n m : Nat}
    (o : IndexBijection (Fin n) {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (o' : IndexBijection (Fin m) {q : RayPort ε.diagram.presentation.graph // FreePort ε q}) :
    (outputRawStar o (ScopeCode.forFin _) u.actualisation).VariantMap
      (outputRawStar o' (ScopeCode.forFin _)
        (h.principalProblemSolution_transport ρ hraw u).actualisation) where
  rays := o.trans (h.freePortBijection.trans o'.symm)
  permutation := ScopeCode.forFinPermutation δ.diagram.connected.1 ε.diagram.connected.1
    h.vertex fun v => ρ (δ.diagram.presentation.map.vertex v)
  maps i := by
    change Term.rename _ ((u.actualisation (o.forward i)).toSource _) =
      ((h.principalProblemSolution_transport ρ hraw u).actualisation
        (o'.forward (o'.backward (h.freePortBijection.forward (o.forward i))))).toSource _
    rw [o'.rightInv, h.actualisation_transport]
    exact (ScopedTerm.toSource_representativeTransport _ _ _ _ _).symm

end OutputVariant

/-! ## The parts are classes -/

section Parts

variable {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}
  (δ : PresentedDiagram Φ (fun p f => A p f ∨ B p f))

/-- Part `k` of a diagram, for `B`. -/
noncomputable abbrev contractionPart (k : Fin ((presentedDiagramOver δ).partCount B)) :
    DiagramOver (quotientOfRaw Φ) B :=
  (presentedDiagramOver δ).decompositionPartOver B k

/-- **A part is correct** when the diagram is: a solution, moved to the part's
vertices, solves the part's equations, which are some of the diagram's. -/
theorem contractionPart_correct (hc : (presentedDiagramOver δ).correct2022)
    (k : Fin ((presentedDiagramOver δ).partCount B)) : (contractionPart δ k).correct2022 := by
  obtain ⟨θ, hθ⟩ := hc
  have hk : 0 < ((presentedDiagramOver δ).partVertices B k).length :=
    List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k)
  let κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin ((presentedDiagramOver δ).partVertices B k).length) :=
    fun _ y => .var ⟨0, hk⟩ y
  let θk : Fin ((presentedDiagramOver δ).partVertices B k).length → Nat →
      ScopedTerm σ (Fin ((presentedDiagramOver δ).partVertices B k).length) :=
    fun a x => ScopedTerm.substAcross κ (θ ((presentedDiagramOver δ).partVertex B k a) x)
  refine ⟨θk, fun f => ?_⟩
  have key : ∀ f' : Fin ((presentedDiagramOver δ).partEdges B k).length,
      ScopedTerm.subst θk (ScopedTerm.fromTerm (((presentedDiagramOver δ).partGraph B k).source f')
        (Term.underlying (δ.presentation.map.edge
          ((presentedDiagramOver δ).partEdgeAt B k f')).left.value)) =
      ScopedTerm.subst θk (ScopedTerm.fromTerm (((presentedDiagramOver δ).partGraph B k).target f')
        (Term.underlying (δ.presentation.map.edge
          ((presentedDiagramOver δ).partEdgeAt B k f')).right.value)) := by
    intro f'
    let e := (presentedDiagramOver δ).partEdgeAt B k f'
    let L := Term.underlying (δ.presentation.map.edge e).left.value
    let R := Term.underlying (δ.presentation.map.edge e).right.value
    exact ((ScopedTerm.subst_fromTerm_of_eq θk _ θ _ κ (fun _ => rfl) L).trans
      (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v L)))
        ((presentedDiagramOver δ).partVertex_source k f'))).trans
      ((congrArg (ScopedTerm.substAcross κ) (hθ e)).trans
        ((ScopedTerm.subst_fromTerm_of_eq θk _ θ _ κ (fun _ => rfl) R).trans
          (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v R)))
            ((presentedDiagramOver δ).partVertex_target k f'))).symm)
  exact key f

/-- A ray with a colour in `B` at a free port of a part, which a link for
`A ∪ B` of the diagram reaches there, contradicts the diagram's saturation. -/
private theorem part_not_linkable (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => A p f ∨ B p f)))
    (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (k : Fin ((presentedDiagramOver δ).partCount B))
    (p : RayPort ((presentedDiagramOver δ).partGraph B k))
    (hp : ¬ PortIncident (contractionPart δ k) p)
    (s : IndexedRay Φ (δ.presentation.map.vertex ((presentedDiagramOver δ).partVertex B k p.vertex)))
    (hs : s.index.val = p.position) (hsB : HasSelectedColour B s.value)
    (hlink : (presentedDiagramOver δ).Linkable ((presentedDiagramOver δ).liftPort B k p)) : False := by
  let P := (presentedDiagramOver δ).liftPort B k p
  have havail : PortAvailable (presentedDiagramOver δ) P := portAvailable_of_ray _ P s hs
  have hfree : FreePort (contractionPart δ k) p := ⟨havail, hp⟩
  have hnopart := (((presentedDiagramOver δ).decompositionPart_freePort_iff k p).mp hfree).2
  by_cases hinc : PortIncident (presentedDiagramOver δ) P
  · -- The port ends a link of the diagram, which is for `A`, so its ray has no
    -- colour in `B`.
    obtain ⟨e, he⟩ := hinc
    have hlinkE : ¬ (presentedDiagramOver δ).PartEdge B e := hnopart e he
    have hAe : Dual A (δ.presentation.map.edge e).left.value
        (δ.presentation.map.edge e).right.value := by
      rcases ObjectiveRay.dual_union hA hB (hobj _) (hobj _) (δ.presentation.map.edge e).dual with
        h | h
      · exact h
      · exact absurd h hlinkE
    rcases he with he | he
    · have hsrc : (δ.presentation.map.edge e).source = δ.presentation.map.vertex P.vertex := by
        rw [δ.presentation.map.preservesSource e]
        exact congrArg (fun q : RayPort δ.presentation.graph => δ.presentation.map.vertex q.vertex) he
      have hval : (δ.presentation.map.edge e).left.value = s.value :=
        IndexedRay.value_eq_of_position ((δ.presentation.map.edge e).left.atIndex hsrc) s
          ((congrArg RayPort.position he).trans hs.symm)
      exact ObjectiveRay.not_hasSelectedColour_of_disjoint hdisj (hobj _) hAe.1 (hval ▸ hsB)
    · have htgt : (δ.presentation.map.edge e).target = δ.presentation.map.vertex P.vertex := by
        rw [δ.presentation.map.preservesTarget e]
        exact congrArg (fun q : RayPort δ.presentation.graph => δ.presentation.map.vertex q.vertex) he
      have hval : (δ.presentation.map.edge e).right.value = s.value :=
        IndexedRay.value_eq_of_position ((δ.presentation.map.edge e).right.atIndex htgt) s
          ((congrArg RayPort.position he).trans hs.symm)
      exact ObjectiveRay.not_hasSelectedColour_of_disjoint hdisj (hobj _) hAe.2.1 (hval ▸ hsB)
  · -- The port is free in the diagram, where a link contradicts saturation.
    exact (rayInjectiveSaturated_iff_freePort_not_linkable _ hi).mp hsat P ⟨havail, hinc⟩ hlink

/-- **A part is saturated for `B`** when the diagram is saturated for `A ∪ B`,
inside the fragment with disjoint selections closed under `op`: a free port of
the part is free in the diagram, where a link for `B` would be one for `A ∪ B`,
or the end of a link of the diagram that is not for `B`, hence for `A`, whose ray
then has no colour in `B`. -/
theorem contractionPart_saturated (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram _ (fun p f => A p f ∨ B p f)))
    (hobj : Φ.Objective) (hA : OpClosed A) (hB : OpClosed B) (hdisj : ∀ p f, A p f → ¬ B p f)
    (k : Fin ((presentedDiagramOver δ).partCount B)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (contractionPart δ k),
      (presentedDiagramOver δ).decompositionPart_rayInjective hi k⟩ :
        RayInjectiveDiagram (quotientOfRaw Φ) B) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro p hp ⟨out, d, hd, hpos⟩
  have hlink : (presentedDiagramOver δ).Linkable ((presentedDiagramOver δ).liftPort B k p) :=
    ⟨out, d.mono fun _ _ h => Or.inr h, hd, hpos⟩
  cases out with
  | true =>
      exact part_not_linkable δ hi hsat hobj hA hB hdisj k p hp (d.left.atIndex hd) hpos d.dual.1
        hlink
  | false =>
      exact part_not_linkable δ hi hsat hobj hA hB hdisj k p hp (d.right.atIndex hd) hpos d.dual.2.1
        hlink

end Parts

/-! ## Classes, occurrences and ports -/

section Classes

variable {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}

/-- **The hypotheses of the contraction**: a diagram over `Φ` for `A ∪ B` that is
ray-injective, correct and saturated, inside the fragment (#184), with disjoint
selections closed under `op`. -/
structure ContractionHypotheses (δ : PresentedDiagram Φ (fun p f => A p f ∨ B p f)) : Prop where
  rayInjective : DiagramRayInjective (presentedDiagramOver δ)
  correct : (presentedDiagramOver δ).correct2022
  saturated : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), rayInjective⟩ :
    RayInjectiveDiagram _ (fun p f => A p f ∨ B p f))
  objective : Φ.Objective
  opClosedA : OpClosed A
  opClosedB : OpClosed B
  disjoint : ∀ p f, A p f → ¬ B p f

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {δ : PresentedDiagram Φ (fun p f => A p f ∨ B p f)} (h : ContractionHypotheses δ)

/-- **The class of a part**, correct and saturated for `B`. -/
noncomputable def contractionClass (k : Fin ((presentedDiagramOver δ).partCount B)) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B :=
  ⟨⟨sourceDiagramOf (contractionPart δ k),
      (presentedDiagramOver δ).decompositionPart_rayInjective h.rayInjective k⟩,
    contractionPart_saturated δ h.rayInjective h.saturated h.objective h.opClosedA h.opClosedB
      h.disjoint k,
    contractionPart_correct δ h.correct k⟩

/-- The occurrence of the execution for `B` at a part's class. -/
noncomputable def contractionOcc (k : Fin ((presentedDiagramOver δ).partCount B)) :
    (rayInjectiveExecutionRaw hMGU Φ B).Occurrence :=
  (rayInjectiveExecutionRaw_occurrences hMGU).backward (contractionClass h k)

theorem contractionOcc_class (k : Fin ((presentedDiagramOver δ).partCount B)) :
    (rayInjectiveExecutionRaw_occurrences hMGU).forward (contractionOcc hMGU h k) =
      contractionClass h k :=
  (rayInjectiveExecutionRaw_occurrences hMGU).rightInv _

/-- **The aligned diagram of a part's class is isomorphic to the part**
(`RayInjectiveCorrectSaturatedDiagram.aligned`), as both present the class: a
chosen isomorphism, from the aligned diagram onto the part. -/
noncomputable def contractionPartIso (k : Fin ((presentedDiagramOver δ).partCount B)) :
    DiagramOverIsomorphism ((execClass hMGU (contractionOcc hMGU h k)).aligned hMGU).diagram
      (contractionPart δ k) :=
  Classical.choice (Quotient.exact
    (((execClass hMGU (contractionOcc hMGU h k)).aligned hMGU).represents.trans
      (congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B => d.val.val)
        (contractionOcc_class hMGU h k))))

/-- **The part presents its class**, with the aligned diagram's principal solution,
transported along the part's isomorphism. -/
noncomputable def contractionPresentation (k : Fin ((presentedDiagramOver δ).partCount B)) :
    (contractionClass h k).Presentation where
  diagram := contractionPart δ k
  represents := rfl
  solution := (contractionPartIso hMGU h k).principalProblemSolution_transport
    (fun _ => VariablePermutation.identity) (renameRawConstellation_identity Φ)
    ((execClass hMGU (contractionOcc hMGU h k)).aligned hMGU).solution

/-- **The star of the execution at a part's occurrence is a variant of the part's
output star**, as data: of the aligned diagram's output star (`execVariant`), which
is a variant of the part's along the part's isomorphism
(`DiagramOverIsomorphism.outputVariantMap`). -/
noncomputable def contractionVariant (k : Fin ((presentedDiagramOver δ).partCount B)) :
    ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).VariantMap
      (outputRawStar (contractionPart δ k).freePortOrder (ScopeCode.forFin _)
        (contractionPresentation hMGU h k).output) :=
  (execVariant hMGU (contractionOcc hMGU h k)).trans
    ((contractionPartIso hMGU h k).outputVariantMap _ _ _ _ _)

/-- **The ray positions of that star are the part's free ports.** -/
noncomputable def contractionPort (k : Fin ((presentedDiagramOver δ).partCount B)) :
    IndexBijection (Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).1)
      {p // FreePort (contractionPart δ k) p} :=
  (contractionVariant hMGU h k).rays.trans (contractionPart δ k).freePortOrder

/-- **They are numbered as the expansion numbers them**: a position goes to the
free port of the aligned diagram there (`execPort`), carried to the part by its
isomorphism. -/
theorem contractionPort_forward (k : Fin ((presentedDiagramOver δ).partCount B))
    (z : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).1) :
    (contractionPort hMGU h k).forward z =
      (contractionPartIso hMGU h k).freePortBijection.forward
        ((execPort hMGU (contractionOcc hMGU h k)).forward z) :=
  (contractionPart δ k).freePortOrder.rightInv _

/-- A free port of the part is at the position of the corresponding free port of
the aligned diagram. -/
theorem contractionPort_backward (k : Fin ((presentedDiagramOver δ).partCount B))
    (q : {p // FreePort (contractionPart δ k) p}) :
    (contractionPort hMGU h k).backward q =
      (execPort hMGU (contractionOcc hMGU h k)).backward
        ((contractionPartIso hMGU h k).freePortBijection.backward q) := by
  show (execVariant hMGU (contractionOcc hMGU h k)).rays.backward
      (((execClass hMGU (contractionOcc hMGU h k)).aligned hMGU).diagram.freePortOrder.backward
        ((contractionPartIso hMGU h k).freePortBijection.backward
          ((contractionPart δ k).freePortOrder.forward
            ((contractionPart δ k).freePortOrder.backward q)))) = _
  rw [(contractionPart δ k).freePortOrder.rightInv]
  rfl

/-- The ray at a position, renamed by the variant's permutation, is the part's
output at the corresponding free port. -/
theorem contractionPort_value (k : Fin ((presentedDiagramOver δ).partCount B))
    (z : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).1) :
    Term.rename (contractionVariant hMGU h k).permutation.forward
        (((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).2 z) =
      ((contractionPresentation hMGU h k).output ((contractionPort hMGU h k).forward z)).toSource
        (ScopeCode.forFin _) :=
  (contractionVariant hMGU h k).maps z

end Classes

/-! ## The contraction -/

section Contraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}
  {δ : PresentedDiagram Φ (fun p f => A p f ∨ B p f)} (h : ContractionHypotheses δ)

/-- The vertex of the diagram at an end of link `j`: its source end (`true`) or
its target end (`false`). -/
noncomputable abbrev linkEndVertex (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    Fin δ.presentation.graph.vertexCount :=
  cond b (δ.presentation.graph.source ((presentedDiagramOver δ).linkAt B j))
    (δ.presentation.graph.target ((presentedDiagramOver δ).linkAt B j))

/-- The ray of the diagram at an end of a link, at its vertex. -/
noncomputable def linkEndRay (j : Fin ((presentedDiagramOver δ).links B).length) :
    (b : Bool) → IndexedRay Φ (δ.presentation.map.vertex (linkEndVertex j b))
  | true => (δ.presentation.map.edge ((presentedDiagramOver δ).linkAt B j)).left.atIndex
      (δ.presentation.map.preservesSource _)
  | false => (δ.presentation.map.edge ((presentedDiagramOver δ).linkAt B j)).right.atIndex
      (δ.presentation.map.preservesTarget _)

/-- The port of the diagram at an end of a link. -/
theorem linkEndPort (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    cond b (δ.presentation.leftPort ((presentedDiagramOver δ).linkAt B j))
        (δ.presentation.rightPort ((presentedDiagramOver δ).linkAt B j)) =
      ⟨linkEndVertex j b, (linkEndRay j b).index.val⟩ := by
  cases b <;> rfl

/-- The part at an end of a link. -/
noncomputable abbrev linkEndPart (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    Fin ((presentedDiagramOver δ).partCount B) :=
  (presentedDiagramOver δ).partOf B (linkEndVertex j b)

/-- The port of a part at an end of a link. -/
noncomputable def linkEndLocal (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    RayPort ((presentedDiagramOver δ).partGraph B (linkEndPart j b)) :=
  ⟨(presentedDiagramOver δ).localVertex B (linkEndVertex j b), (linkEndRay j b).index.val⟩

/-- Lifted to the diagram, it is the end's port. -/
theorem liftPort_linkEndLocal (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    (presentedDiagramOver δ).liftPort B (linkEndPart j b) (linkEndLocal j b) =
      cond b (δ.presentation.leftPort ((presentedDiagramOver δ).linkAt B j))
        (δ.presentation.rightPort ((presentedDiagramOver δ).linkAt B j)) :=
  (show (presentedDiagramOver δ).liftPort B (linkEndPart j b) (linkEndLocal j b) =
      ⟨linkEndVertex j b, (linkEndRay j b).index.val⟩ from
    RayPort.ext ((presentedDiagramOver δ).partVertex_localVertex _) rfl).trans (linkEndPort j b).symm

/-- The link uses the end's port. -/
private theorem linkAt_usedBy (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    PortUsedBy (presentedDiagramOver δ)
      (cond b (δ.presentation.leftPort ((presentedDiagramOver δ).linkAt B j))
        (δ.presentation.rightPort ((presentedDiagramOver δ).linkAt B j)))
      ((presentedDiagramOver δ).linkAt B j) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

include h in
/-- **An end of a link is a free port of its part**: it is available, and only the
link uses it, by ray-injectivity, and the link is not an edge for `B`. -/
theorem linkEndLocal_free (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    FreePort (contractionPart δ (linkEndPart j b)) (linkEndLocal j b) := by
  refine ((presentedDiagramOver δ).decompositionPart_freePort_iff _ _).mpr ⟨?_, ?_⟩
  · rw [liftPort_linkEndLocal]
    rw [linkEndPort]
    exact portAvailable_of_ray _ _ (linkEndRay j b) rfl
  · intro e he
    rw [liftPort_linkEndLocal] at he
    have heq : e = (presentedDiagramOver δ).linkAt B j :=
      h.rayInjective _ e _ he (linkAt_usedBy j b)
    rw [heq]
    exact (presentedDiagramOver δ).not_partEdge_linkAt j

/-- The position, in the star of the execution at its part's occurrence, of an
end of a link. -/
noncomputable def linkEndPos (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h (linkEndPart j b))).1 :=
  (contractionPort hMGU h (linkEndPart j b)).backward ⟨linkEndLocal j b, linkEndLocal_free h j b⟩

/-- The source ray at an end of a link, at its part's vertex. -/
noncomputable def linkEndSource (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    IndexedRay Φ ((contractionPart δ (linkEndPart j b)).diagram.presentation.map.vertex
      (linkEndLocal j b).vertex) :=
  (linkEndRay j b).atIndex
    (congrArg δ.presentation.map.vertex ((presentedDiagramOver δ).partVertex_localVertex _).symm)

include h in
/-- **A link of the diagram is a link for `A`**: it is not one for `B`, and in the
fragment, with selections closed under `op`, a link for `A ∪ B` is one for `A` or
for `B`. -/
theorem linkEnd_dualA (j : Fin ((presentedDiagramOver δ).links B).length) :
    Dual A (linkEndRay j true).value (linkEndRay j false).value := by
  rcases ObjectiveRay.dual_union h.opClosedA h.opClosedB (h.objective _) (h.objective _)
      (δ.presentation.map.edge ((presentedDiagramOver δ).linkAt B j)).dual with hA | hB
  · exact hA
  · exact absurd hB ((presentedDiagramOver δ).not_partEdge_linkAt j)

/-- The ray of the execution at an end of a link, renamed by its star's variant, is
the part's output at the end's free port. -/
theorem linkEnd_value (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    Term.rename (contractionVariant hMGU h (linkEndPart j b)).permutation.forward
        (((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j b)).value) =
      ((contractionPresentation hMGU h (linkEndPart j b)).output
        ⟨linkEndLocal j b, linkEndLocal_free h j b⟩).toSource (ScopeCode.forFin _) := by
  change Term.rename _ (((rayInjectiveExecutionRaw hMGU Φ B).starAt _).2 (linkEndPos hMGU h j b)) = _
  rw [contractionPort_value]
  unfold linkEndPos
  rw [(contractionPort hMGU h _).rightInv]
  rfl

/-- The free port of a part at an end of a link. -/
noncomputable abbrev linkEndFree (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    {p // FreePort (contractionPart δ (linkEndPart j b)) p} :=
  ⟨linkEndLocal j b, linkEndLocal_free h j b⟩

/-- The free ray at an end of a link is the link's ray there. -/
theorem freeRay_linkEnd (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    ((contractionPart δ (linkEndPart j b)).freeRay (linkEndFree h j b)).value =
      (linkEndRay j b).value :=
  IndexedRay.value_eq_of_position _ (linkEndSource j b)
    (((contractionPart δ (linkEndPart j b)).freeRay_index (linkEndFree h j b)).trans rfl)

/-- The ray of the execution at an end of a link is the link's ray there, with the
part's principal solution substituted, as plain terms, and renamed back by the
variant. -/
theorem linkEnd_value_subst (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    ((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j b)).value =
      Term.rename (contractionVariant hMGU h (linkEndPart j b)).permutation.backward
        (Term.subst (fun x => ((contractionPresentation hMGU h (linkEndPart j b)).solution.substitution
          (linkEndLocal j b).vertex x).toSource (ScopeCode.forFin _)) (linkEndRay j b).value) :=
  (Term.rename_backward_forward (contractionVariant hMGU h (linkEndPart j b)).permutation _).symm.trans
    (congrArg (Term.rename (contractionVariant hMGU h (linkEndPart j b)).permutation.backward)
      ((linkEnd_value hMGU h j b).trans
        (((contractionPresentation hMGU h (linkEndPart j b)).output_toSource_freeRay
          (linkEndFree h j b)).trans (congrArg (Term.subst _) (freeRay_linkEnd h j b)))))

/-- **One solution at every link**: a solution of `δ`, moved to a part, factors
through the part's principal solution
(`ScopedEquation.PrincipalFamilySolution.factor_substAcross`); the factors, read
through the variants of the stars of the execution, unify the underlying rays of
the execution at the two ends of every link. -/
theorem exists_linkSolution :
    ∃ τ : Fin ((presentedDiagramOver δ).partCount B) → Nat →
        ScopedTerm σ (Fin ((presentedDiagramOver δ).partCount B)),
      ∀ j : Fin ((presentedDiagramOver δ).links B).length,
        ScopedTerm.subst τ (ScopedTerm.fromTerm (linkEndPart j true) (Term.underlying
            ((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j true)).value)) =
          ScopedTerm.subst τ (ScopedTerm.fromTerm (linkEndPart j false) (Term.underlying
            ((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j false)).value)) := by
  obtain ⟨θ, hθ⟩ := h.correct
  have hm : 0 < (presentedDiagramOver δ).partCount B :=
    ((presentedDiagramOver δ).decompositionData_skeleton_connected
      (fun _ _ hb => Or.inr hb)).1
  let κ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin ((presentedDiagramOver δ).partCount B)) :=
    fun _ y => .var ⟨0, hm⟩ y
  let ζ : (k : Fin ((presentedDiagramOver δ).partCount B)) →
      Fin ((presentedDiagramOver δ).partVertices B k).length → Nat →
        ScopedTerm σ (Fin ((presentedDiagramOver δ).partCount B)) :=
    fun k a x => ScopedTerm.substAcross κ (θ ((presentedDiagramOver δ).partVertex B k a) x)
  have hk : ∀ k : Fin ((presentedDiagramOver δ).partCount B),
      0 < ((presentedDiagramOver δ).partVertices B k).length :=
    fun k => List.length_pos_iff.mpr (FiniteMultigraph.componentVertices_ne_nil k)
  -- `ζ k` solves part `k`'s equations.
  have hζ : ∀ k (f : Fin ((presentedDiagramOver δ).partEdges B k).length),
      ScopedTerm.substAcross (ζ k) ((contractionPart δ k).underlyingEquation f).lhs =
        ScopedTerm.substAcross (ζ k) ((contractionPart δ k).underlyingEquation f).rhs := by
    intro k f
    let e := (presentedDiagramOver δ).partEdgeAt B k f
    let L := Term.underlying (δ.presentation.map.edge e).left.value
    let R := Term.underlying (δ.presentation.map.edge e).right.value
    exact ((ScopedTerm.substAcross_fromTerm_of_eq (ζ k) _ θ _ κ (fun _ => rfl) L).trans
      (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v L)))
        ((presentedDiagramOver δ).partVertex_source k f))).trans
      ((congrArg (ScopedTerm.substAcross κ) (hθ e)).trans
        ((ScopedTerm.substAcross_fromTerm_of_eq (ζ k) _ θ _ κ (fun _ => rfl) R).trans
          (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm v R)))
            ((presentedDiagramOver δ).partVertex_target k f))).symm)
  -- It factors through the part's principal solution.
  let u : (k : Fin ((presentedDiagramOver δ).partCount B)) →
      ScopedEquation.PrincipalFamilySolution (fun f => (contractionPart δ k).underlyingEquation f) :=
    fun k => { substitution := (contractionPresentation hMGU h k).solution.substitution
               solves := (contractionPresentation hMGU h k).solution.solves
               principal := (contractionPresentation hMGU h k).solution.principal }
  have hfactor : ∀ k, ∃ ρ : Fin ((presentedDiagramOver δ).partVertices B k).length → Nat →
      ScopedTerm σ (Fin ((presentedDiagramOver δ).partCount B)),
      ∀ v x, ζ k v x = ScopedTerm.substAcross ρ ((u k).substitution v x) :=
    fun k => (u k).factor_substAcross ⟨0, hk k⟩ (ζ k) (hζ k)
  let ρ := fun k => Classical.choose (hfactor k)
  have hρ : ∀ k v x, ζ k v x = ScopedTerm.substAcross (ρ k) ((u k).substitution v x) :=
    fun k => Classical.choose_spec (hfactor k)
  -- The contraction's solution: the factors, read through the variants.
  let τ : Fin ((presentedDiagramOver δ).partCount B) → Nat →
      ScopedTerm σ (Fin ((presentedDiagramOver δ).partCount B)) := fun k z =>
    ρ k (ScopeCode.forFinDecode _ (hk k) ((contractionVariant hMGU h k).permutation.forward z)).1
      (ScopeCode.forFinDecode _ (hk k) ((contractionVariant hMGU h k).permutation.forward z)).2
  have hτ : ∀ k (a : Fin ((presentedDiagramOver δ).partVertices B k).length) (y : Nat),
      τ k ((contractionVariant hMGU h k).permutation.backward
        ((ScopeCode.forFin _).encode a y)) = ρ k a y := by
    intro k a y
    show ρ k (ScopeCode.forFinDecode _ (hk k) ((contractionVariant hMGU h k).permutation.forward
        ((contractionVariant hMGU h k).permutation.backward ((ScopeCode.forFin _).encode a y)))).1
      (ScopeCode.forFinDecode _ (hk k) ((contractionVariant hMGU h k).permutation.forward
        ((contractionVariant hMGU h k).permutation.backward ((ScopeCode.forFin _).encode a y)))).2 = _
    rw [(contractionVariant hMGU h k).permutation.rightInv, ScopeCode.forFinDecode_encode]
  -- Each side of the contraction's equation at a link is that of the diagram's.
  have side : ∀ (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool),
      ScopedTerm.subst τ (ScopedTerm.fromTerm (linkEndPart j b) (Term.underlying
        ((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j b)).value)) =
      ScopedTerm.substAcross κ (ScopedTerm.subst θ (ScopedTerm.fromTerm (linkEndVertex j b)
        (Term.underlying (linkEndRay j b).value))) := by
    intro j b
    let k := linkEndPart j b
    let P := contractionPresentation hMGU h k
    let π := (contractionVariant hMGU h k).permutation
    let a := (linkEndLocal j b).vertex
    have hray : ((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j b)).value =
        Term.rename π.backward ((ScopedTerm.subst P.solution.substitution
          (ScopedTerm.fromTerm a (linkEndRay j b).value)).toSource (ScopeCode.forFin _)) := by
      rw [← Term.rename_backward_forward π
        ((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j b)).value,
        linkEnd_value hMGU h j b]
      congr 2
      exact congrArg (fun r => ScopedTerm.subst P.solution.substitution (ScopedTerm.fromTerm a r))
        (freeRay_linkEnd h j b)
    let r := (linkEndRay j b).value
    let c := ScopeCode.forFin P.diagram.diagram.presentation.graph.vertexCount
    let U := ScopedTerm.subst P.solution.substitution (ScopedTerm.fromTerm a (Term.underlying r))
    have hund : Term.underlying
        ((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j b)).value =
        Term.rename π.backward (U.toSource c) :=
      (congrArg Term.underlying hray).trans ((Term.underlying_rename π.backward _).trans
        (congrArg (Term.rename π.backward) ((ScopedTerm.toSource_underlying c _).trans
          (congrArg (ScopedTerm.toSource c)
            ((ScopedTerm.underlying_subst_plain _ P.solution.plain_substitution _).trans
              (congrArg (ScopedTerm.subst P.solution.substitution)
                (ScopedTerm.fromTerm_underlying a r).symm))))))
    have hfun : (fun b' y => τ k (π.backward (c.encode b' y))) = ρ k := by
      funext b' y
      exact hτ k b' y
    have hfun' : (fun v x => ScopedTerm.substAcross (ρ k) (P.solution.substitution v x)) = ζ k := by
      funext v x
      exact (hρ k v x).symm
    exact (congrArg (fun T => ScopedTerm.subst τ (ScopedTerm.fromTerm k T)) hund).trans
      ((ScopedTerm.subst_fromTerm_rename_toSource τ k π.backward c U).trans
        ((congrArg (fun F => ScopedTerm.substAcross F U) hfun).trans
          ((ScopedTerm.substAcross_comp _ _ _).trans
            ((congrArg (fun F => ScopedTerm.substAcross F (ScopedTerm.fromTerm a (Term.underlying r)))
              hfun').trans
              ((ScopedTerm.substAcross_fromTerm_of_eq (ζ k) a θ
                ((presentedDiagramOver δ).partVertex B k a) κ (fun _ => rfl) _).trans
                (congrArg (fun v => ScopedTerm.substAcross κ (ScopedTerm.subst θ
                  (ScopedTerm.fromTerm v (Term.underlying r))))
                  ((presentedDiagramOver δ).partVertex_localVertex _)))))))
  exact ⟨τ, fun j => (side j true).trans ((congrArg (ScopedTerm.substAcross κ)
    (hθ ((presentedDiagramOver δ).linkAt B j))).trans (side j false).symm)⟩

/-- **The rays of the execution at the two ends of a link are dual**: they are
plain instances of the link's rays, renamed (`linkEnd_value_subst`), which are a
colour of `A` and its opposite applied to plain arguments
(`ObjectiveRay.dual_prefix`), and one solution unifies their underlying terms
(`exists_linkSolution`, `dual_prefix_of_erased_instances`). Separation (H1) is
not needed. -/
theorem contractionEdge_dual (j : Fin ((presentedDiagramOver δ).links B).length) :
    Dual (fun p f => A p f ∨ B p f)
      ((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j true)).value
      ((rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j false)).value := by
  obtain ⟨τ, hτ⟩ := exists_linkSolution hMGU h
  obtain ⟨pol, f, hf, u, v, hu, hv, hpu, hpv, hp, hn⟩ :=
    ObjectiveRay.dual_prefix (h.objective _) (h.objective _) (linkEnd_dualA h j)
  have hlink := congrArg (ScopedTerm.toSource (ScopeCode.forFin _)) (hτ j)
  rw [SourceDualDescent.toSource_subst_fromTerm, SourceDualDescent.toSource_subst_fromTerm,
    linkEnd_value_subst hMGU h j true, linkEnd_value_subst hMGU h j false, hu, hv] at hlink
  rw [linkEnd_value_subst hMGU h j true, linkEnd_value_subst hMGU h j false, hu, hv]
  refine dual_prefix_of_erased_instances (fun p f => A p f ∨ B p f) pol f hf _ _ ?_ ?_
    (Or.inl hp) (Or.inl hn) _ _ hlink
  · exact fun i => ((hpu i).subst_closed _ fun x =>
      (contractionPresentation hMGU h (linkEndPart j true)).output_plain _ x).rename _
  · exact fun i => ((hpv i).subst_closed _ fun x =>
      (contractionPresentation hMGU h (linkEndPart j false)).output_plain _ x).rename _

/-- The edge of the contraction at a link. -/
noncomputable def contractionEdge (j : Fin ((presentedDiagramOver δ).links B).length) :
    DependencyEdge (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f) where
  source := (contractionOcc hMGU h (linkEndPart j true)).val
  target := (contractionOcc hMGU h (linkEndPart j false)).val
  left := (rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j true)
  right := (rayInjectiveExecutionRaw hMGU Φ B).rayAt _ (linkEndPos hMGU h j false)
  dual := contractionEdge_dual hMGU h j

/-- The skeleton of the decomposition: one vertex per part, one edge per link. -/
noncomputable abbrev contractionGraph : FiniteMultigraph :=
  ((presentedDiagramOver δ).decompositionData B fun _ _ hb => Or.inr hb).skeleton

/-- **The contraction's map into the execution**: each part to its class's
occurrence, each link to its edge. -/
noncomputable def contractionHomomorphism :
    GraphHomomorphism (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f)
      (contractionGraph (δ := δ)) where
  vertex k := (contractionOcc hMGU h k).val
  vertexDefined k := (contractionOcc hMGU h k).property
  edge j := contractionEdge hMGU h j
  preservesSource _ := rfl
  preservesTarget _ := rfl

/-- The contraction's presentation. -/
noncomputable def contractionDiagramPresentation :
    DiagramPresentation (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f) :=
  ⟨contractionGraph (δ := δ), contractionHomomorphism hMGU h⟩

theorem contraction_port (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    cond b ((contractionDiagramPresentation hMGU h).leftPort j)
        ((contractionDiagramPresentation hMGU h).rightPort j) =
      ⟨linkEndPart j b, (linkEndPos hMGU h j b).val⟩ := by
  cases b <;> rfl

/-- The port of the diagram at a position of the star at a part's occurrence. -/
noncomputable def positionOrigin (k : Fin ((presentedDiagramOver δ).partCount B))
    (z : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).1) :
    RayPort δ.presentation.graph :=
  (presentedDiagramOver δ).liftPort B k ((contractionPort hMGU h k).forward z).val

open Classical in
/-- The port of the diagram a port of the contraction comes from. -/
noncomputable def portOrigin (k : Fin ((presentedDiagramOver δ).partCount B)) (z : Nat) :
    RayPort δ.presentation.graph :=
  if hz : z < ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).1 then
    positionOrigin hMGU h k ⟨z, hz⟩
  else ⟨(presentedDiagramOver δ).partVertex B k ⟨0, List.length_pos_iff.mpr
    (FiniteMultigraph.componentVertices_ne_nil k)⟩, z⟩

theorem portOrigin_linkEnd (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool) :
    portOrigin hMGU h (linkEndPart j b) (linkEndPos hMGU h j b).val =
      cond b (δ.presentation.leftPort ((presentedDiagramOver δ).linkAt B j))
        (δ.presentation.rightPort ((presentedDiagramOver δ).linkAt B j)) := by
  unfold portOrigin
  rw [dite_eq_left (linkEndPos hMGU h j b).isLt]
  show (presentedDiagramOver δ).liftPort B _
      ((contractionPort hMGU h _).forward (linkEndPos hMGU h j b)).val = _
  unfold linkEndPos
  rw [(contractionPort hMGU h _).rightInv]
  exact liftPort_linkEndLocal j b

/-- **No two ends of links of the contraction are at one port**, as the diagram is
ray-injective. -/
theorem contraction_ends_distinct (j : Fin ((presentedDiagramOver δ).links B).length) (b : Bool)
    (j' : Fin ((presentedDiagramOver δ).links B).length) (b' : Bool)
    (heq : cond b ((contractionDiagramPresentation hMGU h).leftPort j)
        ((contractionDiagramPresentation hMGU h).rightPort j) =
      cond b' ((contractionDiagramPresentation hMGU h).leftPort j')
        ((contractionDiagramPresentation hMGU h).rightPort j')) :
    j = j' ∧ b = b' := by
  rw [contraction_port, contraction_port] at heq
  have ho := congrArg (fun q : RayPort (contractionGraph (δ := δ)) =>
    portOrigin hMGU h q.vertex q.position) heq
  simp only at ho
  rw [portOrigin_linkEnd, portOrigin_linkEnd] at ho
  have hj : (presentedDiagramOver δ).linkAt B j = (presentedDiagramOver δ).linkAt B j' :=
    h.rayInjective _ _ _ (linkAt_usedBy j b) (ho ▸ linkAt_usedBy j' b')
  have hj' := (presentedDiagramOver δ).linkAt_injective hj
  subst hj'
  refine ⟨rfl, ?_⟩
  cases b <;> cases b'
  · rfl
  · exact absurd ho.symm (δ.rayLinksSimple.1 _)
  · exact absurd ho (δ.rayLinksSimple.1 _)
  · rfl

/-- **The contraction's ray links are simple**: no two ends of links share a port. -/
theorem contraction_simple : SimpleRayLinks (contractionDiagramPresentation hMGU h) := by
  constructor
  · intro j hj
    exact absurd (contraction_ends_distinct hMGU h j true j false hj).2 (by decide)
  · intro j j' hne hlink
    rcases hlink with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne (contraction_ends_distinct hMGU h j true j' true h1).1
    · exact hne (contraction_ends_distinct hMGU h j true j' false h1).1

/-- **The contraction**, presented on the raw execution for `B`: one vertex per
part, at its class's occurrence, and one edge per link, between the ends' free
ports. -/
noncomputable def contraction :
    PresentedDiagram (rayInjectiveExecutionRaw hMGU Φ B) (fun p f => A p f ∨ B p f) where
  presentation := contractionDiagramPresentation hMGU h
  connected := (presentedDiagramOver δ).decompositionData_skeleton_connected _
  rayLinksSimple := contraction_simple hMGU h

/-- **The contraction is ray-injective.** -/
theorem contraction_rayInjective :
    DiagramRayInjective (presentedDiagramOver (contraction hMGU h)) := by
  intro p e f he hf
  have key : ∀ e' : Fin ((presentedDiagramOver δ).links B).length,
      PortUsedBy (presentedDiagramOver (contraction hMGU h)) p e' →
        ∃ b, cond b ((contractionDiagramPresentation hMGU h).leftPort e')
          ((contractionDiagramPresentation hMGU h).rightPort e') = p := by
    intro e' he'
    rcases he' with he' | he'
    · exact ⟨true, he'⟩
    · exact ⟨false, he'⟩
  obtain ⟨b, hb⟩ := key e he
  obtain ⟨b', hb'⟩ := key f hf
  exact (contraction_ends_distinct hMGU h e b f b' (hb.trans hb'.symm)).1

/-! ### Correctness -/

/-- **If the diagram is correct, so is its contraction**: the substitution of
`exists_linkSolution` solves the contraction's equations, one at each link. -/
theorem contraction_correct : (presentedDiagramOver (contraction hMGU h)).correct2022 := by
  obtain ⟨τ, hτ⟩ := exists_linkSolution hMGU h
  exact ⟨τ, hτ⟩

/-! ### Saturation -/

/-- **`portOrigin` tells the ports of the contraction apart**: positions of the
stars of the execution go to distinct ports of the diagram. -/
theorem portOrigin_injective {k k' : Fin ((presentedDiagramOver δ).partCount B)} {z z' : Nat}
    (hz : z < ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).1)
    (hz' : z' < ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k')).1)
    (heq : portOrigin hMGU h k z = portOrigin hMGU h k' z') : k = k' ∧ z = z' := by
  unfold portOrigin at heq
  rw [dite_eq_left hz, dite_eq_left hz'] at heq
  have hk : k = k' := by
    have hv := congrArg (fun P : RayPort δ.presentation.graph =>
      (presentedDiagramOver δ).partOf B P.vertex) heq
    exact ((presentedDiagramOver δ).partOf_partVertex k _).symm.trans
      (hv.trans ((presentedDiagramOver δ).partOf_partVertex k' _))
  subst hk
  have hq := (presentedDiagramOver δ).liftPort_injective k heq
  have hq' := (contractionPort hMGU h k).forward_injective (Subtype.ext hq)
  exact ⟨rfl, congrArg Fin.val hq'⟩

/-- A ray of the execution at a port of the contraction, linked to some ray of the
execution, contradicts the diagram's saturation, if no link ends there: the free
ray of the part it actualises is linked, in `Φ`, to the ray the other one
actualises. -/
private theorem contraction_not_linkable (k : Fin ((presentedDiagramOver δ).partCount B))
    (z : Nat) (hnotinc : ¬ PortIncident (presentedDiagramOver (contraction hMGU h)) ⟨k, z⟩)
    (near : IndexedRay (rayInjectiveExecutionRaw hMGU Φ B) (contractionOcc hMGU h k).val)
    (hnear : near.index.val = z) {j₂ : Nat}
    (far : IndexedRay (rayInjectiveExecutionRaw hMGU Φ B) j₂) (out : Bool)
    (hdual : cond out (Dual (fun p f => A p f ∨ B p f) near.value far.value)
      (Dual (fun p f => A p f ∨ B p f) far.value near.value)) : False := by
  let S : Bool → Nat → Prop := fun p f => A p f ∨ B p f
  let zz : Fin ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).1 :=
    near.position
  have hzz : zz.val = z := hnear
  let fp := (contractionPort hMGU h k).forward zz
  let P := contractionPresentation hMGU h k
  let π := (contractionVariant hMGU h k).permutation
  have hnearval : Term.rename π.forward near.value =
      Term.subst (fun x => (P.solution.substitution fp.val.vertex x).toSource
        (ScopeCode.forFin _)) ((contractionPart δ k).freeRay fp).value := by
    rw [IndexedRay.value_eq near]
    exact (contractionPort_value hMGU h k zz).trans (P.output_toSource_freeRay fp)
  -- The far ray, actualised from a free ray of some class, carried into `Φ`.
  obtain ⟨_, P₂, p₂, r₂, _, ρ₂, μ₂, hμ₂, h₂⟩ := rayInjectiveExecutionRaw_ray hMGU far
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming P₂.diagram.raw Φ).mp P₂.diagram.identifies
  let j₂' := P₂.diagram.diagram.presentation.map.vertex p₂.val.vertex
  let far' : IndexedRay Φ j₂' :=
    { count := r₂.count
      star := renameStar (ρ j₂').forward r₂.star
      found := (congrFun hρ j₂').symm.trans (r₂.rename P₂.diagram.raw ρ).found
      index := r₂.index }
  have hμ : ∀ x, PlainTerm ((P.solution.substitution fp.val.vertex x).toSource (ScopeCode.forFin _)) :=
    fun x => P.output_plain _ x
  -- The diagram's port, free since no link of the contraction ends here.
  let Pt := (presentedDiagramOver δ).liftPort B k fp.val
  have hnopart := (((presentedDiagramOver δ).decompositionPart_freePort_iff k fp.val).mp
    fp.property).2
  have hzlt : z < ((rayInjectiveExecutionRaw hMGU Φ B).starAt (contractionOcc hMGU h k)).1 :=
    hzz ▸ zz.isLt
  have horigin : portOrigin hMGU h k z = Pt := by
    unfold portOrigin
    rw [dite_eq_left hzlt]
    show (presentedDiagramOver δ).liftPort B k ((contractionPort hMGU h k).forward ⟨z, hzlt⟩).val = _
    rw [show (⟨z, hzlt⟩ : Fin _) = zz from Fin.ext hzz.symm]
  have hfree : FreePort (presentedDiagramOver δ) Pt := by
    refine ⟨portAvailable_of_ray _ Pt ((contractionPart δ k).freeRay fp)
      ((contractionPart δ k).freeRay_index fp), ?_⟩
    rintro ⟨e', he'⟩
    have hlinkE := hnopart e' he'
    have hmem : e' ∈ (presentedDiagramOver δ).links B := DiagramOver.mem_links.mpr hlinkE
    let j' := ((presentedDiagramOver δ).linkNumbering B).backward ⟨e', hmem⟩
    have hj' : (presentedDiagramOver δ).linkAt B j' = e' :=
      (presentedDiagramOver δ).linkAt_backward e' hmem
    have hend : ∃ b', cond b' (δ.presentation.leftPort ((presentedDiagramOver δ).linkAt B j'))
        (δ.presentation.rightPort ((presentedDiagramOver δ).linkAt B j')) = Pt := by
      rw [hj']
      rcases he' with he' | he'
      · exact ⟨true, he'⟩
      · exact ⟨false, he'⟩
    obtain ⟨b', hb'⟩ := hend
    have ho := (portOrigin_linkEnd hMGU h j' b').trans (hb'.trans horigin.symm)
    obtain ⟨hk', hz'⟩ := portOrigin_injective hMGU h (linkEndPos hMGU h j' b').isLt hzlt ho
    apply hnotinc
    refine ⟨j', ?_⟩
    have hport := contraction_port hMGU h j' b'
    cases b'
    · exact Or.inr (hport.trans (RayPort.ext hk' hz'))
    · exact Or.inl (hport.trans (RayPort.ext hk' hz'))
  -- The free ray there is linked to the far ray, in `Φ`.
  apply (rayInjectiveSaturated_iff_freePort_not_linkable _ h.rayInjective).mp h.saturated Pt hfree
  cases out with
  | true =>
      have hd1 := dual_rename S _ _ π ρ₂ hdual
      rw [hnearval, h₂] at hd1
      have hsource := SourceDualDescent.dual_of_subst S _ _ _ _
        (HasSelectedColour.of_subst_plain hμ hd1.1) (HasSelectedColour.of_subst_plain hμ₂ hd1.2.1) hd1
      have hd2 := dual_rename S _ _ VariablePermutation.identity (ρ j₂') hsource
      rw [show VariablePermutation.identity.forward = id from rfl, Term.rename_id] at hd2
      exact ⟨true,
        { source := δ.presentation.map.vertex Pt.vertex, target := j₂',
          left := (contractionPart δ k).freeRay fp, right := far', dual := hd2 },
        rfl, (contractionPart δ k).freeRay_index fp⟩
  | false =>
      have hd1 := dual_rename S _ _ ρ₂ π hdual
      rw [hnearval, h₂] at hd1
      have hsource := SourceDualDescent.dual_of_subst S _ _ _ _
        (HasSelectedColour.of_subst_plain hμ₂ hd1.1) (HasSelectedColour.of_subst_plain hμ hd1.2.1) hd1
      have hd2 := dual_rename S _ _ (ρ j₂') VariablePermutation.identity hsource
      rw [show VariablePermutation.identity.forward = id from rfl, Term.rename_id] at hd2
      exact ⟨false,
        { source := j₂', target := δ.presentation.map.vertex Pt.vertex,
          left := far', right := (contractionPart δ k).freeRay fp, dual := hd2 },
        rfl, (contractionPart δ k).freeRay_index fp⟩

/-- **If the diagram is saturated, so is its contraction**: no free port of the
contraction can be linked (`rayInjectiveSaturated_of_not_linkable`), since a link
there would give one at a free port of the diagram, through the free ray of the
part it actualises (#176's descent). Neither H1 nor H2 is needed. -/
theorem contraction_saturated :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (contraction hMGU h)),
      contraction_rayInjective hMGU h⟩ :
        RayInjectiveDiagram _ (fun p f => A p f ∨ B p f)) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨k, z⟩ hnotinc ⟨out, e, he, hpos⟩
  cases out with
  | true =>
      exact contraction_not_linkable hMGU h k z hnotinc (e.left.atIndex he) hpos e.right true e.dual
  | false =>
      exact contraction_not_linkable hMGU h k z hnotinc (e.right.atIndex he) hpos e.left false e.dual

end Contraction

end TranscendentalSyntax.SourceStellar
