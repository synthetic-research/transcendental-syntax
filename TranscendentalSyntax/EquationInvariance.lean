import TranscendentalSyntax.EquationTransport
import TranscendentalSyntax.Correctness

/-!
# Invariance of underlying equations under diagram isomorphism

The two raw constellations of an isomorphism may differ by
independent bijective alpha-renamings. A selected ray is determined
by its raw constellation index and ray position; that fact, combined
with the explicit raw renaming, must be proved at the term level
before transporting any equation solutions.
-/

namespace TranscendentalSyntax.SourceStellar


/-- Raw-star membership is proof-irrelevant: if two indexed rays
reference the same source star and ray position, they denote the
same term. Not an equality of dependency-edge identities. -/
theorem IndexedRay.value_eq_of_position
    {σ : Signature} {Φ : RawConstellation σ} {i : Nat}
    (r s : IndexedRay Φ i)
    (hpos : r.index.val = s.index.val) :
    r.value = s.value := by
  cases r with
  | mk n star hr j =>
      cases s with
      | mk m other hs k =>
          have hstar : (⟨n, star⟩ : RawStar σ) =
              ⟨m, other⟩ :=
            Option.some.inj (hr.symm.trans hs)
          cases hstar
          have hj : j = k := Fin.ext hpos
          cases hj
          rfl


/-- A selected ray in two alpha-related raw constellations has
the expected renamed value when its source index and position
agree. This uses the *actual* indexed source rays, not a postulate
about chosen graph equations. -/
theorem IndexedRay.value_eq_renamed
    {σ : Signature}
    {Φ Θ : RawConstellation σ}
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ Φ = Θ)
    {i : Nat}
    (r : IndexedRay Φ i)
    (s : IndexedRay Θ i)
    (hpos : r.index.val = s.index.val) :
    Term.rename (ρ i).forward r.value = s.value := by
  subst Θ
  have h := IndexedRay.value_eq_of_position
    (r.rename Φ ρ) s hpos
  simpa only [IndexedRay.rename_value] using h

/-- The preceding ray identity also survives erasure of all
polarity/colour annotations, which is the operation used by P(delta). -/
theorem IndexedRay.underlying_eq_renamed
    {σ : Signature}
    {Φ Θ : RawConstellation σ}
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ Φ = Θ)
    {i : Nat}
    (r : IndexedRay Φ i)
    (s : IndexedRay Θ i)
    (hpos : r.index.val = s.index.val) :
    Term.rename (ρ i).forward (Term.underlying r.value) =
      Term.underlying s.value := by
  rw [← Term.underlying_rename]
  exact congrArg Term.underlying
    (IndexedRay.value_eq_renamed ρ hraw r s hpos)


/-- A ray term transported across both a raw-star alpha renaming and
a graph-vertex reindexing becomes the source ray at the corresponding
target vertex. This keeps vertex-local variable scopes distinct. -/
theorem ScopedTerm.transport_selectedRay
    {σ : Signature} {Φ Θ : RawConstellation σ}
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ Φ = Θ)
    {V W : Type} (f : V → W)
    (ν : V → VariablePermutation)
    (v : V) (w : W) (hv : f v = w)
    {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Θ j)
    (hi : i = j) (hν : ν v = ρ i)
    (hpos : r.index.val = s.index.val) :
    ScopedTerm.mapScope f
        (ScopedTerm.renameLocal ν
          (ScopedTerm.fromTerm v (Term.underlying r.value))) =
      ScopedTerm.fromTerm w (Term.underlying s.value) := by
  subst j
  rw [ScopedTerm.renameLocal_fromTerm,
    ScopedTerm.mapScope_fromTerm, hv, hν]
  exact congrArg (ScopedTerm.fromTerm w)
    (IndexedRay.underlying_eq_renamed ρ hraw r s hpos)


/-- The source and target choices of any *matching ray port*
give the same scoped underlying term, after both independent
alpha-renaming of raw stars and reindexing diagram vertices.
Unlike an equality axiom on diagram edges, the equality of terms
is proved from raw-star membership and port-position identity. -/
theorem DiagramOverIso.scopedRayTerm
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    {v : Fin δ.diagram.presentation.graph.vertexCount}
    {w : Fin ε.diagram.presentation.graph.vertexCount}
    {i j : Nat}
    (r : IndexedRay δ.raw i)
    (s : IndexedRay ε.raw j)
    (hi : i = δ.diagram.presentation.map.vertex v)
    (hj : j = ε.diagram.presentation.map.vertex w)
    (hp : mapRayPort h.vertex ⟨v, r.index.val⟩ =
      ⟨w, s.index.val⟩) :
    ScopedTerm.mapScope h.vertex.forward
      (ScopedTerm.renameLocal
        (fun t => ρ (δ.diagram.presentation.map.vertex t))
        (ScopedTerm.fromTerm v (Term.underlying r.value))) =
    ScopedTerm.fromTerm w (Term.underlying s.value) := by
  have hv : h.vertex.forward v = w :=
    congrArg RayPort.vertex hp
  have hpos : r.index.val = s.index.val :=
    congrArg RayPort.position hp
  have hidx : i = j := by
    calc
      i = δ.diagram.presentation.map.vertex v := hi
      _ = ε.diagram.presentation.map.vertex (h.vertex.forward v) :=
        h.starLabel v
      _ = ε.diagram.presentation.map.vertex w := congrArg _ hv
      _ = j := hj.symm
  exact ScopedTerm.transport_selectedRay ρ hraw
    h.vertex.forward
    (fun t => ρ (δ.diagram.presentation.map.vertex t))
    v w hv r s hidx (by simp [hi]) hpos


/-- Every actual equation of a diagram is carried to the corresponding
target edge's actual equation, up to reversal of its two sides.
This proves orientation compatibility using precisely the port-label
isomorphism, without imposing equation equality as an extra field on
\`DiagramOverIso\`. -/
theorem DiagramOverIso.equation_correspondence
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    let q := ScopedEquation.mapScope h.vertex.forward
      (ScopedEquation.renameLocal
        (fun v => ρ (δ.diagram.presentation.map.vertex v))
        (δ.underlyingEquation e))
    let p := ε.underlyingEquation (h.edge.forward e)
    q = p ∨ q = ⟨p.rhs, p.lhs⟩ := by
  let e' := h.edge.forward e
  let ν := fun v => ρ (δ.diagram.presentation.map.vertex v)
  let q := ScopedEquation.mapScope h.vertex.forward
    (ScopedEquation.renameLocal ν (δ.underlyingEquation e))
  let p := ε.underlyingEquation e'
  change q = p ∨ q = ⟨p.rhs, p.lhs⟩
  rcases h.rayLink e with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · left
    apply ScopedEquation.ext
    · have hleft := h.scopedRayTerm ρ hraw
        (δ.diagram.presentation.map.edge e).left
        (ε.diagram.presentation.map.edge e').left
        (δ.diagram.presentation.map.preservesSource e)
        (ε.diagram.presentation.map.preservesSource e') hl
      simpa [q, p, ν, ScopedEquation.mapScope,
        ScopedEquation.renameLocal, DiagramOver.underlyingEquation]
        using hleft
    · have hright := h.scopedRayTerm ρ hraw
        (δ.diagram.presentation.map.edge e).right
        (ε.diagram.presentation.map.edge e').right
        (δ.diagram.presentation.map.preservesTarget e)
        (ε.diagram.presentation.map.preservesTarget e') hr
      simpa [q, p, ν, ScopedEquation.mapScope,
        ScopedEquation.renameLocal, DiagramOver.underlyingEquation]
        using hright
  · right
    apply ScopedEquation.ext
    · have hleft := h.scopedRayTerm ρ hraw
        (δ.diagram.presentation.map.edge e).left
        (ε.diagram.presentation.map.edge e').right
        (δ.diagram.presentation.map.preservesSource e)
        (ε.diagram.presentation.map.preservesTarget e') hl
      simpa [q, p, ν, ScopedEquation.mapScope,
        ScopedEquation.renameLocal, DiagramOver.underlyingEquation]
        using hleft
    · have hright := h.scopedRayTerm ρ hraw
        (δ.diagram.presentation.map.edge e).right
        (ε.diagram.presentation.map.edge e').left
        (δ.diagram.presentation.map.preservesTarget e)
        (ε.diagram.presentation.map.preservesSource e') hr
      simpa [q, p, ν, ScopedEquation.mapScope,
        ScopedEquation.renameLocal, DiagramOver.underlyingEquation]
        using hright


/-- A system of unoriented equations is solvable independently of
which endpoint is written first on each edge. The proof does not
discard edge identities, nor assume there is any canonical orientation. -/
theorem ScopedEquation.familySolvable_pointwise_swap_iff
    {σ : Signature} {ι η : Type}
    (P Q : η → ScopedEquation σ ι)
    (h : ∀ e, P e = Q e ∨
      P e = ⟨(Q e).rhs, (Q e).lhs⟩) :
    ScopedEquation.FamilySolvable P ↔
      ScopedEquation.FamilySolvable Q := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    intro e
    rcases h e with hs | hs
    · simpa [hs] using hθ e
    · have he := hθ e
      rw [hs] at he
      change ScopedTerm.subst θ (Q e).rhs =
        ScopedTerm.subst θ (Q e).lhs at he
      exact he.symm
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    intro e
    rcases h e with hs | hs
    · simpa [hs] using hθ e
    · rw [hs]
      change ScopedTerm.subst θ (Q e).rhs =
        ScopedTerm.subst θ (Q e).lhs
      exact (hθ e).symm


/-- The actual 2022/2020 underlying-equation solvability judgment
respects the complete combined diagram isomorphism: different raw
alpha representatives, different graph vertex and edge indices,
and independently reversed undirected edges.

No executable unifier and no representative-choice function is used. -/
theorem DiagramOverIso.equationsSolvable_iff
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε) :
    δ.equationsSolvable ↔ ε.equationsSolvable := by
  obtain ⟨ρ, hraw⟩ := diagramOver_raw_renaming δ ε
  let ν : Fin δ.diagram.presentation.graph.vertexCount →
      VariablePermutation :=
    fun v => ρ (δ.diagram.presentation.map.vertex v)
  let P := fun e : Fin δ.diagram.presentation.graph.edgeCount =>
    δ.underlyingEquation e
  let Q := fun e : Fin δ.diagram.presentation.graph.edgeCount =>
    ScopedEquation.mapScope h.vertex.forward
      (ScopedEquation.renameLocal ν (P e))
  let R := fun e : Fin δ.diagram.presentation.graph.edgeCount =>
    ε.underlyingEquation (h.edge.forward e)
  have hcor : ∀ e, Q e = R e ∨
      Q e = ⟨(R e).rhs, (R e).lhs⟩ := by
    intro e
    exact h.equation_correspondence ρ hraw e
  have hlocal : ScopedEquation.FamilySolvable Q ↔
      ScopedEquation.FamilySolvable P := by
    exact (ScopedEquation.familySolvable_mapScope_iff h.vertex
      (fun e => ScopedEquation.renameLocal ν (P e))).trans
      (ScopedEquation.familySolvable_renameLocal_iff ν P)
  have hlink : ScopedEquation.FamilySolvable Q ↔
      ScopedEquation.FamilySolvable R :=
    ScopedEquation.familySolvable_pointwise_swap_iff Q R hcor
  have hindex : ScopedEquation.FamilySolvable R ↔
      ε.equationsSolvable := by
    simpa only [R, DiagramOver.equationsSolvable,
      ScopedEquation.FamilySolvable, IndexIso.symm] using
      (ScopedEquation.familySolvable_reindex_iff h.edge.symm
        (fun e => ε.underlyingEquation e))
  change ScopedEquation.FamilySolvable P ↔ ε.equationsSolvable
  exact hlocal.symm.trans (hlink.trans hindex)

/-- Correctness for each source variant is stable under the combined
diagram-isomorphism relation. The 2020 rule additionally transports
the existence of a free ray. -/
theorem DiagramOverIso.correct2022_iff
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε) :
    δ.correct2022 ↔ ε.correct2022 :=
  h.equationsSolvable_iff

theorem DiagramOverIso.correct2020_iff
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIso δ ε) :
    δ.correct2020 ↔ ε.correct2020 := by
  exact and_congr (hasFreePort_iso_iff h) h.equationsSolvable_iff

/-- Correctness finally descends to the *actual* quotient over
labelled undirected diagram isomorphism and alpha-equivalent raw
representatives. In particular, it does not select one raw
presentation or one edge orientation. -/
def SourceDiagram.correct2022
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A) : Prop :=
  Quotient.liftOn d DiagramOver.correct2022
    (by
      intro δ ε h
      obtain ⟨iso⟩ := h
      exact propext iso.correct2022_iff)

def SourceDiagram.correct2020
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A) : Prop :=
  Quotient.liftOn d DiagramOver.correct2020
    (by
      intro δ ε h
      obtain ⟨iso⟩ := h
      exact propext iso.correct2020_iff)

theorem sourceDiagram_correct2022_of
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) :
    (sourceDiagramOf δ).correct2022 = δ.correct2022 := rfl

theorem sourceDiagram_correct2020_of
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) :
    (sourceDiagramOf δ).correct2020 = δ.correct2020 := rfl


/-- The 2020 definition has an additional residual-ray condition,
so correctness under that definition implies 2022 correctness also
at quotient level. The reverse direction is not assumed. -/
theorem SourceDiagram.correct2020_implies_correct2022
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A)
    (h : d.correct2020) :
    d.correct2022 := by
  induction d using Quotient.inductionOn with
  | _ δ =>
      exact TranscendentalSyntax.SourceStellar.correct2020_implies_correct2022 δ h

/-- A closed diagram cannot satisfy the 2020 correctness condition;
this statement is now well-defined on source-diagram classes. -/
theorem SourceDiagram.closed_not_correct2020
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A)
    (hc : d.closed) :
    ¬ d.correct2020 := by
  induction d using Quotient.inductionOn with
  | _ δ =>
      exact TranscendentalSyntax.SourceStellar.closed_not_correct2020 δ hc

end TranscendentalSyntax.SourceStellar
