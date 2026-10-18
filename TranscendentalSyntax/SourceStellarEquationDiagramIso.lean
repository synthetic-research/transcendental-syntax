import TranscendentalSyntax.SourceStellarEquationPortIdentity

/-!
# Source diagram equations under isomorphism

The two raw constellations of an isomorphism may differ by
independent bijective alpha-renamings. A selected ray is determined
by its raw constellation index and ray position; that fact, combined
with the explicit raw renaming, must be proved at the term level
before transporting any equation solutions.
-/

namespace TranscendentalSyntax.SourceStellar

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

end TranscendentalSyntax.SourceStellar
