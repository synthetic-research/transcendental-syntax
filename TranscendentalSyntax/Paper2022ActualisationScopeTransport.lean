import TranscendentalSyntax.Paper2022ActualisationValueBridge

/-!
# Track A2 — scope-sensitive actualisation

An actual 2022 Phi+phi source star carries local Nat names. The newly
fused star already contains the selected unifier's reified old variable
names; unchanged old templates do not. A free-port equivalence alone
therefore does not transport actualised values.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Heterogeneous substitution: move terms from a new diagram's
occurrence-variable type back into the old diagram's type. -/
abbrev ScopedTerm.changeScopes {σ : Signature} {ι κ : Type}
    (τ : ι → Nat → ScopedTerm σ κ) :
    ScopedTerm σ ι → ScopedTerm σ κ :=
  ScopedTerm.substAcross τ

/-- A commutative square for substitutions follows from its variable
instances. This is not a theorem of MGU existence or diagram fusion. -/
theorem ScopedTerm.changeScopes_subst_naturality
    {σ : Signature} {ι κ : Type}
    (τ : ι → Nat → ScopedTerm σ κ)
    (ν : ι → Nat → ScopedTerm σ ι)
    (r : κ → Nat → ScopedTerm σ κ)
    (h : ∀ v x, ScopedTerm.changeScopes τ (ν v x) =
      ScopedTerm.subst r (τ v x))
    (t : ScopedTerm σ ι) :
    ScopedTerm.changeScopes τ (ScopedTerm.subst ν t) =
      ScopedTerm.subst r (ScopedTerm.changeScopes τ t) := by
  induction t with
  | var v x => exact h v x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes τ (ScopedTerm.subst ν (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst r (ScopedTerm.changeScopes τ (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Total inverse for the source's collision-free code for Fin n
when there is at least one original vertex. -/
def ScopedTerm.decodeFiniteCode {σ : Signature}
    (n : Nat) (hn : 0 < n) (k : Nat) : ScopedTerm σ (Fin n) :=
  .var ⟨k % n, Nat.mod_lt k hn⟩ (k / n)

/-- Distinct old occurrence scopes do not collapse when Nat-reified. -/
theorem ScopedTerm.decodeFiniteCode_encoded
    {σ : Signature} (n : Nat) (hn : 0 < n)
    (v : Fin n) (x : Nat) :
    (ScopedTerm.decodeFiniteCode n hn
      ((ScopeCode.forFin n).encode v x) : ScopedTerm σ (Fin n)) =
      .var v x := by
  have hcode :
      (ScopeCode.forFin n).encode
        ⟨((ScopeCode.forFin n).encode v x) % n,
          Nat.mod_lt _ hn⟩
        (((ScopeCode.forFin n).encode v x) / n) =
      (ScopeCode.forFin n).encode v x := by
    change n * ((n * x + v.val) / n) + (n * x + v.val) % n =
      n * x + v.val
    simpa only [Nat.add_comm] using (Nat.mod_add_div (n * x + v.val) n)
  obtain ⟨hv, hx⟩ := (ScopeCode.forFin n).injective hcode
  unfold ScopedTerm.decodeFiniteCode
  change ScopedTerm.var
    ⟨((ScopeCode.forFin n).encode v x) % n, Nat.mod_lt _ hn⟩
    (((ScopeCode.forFin n).encode v x) / n) = .var v x
  rw [hv, hx]

/-- A fully coloured source reification is lossless after restoring
the old occurrence scope. -/
theorem ScopedTerm.changeScopes_from_reified
    {σ : Signature} {ι : Type}
    (n : Nat) (hn : 0 < n) (w : ι)
    (t : ScopedTerm σ (Fin n)) :
    ScopedTerm.changeScopes
      (fun (_ : ι) k => ScopedTerm.decodeFiniteCode n hn k)
      (ScopedTerm.fromTerm w (t.toSource (ScopeCode.forFin n))) = t := by
  induction t with
  | var v x =>
      exact ScopedTerm.decodeFiniteCode_encoded n hn v x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes
          (fun (_ : ι) k => ScopedTerm.decodeFiniteCode n hn k)
          (ScopedTerm.fromTerm w ((args i).toSource (ScopeCode.forFin n)))) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The end-to-end old/new actualisation equality under two *separate*
substantive conditions: actual ray-value transport, and coherence of
the chosen global principal substitutions. These are obligations;
neither is inferred from the port bijection. -/
theorem DiagramOver.actualisation_changeScopes_of_naturality
    {σ : Signature} {Ψ Ω : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) (Δ : DiagramOver Ω A)
    (ports : IndexIso
      {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      {q : RayPort Δ.diagram.presentation.graph // FreePort Δ q})
    (u : δ.PrincipalProblemSolution)
    (ν : Δ.PrincipalProblemSolution)
    (τ : Fin Δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (hraw : ∀ p, ScopedTerm.changeScopes τ
      (Δ.freeRayTerm (ports.forward p)) = δ.freeRayTerm p)
    (hnatural : ∀ v x, ScopedTerm.changeScopes τ (ν.substitution v x) =
      ScopedTerm.subst u.substitution (τ v x))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm.changeScopes τ (ν.actualisation (ports.forward p)) =
      u.actualisation p := by
  change ScopedTerm.changeScopes τ
      (ScopedTerm.subst ν.substitution (Δ.freeRayTerm (ports.forward p))) =
    ScopedTerm.subst u.substitution (δ.freeRayTerm p)
  rw [ScopedTerm.changeScopes_subst_naturality τ
    ν.substitution u.substitution hnatural, hraw p]


/-- The concrete back-transport for the nondeleting 2022 residual.
Fused rays have already been reified using the OLD occurrence code,
whereas untouched raw source stars still carry their own local names.
The latter therefore require the selected-edge MGU in the map. -/
noncomputable def DiagramOver.paper2022ScopeBack
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) := by
  have hn : 0 < δ.diagram.presentation.graph.vertexCount :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
  exact fun w x =>
    match (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.forward w with
    | .inr _ => ScopedTerm.decodeFiniteCode _ hn x
    | .inl old => u.substitution old.val x

/-- At the fused star the chosen Nat encoding decodes to exactly its
old occurrence and local name. Repeated source templates remain distinct. -/
theorem DiagramOver.paper2022ScopeBack_fused_var
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (v : Fin δ.diagram.presentation.graph.vertexCount) (x : Nat) :
    δ.paper2022ScopeBack e₀ u
      ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
        (.inr ()))
      ((ScopeCode.forFin δ.diagram.presentation.graph.vertexCount).encode v x) =
        ScopedTerm.var v x := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  have hw : indices.vertex.forward (indices.vertex.backward (.inr ())) =
      (.inr () : δ.diagram.presentation.graph.ContractedVertices e₀) :=
    indices.vertex.rightInv (.inr ())
  have hn : 0 < δ.diagram.presentation.graph.vertexCount :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
  change (match indices.vertex.forward (indices.vertex.backward (.inr ())) with
    | .inr _ => ScopedTerm.decodeFiniteCode
        δ.diagram.presentation.graph.vertexCount hn
        ((ScopeCode.forFin δ.diagram.presentation.graph.vertexCount).encode v x)
    | .inl old => u.substitution old.val
        ((ScopeCode.forFin δ.diagram.presentation.graph.vertexCount).encode v x)) =
      ScopedTerm.var v x
  rw [hw]
  exact ScopedTerm.decodeFiniteCode_encoded
    δ.diagram.presentation.graph.vertexCount hn v x

/-- At an untouched vertex, the correct back-transport applies the
selected substitution in the old scope; source templates are NOT
replaced by the fused star's pre-substituted terms. -/
theorem DiagramOver.paper2022ScopeBack_untouched_var
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀})
    (x : Nat) :
    δ.paper2022ScopeBack e₀ u
      ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
        (.inl old)) x = u.substitution old.val x := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  have hw : indices.vertex.forward (indices.vertex.backward (.inl old)) =
      (.inl old : δ.diagram.presentation.graph.ContractedVertices e₀) :=
    indices.vertex.rightInv (.inl old)
  change (match indices.vertex.forward (indices.vertex.backward (.inl old)) with
    | .inr _ => ScopedTerm.decodeFiniteCode
        δ.diagram.presentation.graph.vertexCount
        (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (δ.diagram.presentation.graph.source e₀).isLt) x
    | .inl old' => u.substitution old'.val x) =
      u.substitution old.val x
  rw [hw]


/-- A re-scoped source reification is recovered by any map agreeing
with the original occurrence names on the code's image. -/
theorem ScopedTerm.changeScopes_from_reified_of_encoded
    {σ : Signature} {ι : Type}
    (n : Nat) (w : ι)
    (τ : ι → Nat → ScopedTerm σ (Fin n))
    (h : ∀ v x, τ w ((ScopeCode.forFin n).encode v x) =
      ScopedTerm.var v x)
    (t : ScopedTerm σ (Fin n)) :
    ScopedTerm.changeScopes τ
      (ScopedTerm.fromTerm w (t.toSource (ScopeCode.forFin n))) = t := by
  induction t with
  | var v x => exact h v x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes τ
          (ScopedTerm.fromTerm w ((args i).toSource (ScopeCode.forFin n)))) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Fully coloured rays already reified into the fused source star
decode without aliasing their original variable scopes. -/
theorem DiagramOver.paper2022ScopeBack_fused_term
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    let w := (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
      (.inr ())
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.fromTerm w
        (t.toSource (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))) =
      t := by
  exact ScopedTerm.changeScopes_from_reified_of_encoded
    _ _ (δ.paper2022ScopeBack e₀ u)
    (δ.paper2022ScopeBack_fused_var e₀ u) t

/-- A retained source ray is unchanged as raw syntax but must be
instantiated by the selected unifier when compared to the OLD scope. -/
theorem DiagramOver.paper2022ScopeBack_untouched_term
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀})
    (t : Term σ) :
    let w := (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
      (.inl old)
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.fromTerm w t) =
      ScopedTerm.subst u.substitution (ScopedTerm.fromTerm old.val t) := by
  induction t with
  | var x =>
      exact δ.paper2022ScopeBack_untouched_var e₀ u old x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          (ScopedTerm.fromTerm _ (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst u.substitution
            (ScopedTerm.fromTerm old.val (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i


/-- The decisive *unconditional first-stage value square* for the
actual #48 nondeleting source diagram. This transports the real
free-ray value selected by the verified port isomorphism, not an
auxiliary carrier ray, through a concrete backward scope map.

It works at fused and untouched vertices, including repeated source
templates, self-loops and parallel surviving edges. There is NO
residual MGU hypothesis, because this is the selected-unifier stage. -/
theorem DiagramOver.paper2022ScopeBack_actualFreeRay
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (Δ.freeRayTerm q) =
      ScopedTerm.subst u.substitution (δ.freeRayTerm p) := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  have hqdecode : δ.canonicalPortDecode e₀ indices q.val = some p.val :=
    Classical.choose_spec
      (δ.paper2022_all_original_free_rays_survive hi ho hc e₀ u p)
  by_cases hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀
  · obtain ⟨j, hdecode, _⟩ :=
      δ.paper2022FusedFreeRay_selectedPrincipal e₀ u p hv
    have hport : q.val =
        (⟨indices.vertex.backward (.inr ()), j.val⟩ :
          RayPort Δ.diagram.presentation.graph) :=
      δ.canonicalPortDecode_injective_on_some
        e₀ indices q.val _ p.val hqdecode hdecode
    have hvertex : q.val.vertex = indices.vertex.backward (.inr ()) :=
      congrArg RayPort.vertex hport
    change ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
        (Δ.freeRayTerm q) =
      ScopedTerm.subst u.substitution (δ.freeRayTerm p)
    have hsource := δ.paper2022FusedForward_freeRayTerm hi ho hc e₀ u p hv
    rw [hsource, hvertex]
    exact δ.paper2022ScopeBack_fused_term e₀ u
      (ScopedTerm.subst u.substitution (δ.freeRayTerm p))
  · have hv' : p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
        p.val.vertex ≠ δ.diagram.presentation.graph.target e₀ := by
      constructor
      · intro h; exact hv (Or.inl h)
      · intro h; exact hv (Or.inr h)
    let old : {v : Fin δ.diagram.presentation.graph.vertexCount //
        v ≠ δ.diagram.presentation.graph.source e₀ ∧
        v ≠ δ.diagram.presentation.graph.target e₀} := ⟨p.val.vertex,hv'⟩
    let candidate : RayPort Δ.diagram.presentation.graph :=
      ⟨indices.vertex.backward (.inl old), p.val.position⟩
    have hcand : δ.canonicalPortDecode e₀ indices candidate =
        some p.val := by
      change δ.canonicalPortDecode e₀ indices
        ⟨indices.vertex.backward (.inl old),p.val.position⟩ = some p.val
      rw [δ.canonicalPortDecode_untouched e₀ indices old p.val.position]
    have hport : q.val = candidate :=
      δ.canonicalPortDecode_injective_on_some
        e₀ indices q.val candidate p.val hqdecode hcand
    have hvertex : q.val.vertex = indices.vertex.backward (.inl old) :=
      congrArg RayPort.vertex hport
    change ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
        (Δ.freeRayTerm q) =
      ScopedTerm.subst u.substitution (δ.freeRayTerm p)
    have hsource := δ.paper2022UntouchedForward_freeRayTerm hi ho hc e₀ u p hv'
    rw [hsource, hvertex]
    change ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
        (ScopedTerm.fromTerm (indices.vertex.backward (.inl old))
          (Classical.choose
            (δ.rawRayAtAvailablePort p.val p.property.1)).value) =
      ScopedTerm.subst u.substitution
        (ScopedTerm.fromTerm old.val
          (Classical.choose
            (δ.rawRayAtAvailablePort p.val p.property.1)).value)
    exact δ.paper2022ScopeBack_untouched_term e₀ u old _

/-- Second-stage comparison against an actual NEW principal solution.
The remaining premise is exactly the *global* remainder-substitution
coherence; it must not be replaced with selected-edge MGU principality. -/
theorem DiagramOver.paper2022ScopeBack_actualisation_of_globalCoherence
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (ν : (δ.objectivePaper2022InstanceResidualDiagramOver
      hi ho hc e₀ u).PrincipalProblemSolution)
    (hglobal : ∀ w x,
      ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
        (ν.substitution w x) =
      ScopedTerm.subst r.substitution
        (δ.paper2022ScopeBack e₀ u w x))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ν.actualisation q) =
      (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation p := by
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  change ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.subst ν.substitution (Δ.freeRayTerm q)) =
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion
      δ e₀ u r).actualisation p
  rw [ScopedTerm.changeScopes_subst_naturality
    (δ.paper2022ScopeBack e₀ u) ν.substitution r.substitution
    hglobal (Δ.freeRayTerm q)]
  rw [δ.paper2022ScopeBack_actualFreeRay hi ho hc e₀ u p]
  exact (DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
    δ e₀ u r p).symm


/-- The terminal one-edge case discharges the global-coherence gate:
the contracted diagram has NO residual equations, and the identity
substitution on its genuinely new scope is principal. The source
selected-edge MGU is principal for the entire old one-edge problem.

Unlike the general theorem above, this contains no hypothesis about
a chosen new principal solution or a relation between two MGUs.
It includes selected self-loops and a source-free ray at either end. -/
theorem DiagramOver.paper2022_one_edge_actualisation_scopeBack
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (hcount : δ.diagram.presentation.graph.edgeCount = 1)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      ((δ.paper2022Residual_principal_of_one_edge
        hi ho hc e₀ u hcount).actualisation q) =
      (δ.selectedPrincipal_full_of_one_edge e₀ hcount u).actualisation p := by
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  have hid := δ.paper2022Residual_one_edge_actualisation
    hi ho hc e₀ u hcount p
  change ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      ((δ.paper2022Residual_principal_of_one_edge
        hi ho hc e₀ u hcount).actualisation q) =
    ScopedTerm.subst u.substitution (δ.freeRayTerm p)
  rw [hid]
  exact δ.paper2022ScopeBack_actualFreeRay hi ho hc e₀ u p

end TranscendentalSyntax.SourceStellar
