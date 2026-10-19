import TranscendentalSyntax.Paper2022RealFreePortIso
import TranscendentalSyntax.Paper2022FusedFreeActualisation
import TranscendentalSyntax.Paper2022PrincipalResidual

/-!
# Occurrence-scoped actualisation: reification is not a free renaming

ES2022 Defs. 2.21–2.25 use occurrence-scoped substitutions to compute
free rays and a nondeleting Φ+φ fusion step. A newly introduced fused
source star stores the selected old-scope substitution as a *source*
Nat-variable ray; the new residual diagram scopes that raw ray again
at a NEW graph vertex.

This module proves the algebraic bridge from the old indexed variable
supply to that re-scoped raw ray. It is deliberately distinct from:
* the old/new free-port bijection;
* an MGU chosen for the NEW diagram equation system;
* the equivalence/quotient of the resulting execution stars.

The possibility of fresh residual substitutions modifying the newly
embedded old codes is central to the remaining A2 proof obligation.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- An explicit *heterogeneous* substitution: unlike ordinary
ScopedTerm.subst, its input variables belong to V while its output
terms belong to W. This is necessary when an original diagram and
its contracted residual have differently sized vertex supplies. -/
def ScopedTerm.substAcross {V W : Type}
    (η : V → Nat → ScopedTerm σ W) : ScopedTerm σ V → ScopedTerm σ W
  | .var v x => η v x
  | .app head args => .app head (fun i => substAcross η (args i))

/-- Applying a cross-scope substitution after an old-scope
endomorphism gives the same result as composing each variable image.
The intermediate substitution *must* remain old-scoped. -/
theorem ScopedTerm.substAcross_comp
    {V W : Type} (u : V → Nat → ScopedTerm σ V)
    (η : V → Nat → ScopedTerm σ W)
    (t : ScopedTerm σ V) :
    substAcross η (ScopedTerm.subst u t) =
    substAcross (fun v x => substAcross η (u v x)) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => substAcross η (ScopedTerm.subst u (args i))) =
        ScopedTerm.app head
          (fun i => substAcross (fun v x => substAcross η (u v x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Reifying an old occurrence-scoped term into source Nat variables
and then scoping it at a NEW occurrence is not identity transport.
Applying a new-scope substitution to that freshly scoped raw term
is *exactly* a heterogeneous old-term substitution in which (v,x)
is interpreted through the code allocated to the original occurrence.

This is a literal source-colour-preserving identity for arbitrary
ranked constructors; the code does not erase signed heads. -/
theorem ScopedTerm.subst_rescoped_toSource
    {V W : Type} (code : ScopeCode V) (w : W)
    (η : W → Nat → ScopedTerm σ W) (t : ScopedTerm σ V) :
    ScopedTerm.subst η
      (ScopedTerm.fromTerm w (t.toSource code)) =
    ScopedTerm.substAcross (fun v x => η w (code.encode v x)) t := by
  induction t with
  | var v x =>
      rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst η
          (ScopedTerm.fromTerm w ((args i).toSource code))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.substAcross
            (fun v x => η w (code.encode v x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Consequently, applying the selected old-edge MGU before copying
a raw ray to the new fused-vertex occurrence is exactly composition
of *heterogeneous* substitution with an old-scope MGU. -/
theorem ScopedTerm.subst_rescoped_selected
    {V W : Type} (code : ScopeCode V) (w : W)
    (u : V → Nat → ScopedTerm σ V)
    (η : W → Nat → ScopedTerm σ W)
    (t : ScopedTerm σ V) :
    ScopedTerm.subst η
      (ScopedTerm.fromTerm w
        ((ScopedTerm.subst u t).toSource code)) =
    ScopedTerm.substAcross
      (fun v x =>
        ScopedTerm.substAcross
          (fun v' y => η w (code.encode v' y))
          (u v x)) t := by
  rw [ScopedTerm.subst_rescoped_toSource code w η
    (ScopedTerm.subst u t)]
  exact ScopedTerm.substAcross_comp u
    (fun v x => η w (code.encode v x)) t

/-- The actual Φ+φ free port selected by the verified old/new port
isomorphism carries exactly the selected-edge substitution of the
original coloured free ray, reified with the OLD occurrence code,
and then scoped at the NEW fused vertex.

Unlike a mere raw-star ray-existence theorem, this identifies the
specific port returned by the bijection and the value selected by
the real residual diagram's independent ray lookup. -/
theorem DiagramOver.paper2022FusedForward_freeRayTerm
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    Δ.freeRayTerm q =
      ScopedTerm.fromTerm q.val.vertex
        ((ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) := by
  classical
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  obtain ⟨j, hdecode, hvalue⟩ :=
    δ.paper2022FusedFreeRay_selectedPrincipal e₀ u p hv
  have hqdecode :
      δ.canonicalPortDecode e₀ indices q.val = some p.val := by
    exact Classical.choose_spec
      (δ.paper2022_all_original_free_rays_survive hi ho hc e₀ u p)
  have hport : q.val =
      (⟨indices.vertex.backward (.inr ()), j.val⟩ :
        RayPort Δ.diagram.presentation.graph) :=
    δ.canonicalPortDecode_injective_on_some
      e₀ indices q.val _ p.val hqdecode hdecode
  have hqpos : q.val.position = j.val :=
    congrArg RayPort.position hport
  have hqvertex :
      q.val.vertex = indices.vertex.backward (.inr ()) :=
    congrArg RayPort.vertex hport
  have hlabel :
      Δ.diagram.presentation.map.vertex q.val.vertex = 0 := by
    rw [hqvertex]
    exact δ.paper2022Residual_fusedVertexLabel hi ho hc e₀ u
  let r : IndexedRay (δ.paper2022FusionRaw fused) 0 :=
    δ.paper2022FusedIndexedRay fused j
  let s := Classical.choose (Δ.rawRayAtAvailablePort q.val q.property.1)
  have hspos : s.index.val = q.val.position :=
    Classical.choose_spec (Δ.rawRayAtAvailablePort q.val q.property.1)
  let r' : IndexedRay Δ.raw
      (Δ.diagram.presentation.map.vertex q.val.vertex) := {
    count := fused.1
    star := fused.2
    found := by
      change (δ.paper2022FusionRaw fused)
        (Δ.diagram.presentation.map.vertex q.val.vertex) =
          some fused
      rw [hlabel]
      rfl
    index := j
  }
  have hrpos : r'.index.val = j.val := rfl
  have hrvalue : r'.value = r.value := rfl
  have heq : s.value = r'.value :=
    Δ.rawRayValue_unique q.val s r' hspos (hrpos.trans hqpos.symm)
  change ScopedTerm.fromTerm q.val.vertex s.value =
    ScopedTerm.fromTerm q.val.vertex
      ((ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
  apply congrArg (ScopedTerm.fromTerm q.val.vertex)
  exact heq.trans (hrvalue.trans hvalue)

/-- The forward old/new free-port bijection therefore computes the
fused-vertex part of *every* principal residual actualisation by a
precise two-stage term substitution, without identifying old and
new vertex scopes. The residual principal solution is an explicit
input and may replace the embedded old codes. -/
theorem DiagramOver.paper2022FusedForward_actualisation
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : (δ.objectivePaper2022InstanceResidualDiagramOver
      hi ho hc e₀ u).PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) :
    let code := ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    r.actualisation q =
      ScopedTerm.substAcross
        (fun v x => r.substitution q.val.vertex (code.encode v x))
        (ScopedTerm.subst u.substitution (δ.freeRayTerm p)) := by
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  let code := ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
  have hsource : Δ.freeRayTerm q =
      ScopedTerm.fromTerm q.val.vertex
        ((ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource code) :=
    δ.paper2022FusedForward_freeRayTerm hi ho hc e₀ u p hv
  change ScopedTerm.subst r.substitution (Δ.freeRayTerm q) =
    ScopedTerm.substAcross
      (fun v x => r.substitution q.val.vertex (code.encode v x))
      (ScopedTerm.subst u.substitution (δ.freeRayTerm p))
  calc
    ScopedTerm.subst r.substitution (Δ.freeRayTerm q) =
      ScopedTerm.subst r.substitution
        (ScopedTerm.fromTerm q.val.vertex
          ((ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource code)) :=
      congrArg _ hsource
    _ = _ := ScopedTerm.subst_rescoped_toSource code
      q.val.vertex r.substitution
      (ScopedTerm.subst u.substitution (δ.freeRayTerm p))


/-- The untouched branch of the same genuine source-port bijection.
The new paper-style Φ+φ constellation retains the old raw template
unchanged, but the raw ray is *re-scoped at a different graph vertex*.
This establishes the exact new value at the particular forward port,
not merely existence of an equal-valued auxiliary indexed ray. -/
theorem DiagramOver.paper2022UntouchedForward_freeRayTerm
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hv : p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
      p.val.vertex ≠ δ.diagram.presentation.graph.target e₀) :
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    Δ.freeRayTerm q =
      ScopedTerm.fromTerm q.val.vertex
        (Classical.choose
          (δ.rawRayAtAvailablePort p.val p.property.1)).value := by
  classical
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let fused := δ.canonicalResidualRawStar e₀ u.substitution
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  obtain ⟨q', hdecode, r, hrpos, hrvalue⟩ :=
    δ.paper2022UntouchedFreeRay_is_free hi ho hc e₀ u p hv
  have hqdecode :
      δ.canonicalPortDecode e₀ indices q.val = some p.val := by
    exact Classical.choose_spec
      (δ.paper2022_all_original_free_rays_survive hi ho hc e₀ u p)
  have hport : q'.val = q.val :=
    δ.canonicalPortDecode_injective_on_some
      e₀ indices q'.val q.val p.val hdecode hqdecode
  have hvertex : q'.val.vertex = q.val.vertex :=
    congrArg RayPort.vertex hport
  have hposition : q'.val.position = q.val.position :=
    congrArg RayPort.position hport
  let r' : IndexedRay Δ.raw
      (Δ.diagram.presentation.map.vertex q.val.vertex) := {
    count := r.count
    star := r.star
    found := by
      change (δ.paper2022FusionRaw fused)
        (Δ.diagram.presentation.map.vertex q.val.vertex) =
          some (⟨r.count,r.star⟩ : RawStar σ)
      rw [← hvertex]
      exact r.found
    index := r.index
  }
  let s := Classical.choose (Δ.rawRayAtAvailablePort q.val q.property.1)
  have hspos : s.index.val = q.val.position :=
    Classical.choose_spec (Δ.rawRayAtAvailablePort q.val q.property.1)
  have hrpos' : r'.index.val = q.val.position :=
    hrpos.trans hposition
  have hvalue : s.value = r'.value :=
    Δ.rawRayValue_unique q.val s r' hspos hrpos'
  change ScopedTerm.fromTerm q.val.vertex s.value =
    ScopedTerm.fromTerm q.val.vertex
      (Classical.choose
        (δ.rawRayAtAvailablePort p.val p.property.1)).value
  apply congrArg (ScopedTerm.fromTerm q.val.vertex)
  exact hvalue.trans hrvalue

/-- The two cases for every actual port in the old/new bijection:
the source ray is either an unchanged raw template ray at an
untouched vertex, or a selected-MGU-substituted ray in the freshly
fused star. The cases concern *source values*, not just port counts. -/
theorem DiagramOver.paper2022AllForward_freeRayTerm
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    (p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀) ∧
      Δ.freeRayTerm q =
        ScopedTerm.fromTerm q.val.vertex
          ((ScopedTerm.subst u.substitution (δ.freeRayTerm p)).toSource
            (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
    ∨
    (p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
      p.val.vertex ≠ δ.diagram.presentation.graph.target e₀) ∧
      Δ.freeRayTerm q =
        ScopedTerm.fromTerm q.val.vertex
          (Classical.choose
            (δ.rawRayAtAvailablePort p.val p.property.1)).value := by
  classical
  by_cases h : p.val.vertex = δ.diagram.presentation.graph.source e₀ ∨
      p.val.vertex = δ.diagram.presentation.graph.target e₀
  · exact Or.inl ⟨h,
      δ.paper2022FusedForward_freeRayTerm hi ho hc e₀ u p h⟩
  · have hv :
        p.val.vertex ≠ δ.diagram.presentation.graph.source e₀ ∧
        p.val.vertex ≠ δ.diagram.presentation.graph.target e₀ := by
      constructor
      · intro he; exact h (Or.inl he)
      · intro he; exact h (Or.inr he)
    exact Or.inr ⟨hv,
      δ.paper2022UntouchedForward_freeRayTerm hi ho hc e₀ u p hv⟩

/-- A checked minimal obstruction to *naive* source-scope equality:
the local variable 0 from old occurrence 1 has source code 1, so
copying that encoded raw ray into new occurrence 0 makes it new local
variable 1, NOT new local variable 0. Conflating these loses origin. -/
theorem ScopedTerm.rescoped_source_variable_not_local_identity :
    (ScopedTerm.fromTerm (0 : Fin 1)
      ((ScopedTerm.var (1 : Fin 2) 0 :
          ScopedTerm σ (Fin 2)).toSource (ScopeCode.forFin 2))) ≠
    (ScopedTerm.var (0 : Fin 1) 0 : ScopedTerm σ (Fin 1)) := by
  change (ScopedTerm.var (0 : Fin 1) 1 : ScopedTerm σ (Fin 1)) ≠
    ScopedTerm.var 0 0
  intro h
  cases h

end TranscendentalSyntax.SourceStellar
