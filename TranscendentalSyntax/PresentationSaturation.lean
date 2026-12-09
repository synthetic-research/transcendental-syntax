import TranscendentalSyntax.DiagramExtension
import TranscendentalSyntax.PresentationTransport

/-!
# Extension and saturation across equivalent presentations

#135, gate 2 (extension and saturation). `DiagramOver.transport` moves one
diagram along one equivalence of presentations. To compare classes of diagrams
(`SourceDiagram`), which ES2022 Def 2.19's extension and saturation are about,
the transports of different representatives must fit together:
- equivalences that **fix** the occurrences and rays (`PresentationEquiv.Fixes`),
  such as renaming each star's variables, and equivalences that **agree** on
  them (`PresentationEquiv.Agree`); one that fixes the rays leaves a port at a
  ray position where it is (`RawConstellation.PresentationEquiv.port_of_fixes`,
  which does not depend on `Classical.choice`, moved here from
  `EnrichedExecutionExpansion` by #58 record 7552934197);
- isomorphic diagrams, and embedded ones, transported along agreeing
  equivalences, stay isomorphic (`DiagramOverIsomorphism.transport`) and
  embedded (`DiagramEmbedding.transport`);
- transporting along an equivalence that fixes everything changes nothing
  (`DiagramOver.transportFixesIsomorphism`), and transporting twice is
  transporting along the composite (`DiagramOver.transportTransIsomorphism`).

So a class is transported by re-presenting any representative on the source
presentation, by renaming its stars (`DiagramOver.represent`), and transporting
it (`SourceDiagram.transport`); a diagram already presented there is simply
transported (`SourceDiagram.transport_presented`). Transporting back undoes it, both ways, so the
classes correspond one to one (`SourceDiagram.transport_symm_transport`,
`SourceDiagram.transport_transport_symm`); transporting along the identity
changes nothing (`SourceDiagram.transport_refl`), and along a
composite is transporting along each in turn (`SourceDiagram.transport_trans`).
These laws hold for classes, not for diagram records. Extension, both ways
(`SourceExtension.transport_iff`), ray-injectivity
(`SourceDiagram.rayInjective_transport_iff`) and saturation among ray-injective
diagrams (`RayInjectiveSaturated.transport_iff`) are transported.

The correspondence depends on the equivalence: with repeated stars, an
equivalence can exchange their occurrences, and so the classes built on them
(`Calibration.PresentationClasses.duplicate_transport_exchanges`). Correctness,
free ports and actualisations are transported in `PresentationTransport` and
`PresentationActualisation`, and the execution's classes and entries
correspond in `PresentationExecution`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Equivalences that fix, and equivalences that agree -/

namespace RawConstellation.PresentationEquiv

variable {R R' R₁ R₂ Φ Φ' Φ'' : RawConstellation σ}

/-- An equivalence **fixes** the occurrences and rays: each occurrence keeps its
index, and each ray its position. Renaming each star's variables is one. -/
structure Fixes (e : R.PresentationEquiv R') : Prop where
  occurrence : ∀ o : R.Occurrence, (e.occurrence.forward o).val = o.val
  rays : ∀ (o : R.Occurrence) (k : Fin (R.starAt o).1), ((e.star o).rays.forward k).val = k.val

/-- Two equivalences into one presentation **agree** when they move each
occurrence index, and each ray position at it, the same way. -/
structure Agree (e₁ : R₁.PresentationEquiv Φ') (e₂ : R₂.PresentationEquiv Φ') : Prop where
  occurrence : ∀ (o₁ : R₁.Occurrence) (o₂ : R₂.Occurrence), o₁.val = o₂.val →
    (e₁.occurrence.forward o₁).val = (e₂.occurrence.forward o₂).val
  rays : ∀ (o₁ : R₁.Occurrence) (o₂ : R₂.Occurrence), o₁.val = o₂.val →
    ∀ (k₁ : Fin (R₁.starAt o₁).1) (k₂ : Fin (R₂.starAt o₂).1), k₁.val = k₂.val →
      ((e₁.star o₁).rays.forward k₁).val = ((e₂.star o₂).rays.forward k₂).val

/-- Ray bijections at equal occurrences agree on equal positions. -/
theorem rays_forward_congr (e : R.PresentationEquiv R') {o o' : R.Occurrence} (h : o = o')
    (k : Fin (R.starAt o).1) (k' : Fin (R.starAt o').1) (hk : k.val = k'.val) :
    ((e.star o).rays.forward k).val = ((e.star o').rays.forward k').val := by
  subst h
  rw [Fin.ext hk]

/-- An equal star's variant map keeps each position. -/
theorem ofEq_rays_val {a b : RawStar σ} (h : a = b) (k : Fin a.1) :
    ((RawStar.VariantMap.ofEq h).rays.forward k).val = k.val := by
  subst h
  rfl

theorem ofEq_symm_rays_val {a b : RawStar σ} (h : a = b) (k : Fin b.1) :
    ((RawStar.VariantMap.ofEq h).symm.rays.forward k).val = k.val := by
  subst h
  rfl

/-- Renaming each star's variables fixes the occurrences and rays. -/
theorem rename_fixes (ρ : Nat → VariablePermutation) (Φ : RawConstellation σ) :
    (rename ρ Φ).Fixes where
  occurrence _ := rfl
  rays _ _ := ofEq_rays_val _ _

/-- The identity fixes the occurrences and rays. -/
theorem refl_fixes (Φ : RawConstellation σ) : (refl Φ).Fixes where
  occurrence _ := rfl
  rays _ _ := rfl

/-- Equivalences that fix compose to one that fixes. -/
theorem Fixes.trans {E₁ : R.PresentationEquiv R'} {E₂ : R'.PresentationEquiv Φ}
    (h₁ : E₁.Fixes) (h₂ : E₂.Fixes) : (E₁.trans E₂).Fixes where
  occurrence o := (h₂.occurrence _).trans (h₁.occurrence o)
  rays o k := (h₂.rays _ _).trans (h₁.rays o k)

/-- An equivalence that fixes, followed by an equivalence, agrees with that
equivalence. -/
theorem Fixes.agree_self {E : R.PresentationEquiv Φ} (h : E.Fixes) (e : Φ.PresentationEquiv Φ') :
    (E.trans e).Agree e where
  occurrence o₁ o₂ ho := by
    change (e.occurrence.forward (E.occurrence.forward o₁)).val =
      (e.occurrence.forward o₂).val
    rw [show E.occurrence.forward o₁ = o₂ from Subtype.ext ((h.occurrence o₁).trans ho)]
  rays o₁ o₂ ho k₁ k₂ hk :=
    e.rays_forward_congr (Subtype.ext ((h.occurrence o₁).trans ho)) _ _ ((h.rays o₁ k₁).trans hk)

/-- An equivalence that fixes, inserted between two equivalences, changes
nothing they do. -/
theorem agree_insert (E : R.PresentationEquiv Φ) (e₁ : Φ.PresentationEquiv Φ')
    {F : Φ'.PresentationEquiv Φ'} (hF : F.Fixes) (e₂ : Φ'.PresentationEquiv Φ'') :
    (E.trans (e₁.trans e₂)).Agree ((E.trans e₁).trans (F.trans e₂)) where
  occurrence o₁ o₂ ho := by
    obtain rfl : o₁ = o₂ := Subtype.ext ho
    change (e₂.occurrence.forward (e₁.occurrence.forward (E.occurrence.forward o₁))).val =
      (e₂.occurrence.forward
        (F.occurrence.forward (e₁.occurrence.forward (E.occurrence.forward o₁)))).val
    rw [show F.occurrence.forward (e₁.occurrence.forward (E.occurrence.forward o₁)) =
      e₁.occurrence.forward (E.occurrence.forward o₁) from Subtype.ext (hF.occurrence _)]
  rays o₁ o₂ ho k₁ k₂ hk := by
    obtain rfl : o₁ = o₂ := Subtype.ext ho
    obtain rfl : k₁ = k₂ := Fin.ext hk
    exact e₂.rays_forward_congr (Subtype.ext (hF.occurrence _)).symm _ _ (hF.rays _ _).symm

/-- A renaming, onto a presentation equal to the renamed one. -/
def renameTo {ρ : Nat → VariablePermutation} {Φ R : RawConstellation σ}
    (h : renameRawConstellation ρ Φ = R) : Φ.PresentationEquiv R :=
  h ▸ rename ρ Φ

theorem renameTo_fixes {ρ : Nat → VariablePermutation} {Φ R : RawConstellation σ}
    (h : renameRawConstellation ρ Φ = R) : (renameTo h).Fixes := by
  subst h
  exact rename_fixes ρ Φ

/-- A ray bijection's inverse, at an occurrence equal to the one a position
came from, gives that position back. -/
theorem backward_congr (e : Φ.PresentationEquiv Φ') {x x' : Φ.Occurrence} (h : x' = x)
    (y : Fin (Φ'.starAt (e.occurrence.forward x')).1) (k : Fin (Φ.starAt x).1)
    (hy : y.val = ((e.star x).rays.forward k).val) :
    ((e.star x').rays.backward y).val = k.val := by
  subst h
  rw [show y = (e.star x').rays.forward k from Fin.ext hy, (e.star x').rays.leftInv]

/-- Equivalences that fix, followed by one equivalence, agree. -/
theorem Fixes.agree_trans {E₁ : R₁.PresentationEquiv Φ} {E₂ : R₂.PresentationEquiv Φ}
    (h₁ : E₁.Fixes) (h₂ : E₂.Fixes) (e : Φ.PresentationEquiv Φ') :
    (E₁.trans e).Agree (E₂.trans e) where
  occurrence o₁ o₂ ho := by
    have hocc : E₁.occurrence.forward o₁ = E₂.occurrence.forward o₂ :=
      Subtype.ext ((h₁.occurrence o₁).trans (ho.trans (h₂.occurrence o₂).symm))
    change (e.occurrence.forward (E₁.occurrence.forward o₁)).val =
      (e.occurrence.forward (E₂.occurrence.forward o₂)).val
    rw [hocc]
  rays o₁ o₂ ho k₁ k₂ hk := by
    have hocc : E₁.occurrence.forward o₁ = E₂.occurrence.forward o₂ :=
      Subtype.ext ((h₁.occurrence o₁).trans (ho.trans (h₂.occurrence o₂).symm))
    change ((e.star (E₁.occurrence.forward o₁)).rays.forward
        ((E₁.star o₁).rays.forward k₁)).val =
      ((e.star (E₂.occurrence.forward o₂)).rays.forward ((E₂.star o₂).rays.forward k₂)).val
    exact e.rays_forward_congr hocc _ _
      ((h₁.rays o₁ k₁).trans (hk.trans (h₂.rays o₂ k₂).symm))

/-- An equivalence, then its inverse, after equivalences that fix: the whole
round trip fixes the occurrences and rays. -/
theorem Fixes.trans_symm {E₁ : R.PresentationEquiv Φ} {E₂ : Φ'.PresentationEquiv Φ'}
    (h₁ : E₁.Fixes) (h₂ : E₂.Fixes) (e : Φ.PresentationEquiv Φ') :
    ((E₁.trans e).trans (E₂.trans e.symm)).Fixes where
  occurrence o := by
    have hocc : E₂.occurrence.forward (e.occurrence.forward (E₁.occurrence.forward o)) =
        e.occurrence.forward (E₁.occurrence.forward o) := Subtype.ext (h₂.occurrence _)
    change (e.occurrence.backward
      (E₂.occurrence.forward (e.occurrence.forward (E₁.occurrence.forward o)))).val = o.val
    rw [hocc, e.occurrence.leftInv]
    exact h₁.occurrence o
  rays o k := by
    have hj : E₂.occurrence.forward (e.occurrence.forward (E₁.occurrence.forward o)) =
        e.occurrence.forward (E₁.occurrence.forward o) := Subtype.ext (h₂.occurrence _)
    have hx : e.occurrence.backward
        (E₂.occurrence.forward (e.occurrence.forward (E₁.occurrence.forward o))) =
        E₁.occurrence.forward o := by
      rw [hj, e.occurrence.leftInv]
    exact (e.backward_congr hx _ ((E₁.star o).rays.forward k)
      ((ofEq_symm_rays_val _ _).trans (h₂.rays _ _))).trans (h₁.rays o k)

/-- The inverse, then the equivalence, after equivalences that fix: the round
trip the other way fixes the occurrences and rays too. -/
theorem Fixes.symm_trans {E₁ : R.PresentationEquiv Φ'} {E₂ : Φ.PresentationEquiv Φ}
    (h₁ : E₁.Fixes) (h₂ : E₂.Fixes) (e : Φ.PresentationEquiv Φ') :
    ((E₁.trans e.symm).trans (E₂.trans e)).Fixes where
  occurrence o := by
    have hocc : E₂.occurrence.forward (e.occurrence.backward (E₁.occurrence.forward o)) =
        e.occurrence.backward (E₁.occurrence.forward o) := Subtype.ext (h₂.occurrence _)
    change (e.occurrence.forward
      (E₂.occurrence.forward (e.occurrence.backward (E₁.occurrence.forward o)))).val = o.val
    rw [hocc, e.occurrence.rightInv]
    exact h₁.occurrence o
  rays o k := by
    have hx : E₂.occurrence.forward (e.occurrence.backward (E₁.occurrence.forward o)) =
        e.occurrence.backward (E₁.occurrence.forward o) := Subtype.ext (h₂.occurrence _)
    refine (e.rays_forward_congr hx _
      ((e.star (e.occurrence.backward (E₁.occurrence.forward o))).rays.backward
        ((RawStar.VariantMap.ofEq (congrArg Φ'.starAt
          (e.occurrence.rightInv (E₁.occurrence.forward o)))).symm.rays.forward
          ((E₁.star o).rays.forward k))) (h₂.rays _ _)).trans ?_
    rw [(e.star _).rays.rightInv]
    exact (ofEq_symm_rays_val _ _).trans (h₁.rays o k)

end RawConstellation.PresentationEquiv

/-! ## Ports under agreeing equivalences -/

section Ports

variable {A : Bool → Nat → Prop} {R R₁ R₂ Φ' Φ'' : RawConstellation σ}

/-- An edge end's position is a ray position of its vertex's star. -/
private theorem leftPort_lt (δ : DiagramPresentation R A) (f : Fin δ.graph.edgeCount) :
    (δ.leftPort f).position <
      (R.starAt (RawConstellation.PresentationEquiv.vertexOccurrence δ.map
        (δ.leftPort f).vertex)).1 := by
  have ho : (δ.map.edge f).left.occurrence =
      RawConstellation.PresentationEquiv.vertexOccurrence δ.map (δ.graph.source f) :=
    Subtype.ext (δ.map.preservesSource f)
  have hlt := (δ.map.edge f).left.position.isLt
  change (δ.map.edge f).left.index.val < _
  change (δ.map.edge f).left.index.val < (R.starAt (δ.map.edge f).left.occurrence).1 at hlt
  rwa [ho] at hlt

private theorem rightPort_lt (δ : DiagramPresentation R A) (f : Fin δ.graph.edgeCount) :
    (δ.rightPort f).position <
      (R.starAt (RawConstellation.PresentationEquiv.vertexOccurrence δ.map
        (δ.rightPort f).vertex)).1 := by
  have ho : (δ.map.edge f).right.occurrence =
      RawConstellation.PresentationEquiv.vertexOccurrence δ.map (δ.graph.target f) :=
    Subtype.ext (δ.map.preservesTarget f)
  have hlt := (δ.map.edge f).right.position.isLt
  change (δ.map.edge f).right.index.val < _
  change (δ.map.edge f).right.index.val < (R.starAt (δ.map.edge f).right.occurrence).1 at hlt
  rwa [ho] at hlt

/-- Agreeing equivalences move ports alike, along a vertex map that keeps the
occurrences. -/
private theorem port_mapPortBy {e₁ : R₁.PresentationEquiv Φ'} {e₂ : R₂.PresentationEquiv Φ'}
    (ha : e₁.Agree e₂) {δ : DiagramPresentation R₁ A} {ε : DiagramPresentation R₂ A}
    (fv : Fin δ.graph.vertexCount → Fin ε.graph.vertexCount)
    (hlabel : ∀ v, δ.map.vertex v = ε.map.vertex (fv v))
    {p : RayPort δ.graph} {q : RayPort ε.graph} (hpq : mapPortBy fv p = q)
    (hp : p.position < (R₁.starAt
      (RawConstellation.PresentationEquiv.vertexOccurrence δ.map p.vertex)).1)
    (hq : q.position < (R₂.starAt
      (RawConstellation.PresentationEquiv.vertexOccurrence ε.map q.vertex)).1) :
    mapPortBy fv (e₁.port δ p) = e₂.port ε q := by
  subst hpq
  obtain ⟨v, k⟩ := p
  unfold RawConstellation.PresentationEquiv.port
  rw [dite_eq_left hp, dite_eq_left hq]
  exact congrArg (RayPort.mk (fv v)) (ha.rays _ _ (hlabel v) _ _ rfl)

/-- An equivalence that fixes the rays leaves every edge end where it is. -/
private theorem port_fixes {E : R.PresentationEquiv Φ'} (hE : E.Fixes)
    {δ : DiagramPresentation R A} {p : RayPort δ.graph}
    (hp : p.position < (R.starAt
      (RawConstellation.PresentationEquiv.vertexOccurrence δ.map p.vertex)).1) :
    E.port δ p = p := by
  obtain ⟨v, k⟩ := p
  unfold RawConstellation.PresentationEquiv.port
  rw [dite_eq_left hp]
  exact congrArg (RayPort.mk v) (hE.rays _ _)

/-- A port at a ray position moves by its star's ray bijection. -/
private theorem port_of_lt (e : R.PresentationEquiv Φ') (δ : DiagramPresentation R A)
    (v : Fin δ.graph.vertexCount) (k : Nat)
    (hk : k < (R.starAt (RawConstellation.PresentationEquiv.vertexOccurrence δ.map v)).1) :
    e.port δ ⟨v, k⟩ = ⟨v, ((e.star (RawConstellation.PresentationEquiv.vertexOccurrence
      δ.map v)).rays.forward ⟨k, hk⟩).val⟩ := by
  unfold RawConstellation.PresentationEquiv.port
  rw [dite_eq_left hk]

/-- Transporting twice moves an edge end as transporting once along the
composite. -/
private theorem port_trans (e₁ : R.PresentationEquiv Φ') (e₂ : Φ'.PresentationEquiv Φ'')
    {δ : DiagramPresentation R A} {p : RayPort δ.graph}
    (hp : p.position < (R.starAt
      (RawConstellation.PresentationEquiv.vertexOccurrence δ.map p.vertex)).1) :
    e₂.port (e₁.presentation δ) (e₁.port δ p) = (e₁.trans e₂).port δ p := by
  obtain ⟨v, k⟩ := p
  exact ((congrArg (e₂.port (e₁.presentation δ)) (port_of_lt e₁ δ v k hp)).trans
    (port_of_lt e₂ (e₁.presentation δ) v _ (Fin.isLt _))).trans
      (port_of_lt (e₁.trans e₂) δ v k hp).symm

end Ports

namespace RawConstellation.PresentationEquiv

variable {R R' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **An equivalence that fixes the rays leaves a port at a ray position where it is.** A public
restatement of `PresentationSaturation`'s private `port_fixes`, with its proof. -/
theorem port_of_fixes {E : R.PresentationEquiv R'} (hE : E.Fixes) {δ : DiagramPresentation R S}
    {p : RayPort δ.graph} (hp : p.position < (R.starAt (vertexOccurrence δ.map p.vertex)).1) :
    E.port δ p = p := by
  obtain ⟨v, k⟩ := p
  unfold port
  rw [dite_eq_left hp]
  exact congrArg (RayPort.mk v) (hE.rays _ _)

end RawConstellation.PresentationEquiv

/-! ## Isomorphisms and embeddings, transported -/

section Diagrams

variable {A : Bool → Nat → Prop} {Ψ : Constellation σ} {Φ Φ' Φ'' : RawConstellation σ}

/-- **Isomorphic diagrams, transported along agreeing equivalences, are
isomorphic.** -/
def DiagramOverIsomorphism.transport {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    {e₁ : δ.raw.PresentationEquiv Φ'} {e₂ : ε.raw.PresentationEquiv Φ'} (ha : e₁.Agree e₂) :
    DiagramOverIsomorphism (δ.transport e₁) (ε.transport e₂) where
  vertex := h.vertex
  edge := h.edge
  starLabel v := ha.occurrence _ _ (h.starLabel v)
  rayLink f := by
    have l₁ : (δ.transport e₁).diagram.presentation.leftPort f =
        e₁.port δ.diagram.presentation (δ.diagram.presentation.leftPort f) :=
      e₁.leftPort_presentation _ f
    have r₁ : (δ.transport e₁).diagram.presentation.rightPort f =
        e₁.port δ.diagram.presentation (δ.diagram.presentation.rightPort f) :=
      e₁.rightPort_presentation _ f
    have l₂ : (ε.transport e₂).diagram.presentation.leftPort (h.edge.forward f) =
        e₂.port ε.diagram.presentation (ε.diagram.presentation.leftPort (h.edge.forward f)) :=
      e₂.leftPort_presentation _ _
    have r₂ : (ε.transport e₂).diagram.presentation.rightPort (h.edge.forward f) =
        e₂.port ε.diagram.presentation (ε.diagram.presentation.rightPort (h.edge.forward f)) :=
      e₂.rightPort_presentation _ _
    rw [l₁, r₁, l₂, r₂]
    rcases h.rayLink f with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl
        ⟨port_mapPortBy ha h.vertex.forward h.starLabel hl
          (leftPort_lt δ.diagram.presentation f) (leftPort_lt ε.diagram.presentation _),
        port_mapPortBy ha h.vertex.forward h.starLabel hr
          (rightPort_lt δ.diagram.presentation f) (rightPort_lt ε.diagram.presentation _)⟩
    · exact Or.inr
        ⟨port_mapPortBy ha h.vertex.forward h.starLabel hl
          (leftPort_lt δ.diagram.presentation f) (rightPort_lt ε.diagram.presentation _),
        port_mapPortBy ha h.vertex.forward h.starLabel hr
          (rightPort_lt δ.diagram.presentation f) (leftPort_lt ε.diagram.presentation _)⟩

/-- **An embedding, transported along agreeing equivalences, is an
embedding.** -/
def DiagramEmbedding.transport {δ ε : DiagramOver Ψ A} (g : DiagramEmbedding δ ε)
    {e₁ : δ.raw.PresentationEquiv Φ'} {e₂ : ε.raw.PresentationEquiv Φ'} (ha : e₁.Agree e₂) :
    DiagramEmbedding (δ.transport e₁) (ε.transport e₂) where
  vertex := g.vertex
  edge := g.edge
  starLabel v := ha.occurrence _ _ (g.starLabel v)
  rayLink f := by
    have l₁ : (δ.transport e₁).diagram.presentation.leftPort f =
        e₁.port δ.diagram.presentation (δ.diagram.presentation.leftPort f) :=
      e₁.leftPort_presentation _ f
    have r₁ : (δ.transport e₁).diagram.presentation.rightPort f =
        e₁.port δ.diagram.presentation (δ.diagram.presentation.rightPort f) :=
      e₁.rightPort_presentation _ f
    have l₂ : (ε.transport e₂).diagram.presentation.leftPort (g.edge.forward f) =
        e₂.port ε.diagram.presentation (ε.diagram.presentation.leftPort (g.edge.forward f)) :=
      e₂.leftPort_presentation _ _
    have r₂ : (ε.transport e₂).diagram.presentation.rightPort (g.edge.forward f) =
        e₂.port ε.diagram.presentation (ε.diagram.presentation.rightPort (g.edge.forward f)) :=
      e₂.rightPort_presentation _ _
    rw [l₁, r₁, l₂, r₂]
    rcases g.rayLink f with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl
        ⟨port_mapPortBy ha g.vertex.forward g.starLabel hl
          (leftPort_lt δ.diagram.presentation f) (leftPort_lt ε.diagram.presentation _),
        port_mapPortBy ha g.vertex.forward g.starLabel hr
          (rightPort_lt δ.diagram.presentation f) (rightPort_lt ε.diagram.presentation _)⟩
    · exact Or.inr
        ⟨port_mapPortBy ha g.vertex.forward g.starLabel hl
          (leftPort_lt δ.diagram.presentation f) (rightPort_lt ε.diagram.presentation _),
        port_mapPortBy ha g.vertex.forward g.starLabel hr
          (rightPort_lt δ.diagram.presentation f) (leftPort_lt ε.diagram.presentation _)⟩

/-- **Transporting along an equivalence that fixes the occurrences and rays
changes nothing**, up to isomorphism. -/
def DiagramOver.transportFixesIsomorphism (δ : DiagramOver (quotientOfRaw Φ) A)
    {E : δ.raw.PresentationEquiv Φ} (hE : E.Fixes) :
    DiagramOverIsomorphism (δ.transport E) δ where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel v := hE.occurrence _
  rayLink f := by
    have l : (δ.transport E).diagram.presentation.leftPort f =
        δ.diagram.presentation.leftPort f :=
      (E.leftPort_presentation _ f).trans (port_fixes hE (leftPort_lt δ.diagram.presentation f))
    have r : (δ.transport E).diagram.presentation.rightPort f =
        δ.diagram.presentation.rightPort f :=
      (E.rightPort_presentation _ f).trans (port_fixes hE (rightPort_lt δ.diagram.presentation f))
    exact Or.inl ⟨l, r⟩

/-- **Transporting twice is transporting along the composite**, up to
isomorphism. -/
def DiagramOver.transportTransIsomorphism (δ : DiagramOver Ψ A)
    (e₁ : δ.raw.PresentationEquiv Φ') (e₂ : Φ'.PresentationEquiv Φ'') :
    DiagramOverIsomorphism ((δ.transport e₁).transport e₂) (δ.transport (e₁.trans e₂)) where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel _ := rfl
  rayLink f := by
    have l : ((δ.transport e₁).transport e₂).diagram.presentation.leftPort f =
        (δ.transport (e₁.trans e₂)).diagram.presentation.leftPort f :=
      ((e₂.leftPort_presentation _ f).trans (congrArg _ (e₁.leftPort_presentation _ f))).trans
        ((port_trans e₁ e₂ (leftPort_lt δ.diagram.presentation f)).trans
          ((e₁.trans e₂).leftPort_presentation _ f).symm)
    have r : ((δ.transport e₁).transport e₂).diagram.presentation.rightPort f =
        (δ.transport (e₁.trans e₂)).diagram.presentation.rightPort f :=
      ((e₂.rightPort_presentation _ f).trans (congrArg _ (e₁.rightPort_presentation _ f))).trans
        ((port_trans e₁ e₂ (rightPort_lt δ.diagram.presentation f)).trans
          ((e₁.trans e₂).rightPort_presentation _ f).symm)
    exact Or.inl ⟨l, r⟩

end Diagrams

/-! ## Classes of diagrams, transported -/

section Classes

variable {A : Bool → Nat → Prop} {Ψ : Constellation σ} {Φ Φ' : RawConstellation σ}

/-- A diagram's own presentation, renamed onto another presentation `R` of its
constellation: each star's variables change, its occurrence and rays stay. -/
noncomputable def DiagramOver.represent (δ : DiagramOver Ψ A) {R : RawConstellation σ}
    (h : quotientOfRaw R = Ψ) : δ.raw.PresentationEquiv R :=
  RawConstellation.PresentationEquiv.renameTo (Classical.choose_spec
    ((quotientOfRaw_eq_iff_renaming δ.raw R).mp (δ.identifies.trans h.symm)))

theorem DiagramOver.represent_fixes (δ : DiagramOver Ψ A) {R : RawConstellation σ}
    (h : quotientOfRaw R = Ψ) : (δ.represent h).Fixes :=
  RawConstellation.PresentationEquiv.renameTo_fixes _

/-- A diagram over `Φ`'s constellation, re-presented on `Φ` and transported. -/
noncomputable def DiagramOver.transportVia (δ : DiagramOver (quotientOfRaw Φ) A)
    (e : Φ.PresentationEquiv Φ') : DiagramOver (quotientOfRaw Φ') A :=
  δ.transport ((δ.represent rfl).trans e)

/-- **A source diagram, transported** along an equivalence of presentations:
re-present any representative on `Φ`, then transport it. Isomorphic
representatives give isomorphic transports. -/
noncomputable def SourceDiagram.transport (e : Φ.PresentationEquiv Φ') :
    SourceDiagram (quotientOfRaw Φ) A → SourceDiagram (quotientOfRaw Φ') A :=
  Quotient.lift (fun δ => sourceDiagramOf (δ.transportVia e)) fun _ _ ⟨h⟩ =>
    sourceDiagram_eq_of_iso (h.transport
      ((DiagramOver.represent_fixes _ rfl).agree_trans (DiagramOver.represent_fixes _ rfl) e))

theorem SourceDiagram.transport_mk (e : Φ.PresentationEquiv Φ')
    (δ : DiagramOver (quotientOfRaw Φ) A) :
    SourceDiagram.transport e (sourceDiagramOf δ) = sourceDiagramOf (δ.transportVia e) :=
  rfl

/-- **Transporting back undoes transporting.** -/
theorem SourceDiagram.transport_symm_transport (e : Φ.PresentationEquiv Φ')
    (d : SourceDiagram (quotientOfRaw Φ) A) :
    SourceDiagram.transport e.symm (SourceDiagram.transport e d) = d := by
  induction d using Quotient.inductionOn with
  | _ δ =>
    exact sourceDiagram_eq_of_iso ((DiagramOver.transportTransIsomorphism δ _ _).trans
      (DiagramOver.transportFixesIsomorphism δ
        ((DiagramOver.represent_fixes _ rfl).trans_symm (DiagramOver.represent_fixes _ rfl) e)))

/-- **And the other way.** -/
theorem SourceDiagram.transport_transport_symm (e : Φ.PresentationEquiv Φ')
    (d : SourceDiagram (quotientOfRaw Φ') A) :
    SourceDiagram.transport e (SourceDiagram.transport e.symm d) = d := by
  induction d using Quotient.inductionOn with
  | _ δ =>
    exact sourceDiagram_eq_of_iso ((DiagramOver.transportTransIsomorphism δ _ _).trans
      (DiagramOver.transportFixesIsomorphism δ
        ((DiagramOver.represent_fixes _ rfl).symm_trans (DiagramOver.represent_fixes _ rfl) e)))

/-- **A diagram presented on `Φ` itself**: its class is transported by
transporting it. -/
theorem SourceDiagram.transport_presented (e : Φ.PresentationEquiv Φ')
    (D : PresentedDiagram Φ A) :
    SourceDiagram.transport e (sourceDiagramOf (presentedDiagramOver D)) =
      sourceDiagramOf ((presentedDiagramOver D).transport e) :=
  sourceDiagram_eq_of_iso ((DiagramOverIsomorphism.refl _).transport
    ((DiagramOver.represent_fixes _ rfl).agree_self e))

/-- **Transporting along the identity changes nothing.** -/
theorem SourceDiagram.transport_refl (d : SourceDiagram (quotientOfRaw Φ) A) :
    SourceDiagram.transport (RawConstellation.PresentationEquiv.refl Φ) d = d := by
  induction d using Quotient.inductionOn with
  | _ δ =>
    exact sourceDiagram_eq_of_iso (DiagramOver.transportFixesIsomorphism δ
      ((DiagramOver.represent_fixes _ rfl).trans
        (RawConstellation.PresentationEquiv.refl_fixes Φ)))

/-- **Transporting along a composite is transporting along each in turn.** -/
theorem SourceDiagram.transport_trans {Φ'' : RawConstellation σ} (e₁ : Φ.PresentationEquiv Φ')
    (e₂ : Φ'.PresentationEquiv Φ'') (d : SourceDiagram (quotientOfRaw Φ) A) :
    SourceDiagram.transport (e₁.trans e₂) d =
      SourceDiagram.transport e₂ (SourceDiagram.transport e₁ d) := by
  induction d using Quotient.inductionOn with
  | _ δ =>
    exact sourceDiagram_eq_of_iso (((DiagramOverIsomorphism.refl δ).transport
      ((δ.represent rfl).agree_insert e₁ (DiagramOver.represent_fixes _ rfl) e₂)).trans
      (DiagramOver.transportTransIsomorphism δ _ _).symm)

/-- **Extension is transported**: an embedding of representatives, transported,
is an embedding. -/
theorem SourceExtension.transport (e : Φ.PresentationEquiv Φ')
    {d d' : SourceDiagram (quotientOfRaw Φ) A} (h : SourceExtension d d') :
    SourceExtension (SourceDiagram.transport e d) (SourceDiagram.transport e d') := by
  obtain ⟨δ, ε, rfl, rfl, ⟨g⟩⟩ := h
  exact ⟨_, _, rfl, rfl, ⟨g.transport
    ((DiagramOver.represent_fixes _ rfl).agree_trans (DiagramOver.represent_fixes _ rfl) e)⟩⟩

/-- **Extension is reflected as well**: transported classes extend one another
exactly when the classes do. -/
theorem SourceExtension.transport_iff (e : Φ.PresentationEquiv Φ')
    {d d' : SourceDiagram (quotientOfRaw Φ) A} :
    SourceExtension (SourceDiagram.transport e d) (SourceDiagram.transport e d') ↔
      SourceExtension d d' := by
  refine ⟨fun h => ?_, SourceExtension.transport e⟩
  have h' := SourceExtension.transport e.symm h
  rwa [SourceDiagram.transport_symm_transport, SourceDiagram.transport_symm_transport] at h'

/-- **Ray-injectivity is transported.** -/
theorem SourceDiagram.rayInjective_transport (e : Φ.PresentationEquiv Φ')
    {d : SourceDiagram (quotientOfRaw Φ) A} (h : d.rayInjective) :
    (SourceDiagram.transport e d).rayInjective := by
  induction d using Quotient.inductionOn with
  | _ δ => exact δ.transport_rayInjective _ h

theorem SourceDiagram.rayInjective_transport_iff (e : Φ.PresentationEquiv Φ')
    (d : SourceDiagram (quotientOfRaw Φ) A) :
    (SourceDiagram.transport e d).rayInjective ↔ d.rayInjective := by
  refine ⟨fun h => ?_, SourceDiagram.rayInjective_transport e⟩
  have h' := SourceDiagram.rayInjective_transport e.symm h
  rwa [SourceDiagram.transport_symm_transport] at h'

/-- A ray-injective diagram class, transported. -/
noncomputable def RayInjectiveDiagram.transport (e : Φ.PresentationEquiv Φ')
    (d : RayInjectiveDiagram (quotientOfRaw Φ) A) : RayInjectiveDiagram (quotientOfRaw Φ') A :=
  ⟨SourceDiagram.transport e d.val, SourceDiagram.rayInjective_transport e d.property⟩

/-- **Saturation is transported**: a ray-injective extension of the transported
class, transported back, extends the original one, so it is not strict. -/
theorem RayInjectiveSaturated.transport (e : Φ.PresentationEquiv Φ')
    {d : RayInjectiveDiagram (quotientOfRaw Φ) A} (h : RayInjectiveSaturated d) :
    RayInjectiveSaturated (RayInjectiveDiagram.transport e d) := by
  intro x hx
  have back := SourceExtension.transport e.symm hx
  change SourceExtension (SourceDiagram.transport e.symm (SourceDiagram.transport e d.val))
    (SourceDiagram.transport e.symm x.val) at back
  rw [SourceDiagram.transport_symm_transport] at back
  have hsat := h (RayInjectiveDiagram.transport e.symm x) back
  have forth := SourceExtension.transport e hsat
  change SourceExtension (SourceDiagram.transport e (SourceDiagram.transport e.symm x.val))
    (SourceDiagram.transport e d.val) at forth
  rwa [SourceDiagram.transport_transport_symm] at forth

theorem RayInjectiveSaturated.transport_iff (e : Φ.PresentationEquiv Φ')
    (d : RayInjectiveDiagram (quotientOfRaw Φ) A) :
    RayInjectiveSaturated (RayInjectiveDiagram.transport e d) ↔ RayInjectiveSaturated d := by
  refine ⟨fun h => ?_, RayInjectiveSaturated.transport e⟩
  have h' := RayInjectiveSaturated.transport e.symm h
  have hd : RayInjectiveDiagram.transport e.symm (RayInjectiveDiagram.transport e d) = d :=
    Subtype.ext (SourceDiagram.transport_symm_transport e d.val)
  rwa [hd] at h'

end Classes

end TranscendentalSyntax.SourceStellar
