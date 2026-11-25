import TranscendentalSyntax.WireFusion

/-!
# Truncating the rays that link with nothing

Deleting, at the end of each star, rays that link with nothing for a selection keeps the correct
saturated classes. `R₁` is a *truncation* of `R₂` for `S` (`RawConstellation.Truncation`) when the
two have the same occurrences, the rays of `R₁` are those of `R₂` at the same positions, and every
ray of `R₂` with a colour of `S` is in `R₁`. Then the correct saturated classes over `R₁` and over
`R₂` correspond one to one (`RawConstellation.Truncation.classBijection`). So one class over the one
is one class over the other, and the same goes for finitely many classes and for at most one
partner for each ray (`Truncation.singleClass_iff`, `Truncation.finiteClasses_iff`,
`Truncation.atMostOnePartner_iff`). This holds over any signature and any selection, and no most
general unifier (`hMGU`) is used.

**Maps that keep the positions** (`PresentedDiagram.LoosePortMap`). The library's port maps
(`PresentedDiagram.PortMap`, `ExecutionConstellation`) ask the star at each new label to have as
many rays as the star at the old one, which deleting rays does not keep. A loose port map is a port
map without that condition: on the same graph, each vertex gets a new label and each edge a new
dependency edge, with its two rays at the positions of the old edge's rays.
- The moved diagram (`LoosePortMap.diagram`) is connected, with simple ray links.
- Its ray-injectivity and the ports that its edges use are those of the original
  (`LoosePortMap.rayInjective_iff`, `LoosePortMap.portUsedBy_iff`, `LoosePortMap.portIncident_iff`).
- Saturation, correctness and isomorphisms go across as for `PortMap`, whose proofs of these never
  use the condition: `LoosePortMap.saturated`, `LoosePortMap.saturated_iff`,
  `LoosePortMap.correct_iff` (under `LoosePortMap.SameSolutions`), `LoosePortMap.isomorphism` and
  `LoosePortMap.backIsomorphism`.

`PortMap` is unchanged: these proofs repeat its own, and its lemmas on available and free ports,
the ones that use the condition, have no loose counterpart.

**The proof.** A truncation moves a diagram over `R₁` up to `R₂`, and one over `R₂` down to `R₁`,
on the same graph (`Truncation.upMap`, `Truncation.downMap`). The rays of an edge have colours of
`S`, so they are in both (`Truncation.edgeUp`, `Truncation.edgeDown`). The equations have the same
solutions and the same ports are linkable (`Truncation.upMap_sameSolutions`,
`Truncation.upMap_linkable_iff` and their duals), so correctness and saturation go both ways. The
two moves are inverse on classes (`Truncation.classUp`, `Truncation.classDown`,
`Truncation.classDown_classUp`, `Truncation.classUp_classDown`).

**Where it is used.** In the erasure of plain rays of the localised stellar model (#58, C3;
promotion package 3, layer 13a), `LocalisedStellar.PlainRayErasure` in `Experiments`. Plain rays
have no colour, so a constellation with its plain rays deleted is, for every selection, a
truncation of the same constellation with the plain rays of each star moved to its end.

This is implementation mathematics, not in the sources: they delete no rays from stars.

**Changes from the research proofs.** The sections `Loose`, `Truncation` and `Keeps` of the probe
`Probe/ResidualErasure.lean`, of branch `research/c3-v0-formula-associativity` at e950331 (the same
file at `research/c3-v0-profiles` 2a1c06f), with their statements, proofs and docstrings unchanged
but for the names: the probe's `LoosePortMap` is `PresentedDiagram.LoosePortMap`, and its
`Truncation`, with its lemmas, is `RawConstellation.Truncation`, in the library's namespace. Not
ported: `Truncation.supportBelow_iff`, which nothing uses. The probe's sorting of the rays and the
erasure itself are not here: they belong to `LocalisedStellar.PlainRayErasure`.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## A port map that keeps positions, with no condition on the number of rays -/

section Loose

variable {σ : Signature} {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- **A port map that keeps positions**: the library's `PresentedDiagram.PortMap` without its
condition that the stars at corresponding labels have as many rays. The new edges use the ports of
the old ones. -/
structure PresentedDiagram.LoosePortMap (δ : PresentedDiagram R S) (R' : RawConstellation σ)
    (S' : Bool → Nat → Prop) where
  /-- The new labels and edges. -/
  map : GraphHomomorphism R' S' δ.presentation.graph
  /-- An edge's left ray stays at its position. -/
  left_index : ∀ e, (map.edge e).left.index.val = (δ.presentation.map.edge e).left.index.val
  /-- And so does its right ray. -/
  right_index : ∀ e, (map.edge e).right.index.val = (δ.presentation.map.edge e).right.index.val

namespace PresentedDiagram.LoosePortMap

variable {δ : PresentedDiagram R S} (m : LoosePortMap δ R' S')

/-- The **diagram over `R'`**: the same graph, with the new labels and edges. -/
def diagram : PresentedDiagram R' S' where
  presentation := ⟨δ.presentation.graph, m.map⟩
  connected := δ.connected
  rayLinksSimple := by
    have hl : ∀ e, DiagramPresentation.leftPort ⟨δ.presentation.graph, m.map⟩ e =
        δ.presentation.leftPort e := fun e => congrArg (RayPort.mk _) (m.left_index e)
    have hr : ∀ e, DiagramPresentation.rightPort ⟨δ.presentation.graph, m.map⟩ e =
        δ.presentation.rightPort e := fun e => congrArg (RayPort.mk _) (m.right_index e)
    refine ⟨fun e => ?_, fun e f hef => ?_⟩
    · simp only [hl, hr]
      exact δ.rayLinksSimple.1 e
    · simp only [hl, hr]
      exact δ.rayLinksSimple.2 e f hef

theorem leftPort (e : Fin δ.presentation.graph.edgeCount) :
    (presentedDiagramOver m.diagram).diagram.presentation.leftPort e =
      (presentedDiagramOver δ).diagram.presentation.leftPort e :=
  congrArg (RayPort.mk _) (m.left_index e)

theorem rightPort (e : Fin δ.presentation.graph.edgeCount) :
    (presentedDiagramOver m.diagram).diagram.presentation.rightPort e =
      (presentedDiagramOver δ).diagram.presentation.rightPort e :=
  congrArg (RayPort.mk _) (m.right_index e)

theorem portUsedBy_iff (p : RayPort δ.presentation.graph)
    (e : Fin δ.presentation.graph.edgeCount) :
    PortUsedBy (presentedDiagramOver m.diagram) p e ↔ PortUsedBy (presentedDiagramOver δ) p e :=
  or_congr (by rw [m.leftPort e]; exact Iff.rfl) (by rw [m.rightPort e]; exact Iff.rfl)

theorem portIncident_iff (p : RayPort δ.presentation.graph) :
    PortIncident (presentedDiagramOver m.diagram) p ↔ PortIncident (presentedDiagramOver δ) p :=
  exists_congr fun e => m.portUsedBy_iff p e

theorem rayInjective_iff :
    DiagramRayInjective (presentedDiagramOver m.diagram) ↔
      DiagramRayInjective (presentedDiagramOver δ) :=
  forall_congr' fun p => forall_congr' fun e => forall_congr' fun f =>
    imp_congr (m.portUsedBy_iff p e) (imp_congr (m.portUsedBy_iff p f) Iff.rfl)

/-- The new diagram's equations **have the same solutions** as `δ`'s. -/
def SameSolutions : Prop :=
  ∀ (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (e : Fin δ.presentation.graph.edgeCount),
    ScopedEquation.Satisfied θ ((presentedDiagramOver m.diagram).underlyingEquation e) ↔
      ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e)

theorem correct_iff (hsol : m.SameSolutions) :
    (presentedDiagramOver m.diagram).correct2022 ↔ (presentedDiagramOver δ).correct2022 :=
  ⟨fun ⟨θ, hθ⟩ => ⟨θ, fun e => (hsol θ e).mp (hθ e)⟩,
    fun ⟨θ, hθ⟩ => ⟨θ, fun e => (hsol θ e).mpr (hθ e)⟩⟩

theorem saturated (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (hlink : ∀ p, ¬ PortIncident (presentedDiagramOver δ) p →
      (presentedDiagramOver m.diagram).Linkable p → (presentedDiagramOver δ).Linkable p) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver m.diagram),
      m.rayInjective_iff.mpr hi⟩ : RayInjectiveDiagram (quotientOfRaw R') S') :=
  (rayInjectiveSaturated_iff_not_linkable _ _).mpr fun p hp hl =>
    have hp' : ¬ PortIncident (presentedDiagramOver δ) p :=
      fun h => hp ((m.portIncident_iff p).mpr h)
    (rayInjectiveSaturated_iff_not_linkable _ hi).mp hsat p hp' (hlink p hp' hl)

theorem saturated_iff (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hlink : ∀ p, ¬ PortIncident (presentedDiagramOver δ) p →
      ((presentedDiagramOver m.diagram).Linkable p ↔ (presentedDiagramOver δ).Linkable p)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver m.diagram),
        m.rayInjective_iff.mpr hi⟩ : RayInjectiveDiagram (quotientOfRaw R') S') ↔
      RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw R) S) :=
  ⟨fun h => (rayInjectiveSaturated_iff_not_linkable _ hi).mpr fun p hp hl =>
      (rayInjectiveSaturated_iff_not_linkable _ _).mp h p
        (fun h' => hp ((m.portIncident_iff p).mp h')) ((hlink p hp).mpr hl),
    fun h => m.saturated hi h fun p hp => (hlink p hp).mp⟩

/-- **Isomorphic diagrams move to isomorphic diagrams**, when corresponding vertices get the same
new label. -/
def isomorphism {ε : PresentedDiagram R S}
    (f : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε))
    (m' : LoosePortMap ε R' S')
    (hlabel : ∀ v, m.map.vertex v = m'.map.vertex (f.vertex.forward v)) :
    DiagramOverIsomorphism (presentedDiagramOver m.diagram) (presentedDiagramOver m'.diagram) where
  vertex := f.vertex
  edge := f.edge
  starLabel := hlabel
  rayLink e := by
    rw [m.leftPort e, m.rightPort e, m'.leftPort (f.edge.forward e),
      m'.rightPort (f.edge.forward e)]
    exact f.rayLink e

/-- **Moving back gives the diagram back**, up to isomorphism. -/
def backIsomorphism (m' : LoosePortMap m.diagram R S)
    (hlabel : ∀ v, m'.map.vertex v = δ.presentation.map.vertex v) :
    DiagramOverIsomorphism (presentedDiagramOver m'.diagram) (presentedDiagramOver δ) where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel := hlabel
  rayLink e := by
    rw [m'.leftPort e, m'.rightPort e, m.leftPort e, m.rightPort e]
    exact SameUndirectedLink.refl _ _

end PresentedDiagram.LoosePortMap

end Loose

namespace RawConstellation

/-! ## Truncation: deleting rays that link with nothing, at the end of each star -/

section Truncation

variable {σ : Signature} {R₁ R₂ : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **`R₁` is `R₂` truncated for the selection `S`**: the same occurrences, the rays of `R₁` are
those of `R₂` at the same positions, and every ray of `R₂` with a colour of `S` is in `R₁`. -/
structure Truncation (R₁ R₂ : RawConstellation σ) (S : Bool → Nat → Prop) : Prop where
  occurs : ∀ k, (R₁ k).isSome = (R₂ k).isSome
  sub : ∀ {k p : Nat} {x : Term σ}, R₁.rayRef k p = some x → R₂.rayRef k p = some x
  back : ∀ {k p : Nat} {x : Term σ}, R₂.rayRef k p = some x → HasSelectedColour S x →
    R₁.rayRef k p = some x

variable (h : Truncation R₁ R₂ S)
include h

/-- An edge of the truncation, in the full constellation. -/
noncomputable def Truncation.edgeUp (d : DependencyEdge R₁ S) : DependencyEdge R₂ S where
  source := d.source
  target := d.target
  left := R₂.rayOfRef (h.sub d.left.rayRef_eq)
  right := R₂.rayOfRef (h.sub d.right.rayRef_eq)
  dual := by
    rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]
    exact d.dual

/-- An edge of the full constellation, in the truncation: both its rays have a colour of `S`. -/
noncomputable def Truncation.edgeDown (d : DependencyEdge R₂ S) : DependencyEdge R₁ S where
  source := d.source
  target := d.target
  left := R₁.rayOfRef (h.back d.left.rayRef_eq d.dual.1)
  right := R₁.rayOfRef (h.back d.right.rayRef_eq d.dual.2.1)
  dual := by
    rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]
    exact d.dual

/-- **A ray position is linkable in the truncation exactly when it is in the full
constellation.** -/
theorem Truncation.rayLinkableAt_iff {k pos : Nat} :
    R₁.RayLinkableAt S k pos ↔ R₂.RayLinkableAt S k pos := by
  constructor
  · rintro ⟨r, hr, k', s, hd⟩
    refine ⟨R₂.rayOfRef (h.sub r.rayRef_eq), (RawConstellation.rayOfRef_index _ _).trans hr, k',
      R₂.rayOfRef (h.sub s.rayRef_eq), ?_⟩
    rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]
    exact hd
  · rintro ⟨r, hr, k', s, hd⟩
    refine ⟨R₁.rayOfRef (h.back r.rayRef_eq hd.1), (RawConstellation.rayOfRef_index _ _).trans hr,
      k', R₁.rayOfRef (h.back s.rayRef_eq hd.2.1), ?_⟩
    rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]
    exact hd

/-- The port map of a diagram over the truncation into the full constellation. -/
noncomputable def Truncation.upMap (δ : PresentedDiagram R₁ S) : δ.LoosePortMap R₂ S where
  map :=
    { vertex := δ.presentation.map.vertex
      vertexDefined := fun v => by
        have hv := δ.presentation.map.vertexDefined v
        unfold Occurs at hv ⊢
        rw [← h.occurs]
        exact hv
      edge := fun e => h.edgeUp (δ.presentation.map.edge e)
      preservesSource := δ.presentation.map.preservesSource
      preservesTarget := δ.presentation.map.preservesTarget }
  left_index e :=
    RawConstellation.rayOfRef_index R₂ (h.sub (δ.presentation.map.edge e).left.rayRef_eq)
  right_index e :=
    RawConstellation.rayOfRef_index R₂ (h.sub (δ.presentation.map.edge e).right.rayRef_eq)

/-- The port map of a diagram over the full constellation into the truncation. -/
noncomputable def Truncation.downMap (δ : PresentedDiagram R₂ S) : δ.LoosePortMap R₁ S where
  map :=
    { vertex := δ.presentation.map.vertex
      vertexDefined := fun v => by
        have hv := δ.presentation.map.vertexDefined v
        unfold Occurs at hv ⊢
        rw [h.occurs]
        exact hv
      edge := fun e => h.edgeDown (δ.presentation.map.edge e)
      preservesSource := δ.presentation.map.preservesSource
      preservesTarget := δ.presentation.map.preservesTarget }
  left_index e := RawConstellation.rayOfRef_index R₁
    (h.back (δ.presentation.map.edge e).left.rayRef_eq (δ.presentation.map.edge e).dual.1)
  right_index e := RawConstellation.rayOfRef_index R₁
    (h.back (δ.presentation.map.edge e).right.rayRef_eq (δ.presentation.map.edge e).dual.2.1)

theorem Truncation.upMap_sameSolutions (δ : PresentedDiagram R₁ S) :
    (h.upMap δ).SameSolutions := fun θ e =>
  (SameLinkSolutions.of_underlying
    (congrArg Term.underlying
      (RawConstellation.rayOfRef_value R₂ (h.sub (δ.presentation.map.edge e).left.rayRef_eq)))
    (congrArg Term.underlying
      (RawConstellation.rayOfRef_value R₂ (h.sub (δ.presentation.map.edge e).right.rayRef_eq))))
    _ (δ.presentation.graph.source e) (δ.presentation.graph.target e) θ

theorem Truncation.downMap_sameSolutions (δ : PresentedDiagram R₂ S) :
    (h.downMap δ).SameSolutions := fun θ e =>
  (SameLinkSolutions.of_underlying
    (congrArg Term.underlying (RawConstellation.rayOfRef_value R₁
      (h.back (δ.presentation.map.edge e).left.rayRef_eq (δ.presentation.map.edge e).dual.1)))
    (congrArg Term.underlying (RawConstellation.rayOfRef_value R₁
      (h.back (δ.presentation.map.edge e).right.rayRef_eq (δ.presentation.map.edge e).dual.2.1))))
    _ (δ.presentation.graph.source e) (δ.presentation.graph.target e) θ

theorem Truncation.upMap_linkable_iff (δ : PresentedDiagram R₁ S)
    (p : RayPort δ.presentation.graph) :
    (presentedDiagramOver (h.upMap δ).diagram).Linkable p ↔
      (presentedDiagramOver δ).Linkable p :=
  (PresentedDiagram.linkable_iff (h.upMap δ).diagram p).trans
    (h.rayLinkableAt_iff.symm.trans (PresentedDiagram.linkable_iff δ p).symm)

theorem Truncation.downMap_linkable_iff (δ : PresentedDiagram R₂ S)
    (p : RayPort δ.presentation.graph) :
    (presentedDiagramOver (h.downMap δ).diagram).Linkable p ↔
      (presentedDiagramOver δ).Linkable p :=
  (PresentedDiagram.linkable_iff (h.downMap δ).diagram p).trans
    (h.rayLinkableAt_iff.trans (PresentedDiagram.linkable_iff δ p).symm)

/-- A **class of the truncation, in the full constellation**. -/
noncomputable def Truncation.classUp
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₁) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₂) S :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (h.upMap d.onRaw).diagram),
      (h.upMap d.onRaw).rayInjective_iff.mpr d.onRaw_rayInjective⟩,
    ((h.upMap d.onRaw).saturated_iff d.onRaw_rayInjective fun p _ =>
      h.upMap_linkable_iff d.onRaw p).mpr d.onRaw_saturated,
    ((h.upMap d.onRaw).correct_iff (h.upMap_sameSolutions d.onRaw)).mpr d.onRaw_correct⟩

/-- A **class of the full constellation, in the truncation**. -/
noncomputable def Truncation.classDown
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₂) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₁) S :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (h.downMap d.onRaw).diagram),
      (h.downMap d.onRaw).rayInjective_iff.mpr d.onRaw_rayInjective⟩,
    ((h.downMap d.onRaw).saturated_iff d.onRaw_rayInjective fun p _ =>
      h.downMap_linkable_iff d.onRaw p).mpr d.onRaw_saturated,
    ((h.downMap d.onRaw).correct_iff (h.downMap_sameSolutions d.onRaw)).mpr d.onRaw_correct⟩

theorem Truncation.classUp_class (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₁) S)
    (δ : PresentedDiagram R₁ S) (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val) :
    (h.classUp c).val.val = sourceDiagramOf (presentedDiagramOver (h.upMap δ).diagram) := by
  obtain ⟨j⟩ := Quotient.exact (c.onRaw_class.trans hδ.symm)
  exact sourceDiagram_eq_of_iso ((h.upMap c.onRaw).isomorphism j (h.upMap δ) j.starLabel)

theorem Truncation.classDown_class (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₂) S)
    (δ : PresentedDiagram R₂ S) (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val) :
    (h.classDown c).val.val = sourceDiagramOf (presentedDiagramOver (h.downMap δ).diagram) := by
  obtain ⟨j⟩ := Quotient.exact (c.onRaw_class.trans hδ.symm)
  exact sourceDiagram_eq_of_iso ((h.downMap c.onRaw).isomorphism j (h.downMap δ) j.starLabel)

theorem Truncation.classDown_classUp
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₁) S) :
    h.classDown (h.classUp d) = d :=
  Subtype.ext (Subtype.ext
    ((h.classDown_class (h.classUp d) (h.upMap d.onRaw).diagram rfl).trans
      ((sourceDiagram_eq_of_iso ((h.upMap d.onRaw).backIsomorphism
        (h.downMap (h.upMap d.onRaw).diagram) fun _ => rfl)).trans d.onRaw_class)))

theorem Truncation.classUp_classDown
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₂) S) :
    h.classUp (h.classDown d) = d :=
  Subtype.ext (Subtype.ext
    ((h.classUp_class (h.classDown d) (h.downMap d.onRaw).diagram rfl).trans
      ((sourceDiagram_eq_of_iso ((h.downMap d.onRaw).backIsomorphism
        (h.upMap (h.downMap d.onRaw).diagram) fun _ => rfl)).trans d.onRaw_class)))

/-- **The classes of a truncation and of the full constellation correspond one to one.** -/
noncomputable def Truncation.classBijection :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₁) S)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R₂) S) where
  forward := h.classUp
  backward := h.classDown
  leftInv := h.classDown_classUp
  rightInv := h.classUp_classDown

end Truncation

/-! ## What a truncation keeps -/

section Keeps

variable {σ : Signature} {R₁ R₂ : RawConstellation σ} {S : Bool → Nat → Prop}

theorem Truncation.singleClass_iff (h : Truncation R₁ R₂ S) :
    R₁.SingleClass S ↔ R₂.SingleClass S := by
  let b := h.classBijection
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨b.forward d, fun d' => by rw [← b.rightInv d', hd (b.backward d')]⟩
  · rintro ⟨d, hd⟩
    exact ⟨b.backward d, fun d' => by rw [← b.leftInv d', hd (b.forward d')]⟩

theorem Truncation.finiteClasses_iff (h : Truncation R₁ R₂ S) :
    R₁.FiniteClasses S ↔ R₂.FiniteClasses S := by
  let b := h.classBijection
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L.map b.forward, fun d => by rw [← b.rightInv d]; exact List.mem_map_of_mem (hL _)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L.map b.backward, fun d => by rw [← b.leftInv d]; exact List.mem_map_of_mem (hL _)⟩

theorem Truncation.atMostOnePartner_iff (h : Truncation R₁ R₂ S) :
    R₁.AtMostOnePartner S ↔ R₂.AtMostOnePartner S := by
  constructor
  · intro hone i j j' r s s' hs hs'
    have hr := h.back r.rayRef_eq hs.1
    have hs₁ := h.back s.rayRef_eq hs.2.1
    have hs₁' := h.back s'.rayRef_eq hs'.2.1
    obtain ⟨e₁, e₂⟩ := hone (R₁.rayOfRef hr) (R₁.rayOfRef hs₁) (R₁.rayOfRef hs₁')
      (by rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]; exact hs)
      (by rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]; exact hs')
    refine ⟨e₁, ?_⟩
    rw [RawConstellation.rayOfRef_index, RawConstellation.rayOfRef_index] at e₂
    exact e₂
  · intro hone i j j' r s s' hs hs'
    obtain ⟨e₁, e₂⟩ := hone (R₂.rayOfRef (h.sub r.rayRef_eq)) (R₂.rayOfRef (h.sub s.rayRef_eq))
      (R₂.rayOfRef (h.sub s'.rayRef_eq))
      (by rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]; exact hs)
      (by rw [RawConstellation.rayOfRef_value, RawConstellation.rayOfRef_value]; exact hs')
    refine ⟨e₁, ?_⟩
    rw [RawConstellation.rayOfRef_index, RawConstellation.rayOfRef_index] at e₂
    exact e₂

end Keeps

end RawConstellation

end TranscendentalSyntax.SourceStellar
