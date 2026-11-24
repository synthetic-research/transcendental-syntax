import Probe.ResidualDeletion

/-!
# Probe (research only, #58 C3): erasing the plain rays (R2, step 1)

`erasePlain Φ` (the `E Φ` of the brief) deletes the plain rays of every star of `Φ` and keeps every
star, including those that are left with no ray. Plain rays have no colour, so they never link. This
module shows that nothing the model observes sees them.

**The classes.** Deleting from each star rays that have no selected colour does not change the
correct saturated classes: for any `T`, those of `T ⊎ Φ` and of `T ⊎ E Φ` correspond one to one
(`classBijection_union_erasePlain`). The proof sorts each star, the kept rays first (`sortRays`, a
change of presentation, `sortRaysEquiv`), and then truncates (`Truncation`, `truncation_keepRays`):
the truncated constellation has the same occurrences, its rays are those at the same positions, and
every ray with a selected colour is kept (`Truncation.classBijection`). The library's
link-for-link correspondence needs the same number of rays at each star, which a deletion does not
keep, so the diagrams are moved by a port map without that condition (`LoosePortMap`), whose lemmas
are those of the library's `PresentedDiagram.PortMap`, which never use it for classes.

**What follows** (`E` = `erasePlain`). No hypothesis on `Φ` or `T`: plain rays are always located,
so locatedness holds for both or for neither.
- `universe_erasePlain_iff`, `universe_union_erasePlain_iff`, `singleClass_union_erasePlain_iff`:
  the universe and the number of classes are those of `E Φ`.
- `orthogonal_erasePlain_iff` (test first, the form of `placed`) and
  `orthogonal_erasePlain_iff_left` (`Orthogonal L Φ T ↔ Orthogonal L (E Φ) T`).
- `placed_erasePlain_iff`: `placed Θ Φ ↔ placed Θ (E Φ)`.
- Ray deletion at the cut (`dropRaysAt`, the policy of `Probe/ResidualDeletion.lean`) is closed:
  `E` of it is `E` of the frozen cut (`erasePlain_dropRaysAt`), so `cut_closure` transfers
  (`dropRays_cut_closure`); so does the staged cut (`dropRays_two_cuts_staged`), and the wired cut,
  a cut with the wiring and then with the second member, each stage deleting
  (`wiredPolicyCut`, `dropRays_wiredCut_mem`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; the ray-injective
execution of the main library. `hMGU` appears where an execution does.
-/

namespace TranscendentalSyntax.MLL.ProbeResidual

open SourceStellar LocalisedStellar ProbeFrozenCut

/-! ## A port map that keeps positions, with no condition on the number of rays -/

section Loose

variable {σ : Signature} {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- **A port map that keeps positions**: the library's `PresentedDiagram.PortMap` without its
condition that the stars at corresponding labels have as many rays. The new edges use the ports of
the old ones. -/
structure LoosePortMap (δ : PresentedDiagram R S) (R' : RawConstellation σ)
    (S' : Bool → Nat → Prop) where
  /-- The new labels and edges. -/
  map : GraphHomomorphism R' S' δ.presentation.graph
  /-- An edge's left ray stays at its position. -/
  left_index : ∀ e, (map.edge e).left.index.val = (δ.presentation.map.edge e).left.index.val
  /-- And so does its right ray. -/
  right_index : ∀ e, (map.edge e).right.index.val = (δ.presentation.map.edge e).right.index.val

namespace LoosePortMap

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

end LoosePortMap

end Loose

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
noncomputable def Truncation.upMap (δ : PresentedDiagram R₁ S) : LoosePortMap δ R₂ S where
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
noncomputable def Truncation.downMap (δ : PresentedDiagram R₂ S) : LoosePortMap δ R₁ S where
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

/-! ## Sorting the rays of each star, and deleting the last ones -/

section Sorting

/-- **`ofFn` is a map over the indices.** -/
theorem ofFn_eq_map_finRange {α : Type} {n : Nat} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]

/-- **The rays of a star given by a list.** -/
theorem rayRef_of_listStar {Φ : RawConstellation signature} {k : Nat} {l : List (Term signature)}
    (hk : Φ k = some (listStar l)) (p : Nat) : Φ.rayRef k p = l[p]? := by
  rw [rayRef_of_some hk]
  by_cases hp : p < l.length
  · rw [dite_eq_left (show p < (listStar l).1 from hp), List.getElem?_eq_getElem hp]
    rfl
  · rw [dite_eq_right (show ¬ p < (listStar l).1 from hp), List.getElem?_eq_none (by omega)]

open Classical in
/-- **A star with its rays sorted**: those that satisfy `P` first, in order, then the others. -/
noncomputable def sortRaysStar (P : Term signature → Prop) (s : RawStar signature) :
    RawStar signature :=
  listStar ((List.ofFn s.2).filter (fun t => decide (P t)) ++
    (List.ofFn s.2).filter (fun t => !decide (P t)))

/-- **Every star sorted.** -/
noncomputable def sortRays (P : Term signature → Prop) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  fun k => (Φ k).map (sortRaysStar P)

open Classical in
/-- **The kept rays' list.** -/
theorem keepRays_eq {P : Term signature → Prop} {Φ : RawConstellation signature} {k : Nat}
    {s : RawStar signature} (hk : Φ k = some s) :
    keepRays P Φ k = some (listStar ((List.ofFn s.2).filter (fun t => decide (P t)))) := by
  unfold keepRays
  rw [hk]
  rfl

theorem sortRays_eq {P : Term signature → Prop} {Φ : RawConstellation signature} {k : Nat}
    {s : RawStar signature} (hk : Φ k = some s) : sortRays P Φ k = some (sortRaysStar P s) := by
  unfold sortRays
  rw [hk]
  rfl

open Classical in
/-- **Keeping the rays that satisfy `P` truncates the sorted stars**, when the others have no colour
of `S`. -/
theorem truncation_keepRays {P : Term signature → Prop} {S : Bool → Nat → Prop}
    (hP : ∀ t, ¬ P t → ¬ HasSelectedColour S t) (Φ : RawConstellation signature) :
    Truncation (keepRays P Φ) (sortRays P Φ) S where
  occurs k := by
    unfold keepRays sortRays
    rw [Option.isSome_map, Option.isSome_map]
  sub {k p x} hx := by
    cases hk : Φ k with
    | none =>
        rw [TreeExecution.rayRef_of_none (by unfold keepRays; rw [hk]; rfl)] at hx
        cases hx
    | some s =>
        rw [rayRef_of_listStar (keepRays_eq hk)] at hx
        rw [rayRef_of_listStar (sortRays_eq hk), List.getElem?_append_left
          (List.getElem?_eq_some_iff.mp hx).1]
        exact hx
  back {k p x} hx hsel := by
    cases hk : Φ k with
    | none =>
        rw [TreeExecution.rayRef_of_none (by unfold sortRays; rw [hk]; rfl)] at hx
        cases hx
    | some s =>
        rw [rayRef_of_listStar (sortRays_eq hk)] at hx
        rw [rayRef_of_listStar (keepRays_eq hk)]
        by_cases hp : p < ((List.ofFn s.2).filter (fun t => decide (P t))).length
        · rwa [List.getElem?_append_left hp] at hx
        · exfalso
          rw [List.getElem?_append_right (by omega)] at hx
          have hmem := List.mem_of_getElem? hx
          have hnot := (List.mem_filter.mp hmem).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
          exact hP x hnot hsel

open Classical in
/-- The indices of a star, those whose ray satisfies `P` first. -/
noncomputable def sortOrder (P : Term signature → Prop) (s : RawStar signature) : List (Fin s.1) :=
  (List.finRange s.1).filter (fun q => decide (P (s.2 q))) ++
    (List.finRange s.1).filter (fun q => !decide (P (s.2 q)))

open Classical in
theorem map_sortOrder (P : Term signature → Prop) (s : RawStar signature) :
    (sortOrder P s).map s.2 = (List.ofFn s.2).filter (fun t => decide (P t)) ++
      (List.ofFn s.2).filter (fun t => !decide (P t)) := by
  unfold sortOrder
  rw [ofFn_eq_map_finRange, List.filter_map, List.filter_map, List.map_append]
  rfl

open Classical in
theorem mem_sortOrder (P : Term signature → Prop) (s : RawStar signature) (i : Fin s.1) :
    i ∈ sortOrder P s := by
  unfold sortOrder
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  by_cases h : P (s.2 i)
  · exact .inl ⟨List.mem_finRange i, decide_eq_true h⟩
  · exact .inr ⟨List.mem_finRange i, by simp [h]⟩

open Classical in
theorem nodup_sortOrder (P : Term signature → Prop) (s : RawStar signature) :
    (sortOrder P s).Nodup := by
  unfold sortOrder
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).sublist List.filter_sublist,
    (List.nodup_finRange _).sublist List.filter_sublist, fun a ha b hb hab => ?_⟩
  subst hab
  have h₁ := (List.mem_filter.mp ha).2
  have h₂ := (List.mem_filter.mp hb).2
  rw [h₁] at h₂
  exact absurd h₂ (by decide)

open Classical in
theorem length_sortRaysStar (P : Term signature → Prop) (s : RawStar signature) :
    (sortRaysStar P s).1 = (sortOrder P s).length := by
  show ((List.ofFn s.2).filter (fun t => decide (P t)) ++
    (List.ofFn s.2).filter (fun t => !decide (P t))).length = _
  rw [← map_sortOrder, List.length_map]

open Classical in
/-- **Sorting is a change of presentation of a star**: the identity on variables, and the
permutation of the rays given by the sorted indices. -/
noncomputable def sortVariantMap (P : Term signature → Prop) (s : RawStar signature) :
    s.VariantMap (sortRaysStar P s) where
  rays :=
    { forward := fun i => ⟨(sortOrder P s).idxOf i, by
        rw [length_sortRaysStar]
        exact List.idxOf_lt_length_iff.mpr (mem_sortOrder P s i)⟩
      backward := fun j => (sortOrder P s)[j.val]'(by rw [← length_sortRaysStar]; exact j.isLt)
      leftInv := fun i => List.getElem_idxOf _
      rightInv := fun j => Fin.ext ((nodup_sortOrder P s).idxOf_getElem _ _) }
  permutation := VariablePermutation.identity
  maps i := by
    have hl : (sortOrder P s).idxOf i < ((sortOrder P s).map s.2).length := by
      rw [List.length_map]
      exact List.idxOf_lt_length_iff.mpr (mem_sortOrder P s i)
    show Term.rename VariablePermutation.identity.forward (s.2 i) =
      ((List.ofFn s.2).filter (fun t => decide (P t)) ++
        (List.ofFn s.2).filter (fun t => !decide (P t)))[(sortOrder P s).idxOf i]'(by
          rw [← map_sortOrder]; exact hl)
    rw [show VariablePermutation.identity.forward = id from rfl, Term.rename_id,
      ← List.getElem_of_eq (map_sortOrder P s) hl, List.getElem_map, List.getElem_idxOf]

theorem starAt_sortRays (P : Term signature → Prop) (Φ : RawConstellation signature)
    (o : Φ.Occurrence) (h : (sortRays P Φ o.val).isSome) :
    (sortRays P Φ).starAt ⟨o.val, h⟩ = sortRaysStar P (Φ.starAt o) := by
  unfold RawConstellation.starAt sortRays
  exact Option.get_map

/-- **Sorting is a change of presentation.** -/
noncomputable def sortRaysEquiv (P : Term signature → Prop) (Φ : RawConstellation signature) :
    Φ.PresentationEquiv (sortRays P Φ) where
  occurrence :=
    { forward := fun o => ⟨o.val, by unfold sortRays; rw [Option.isSome_map]; exact o.property⟩
      backward := fun o => ⟨o.val, by
        have h := o.property
        unfold sortRays at h
        rwa [Option.isSome_map] at h⟩
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }
  star o := (sortVariantMap P (Φ.starAt o)).trans
    (RawStar.VariantMap.ofEq (starAt_sortRays P Φ o _).symm)

/-- **A union with a truncation is a truncation.** -/
theorem Truncation.disjointUnion_left {R₁ R₂ : RawConstellation signature}
    {S : Bool → Nat → Prop} (h : Truncation R₁ R₂ S) (T : RawConstellation signature) :
    Truncation (T.disjointUnion R₁) (T.disjointUnion R₂) S where
  occurs k := by
    unfold RawConstellation.disjointUnion
    split
    · rfl
    · exact h.occurs _
  sub {k p x} hx := by
    rw [RawConstellation.rayRef_disjointUnion] at hx ⊢
    split at hx
    · rename_i hk
      rw [ite_eq_left hk]
      exact hx
    · rename_i hk
      rw [ite_eq_right hk]
      exact h.sub hx
  back {k p x} hx hsel := by
    rw [RawConstellation.rayRef_disjointUnion] at hx ⊢
    split at hx
    · rename_i hk
      rw [ite_eq_left hk]
      exact hx
    · rename_i hk
      rw [ite_eq_right hk]
      exact h.back hx hsel

end Sorting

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

theorem Truncation.supportBelow_iff (h : Truncation R₁ R₂ S) {N : Nat} :
    R₁.SupportBelow N ↔ R₂.SupportBelow N :=
  ⟨fun hN i hi => hN i ((h.occurs i).trans hi), fun hN i hi => hN i ((h.occurs i).symm.trans hi)⟩

end Keeps

/-! ## Erasing the plain rays -/

section Erase

/-- **`E Φ`: the plain rays of every star deleted**, every star kept, including those that are left
with no ray. -/
noncomputable abbrev erasePlain (Φ : RawConstellation signature) : RawConstellation signature :=
  keepRays (fun t => ¬ PlainTerm t) Φ

/-- A deleted ray is plain, so it has no selected colour. -/
theorem not_selected_of_not_not_plain {S : Bool → Nat → Prop} :
    ∀ t : Term signature, ¬ ¬ PlainTerm t → ¬ HasSelectedColour S t :=
  fun _ h => PlainTerm.not_hasSelectedColour (Classical.not_not.mp h)

variable {S : Bool → Nat → Prop}

/-- **The classes of `T ⊎ Φ` and of `T ⊎ E Φ` correspond one to one.** -/
noncomputable def classBijection_union_erasePlain (T Φ : RawConstellation signature) :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (T.disjointUnion Φ)) S)
      (RayInjectiveCorrectSaturatedDiagram
        (quotientOfRaw (T.disjointUnion (erasePlain Φ))) S) :=
  (RayInjectiveCorrectSaturatedDiagram.transportBijection
    ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ))).trans
    (((truncation_keepRays not_selected_of_not_not_plain Φ).disjointUnion_left
      T).classBijection).symm

/-- The union with `E Φ` truncates the union with `Φ` sorted. -/
theorem truncation_union_erasePlain (T Φ : RawConstellation signature) :
    Truncation (T.disjointUnion (erasePlain Φ))
      (T.disjointUnion (sortRays (fun t => ¬ PlainTerm t) Φ)) S :=
  (truncation_keepRays not_selected_of_not_not_plain Φ).disjointUnion_left T

theorem singleClass_union_erasePlain_iff (T Φ : RawConstellation signature) :
    (T.disjointUnion Φ).SingleClass S ↔ (T.disjointUnion (erasePlain Φ)).SingleClass S := by
  rw [(truncation_union_erasePlain (S := S) T Φ).singleClass_iff]
  exact ⟨fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)),
    fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)).symm⟩

theorem finiteClasses_union_erasePlain_iff (T Φ : RawConstellation signature) :
    (T.disjointUnion Φ).FiniteClasses S ↔ (T.disjointUnion (erasePlain Φ)).FiniteClasses S := by
  rw [(truncation_union_erasePlain (S := S) T Φ).finiteClasses_iff]
  exact ⟨fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)),
    fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)).symm⟩

theorem atMostOnePartner_union_erasePlain_iff (T Φ : RawConstellation signature) :
    (T.disjointUnion Φ).AtMostOnePartner S ↔
      (T.disjointUnion (erasePlain Φ)).AtMostOnePartner S := by
  rw [(truncation_union_erasePlain (S := S) T Φ).atMostOnePartner_iff]
  exact ⟨fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)),
    fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)).symm⟩

theorem supportBelow_union_erasePlain_iff (T Φ : RawConstellation signature) {N : Nat} :
    (T.disjointUnion Φ).SupportBelow N ↔ (T.disjointUnion (erasePlain Φ)).SupportBelow N := by
  have hocc : ∀ k, ((T.disjointUnion (erasePlain Φ)) k).isSome = ((T.disjointUnion Φ) k).isSome :=
    fun k => by
      unfold RawConstellation.disjointUnion
      split
      · rfl
      · unfold erasePlain keepRays
        rw [Option.isSome_map]
  exact ⟨fun hN i hi => hN i ((hocc i) ▸ hi), fun hN i hi => hN i ((hocc i).symm ▸ hi)⟩

theorem located_union_erasePlain_iff (L : StableSite → Prop) (T Φ : RawConstellation signature) :
    Located L (T.disjointUnion Φ) ↔ Located L (T.disjointUnion (erasePlain Φ)) := by
  constructor
  · intro h k p x hx
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · rename_i hk
      exact h k p x (by rw [RawConstellation.rayRef_disjointUnion, ite_eq_left hk]; exact hx)
    · rename_i hk
      obtain ⟨-, q, hq⟩ := rayRef_keepRays hx
      exact h k q x (by rw [RawConstellation.rayRef_disjointUnion, ite_eq_right hk]; exact hq)
  · intro h k p x hx
    by_cases hpl : PlainTerm x
    · exact .inr hpl
    · rw [RawConstellation.rayRef_disjointUnion] at hx
      split at hx
      · rename_i hk
        exact h k p x (by rw [RawConstellation.rayRef_disjointUnion, ite_eq_left hk]; exact hx)
      · rename_i hk
        obtain ⟨p', hp'⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hx hpl
        exact h k p' x (by rw [RawConstellation.rayRef_disjointUnion, ite_eq_right hk]; exact hp')

/-- **The universe does not see the plain rays of a member of a union.** -/
theorem universe_union_erasePlain_iff (L : StableSite → Prop) (T Φ : RawConstellation signature) :
    Universe L (T.disjointUnion Φ) ↔ Universe L (T.disjointUnion (erasePlain Φ)) := by
  constructor
  · rintro ⟨⟨⟨N, hN⟩, hone, hf⟩, hloc⟩
    exact ⟨⟨⟨N, (supportBelow_union_erasePlain_iff T Φ).mp hN⟩,
      (atMostOnePartner_union_erasePlain_iff T Φ).mp hone,
      (finiteClasses_union_erasePlain_iff T Φ).mp hf⟩,
      (located_union_erasePlain_iff L T Φ).mp hloc⟩
  · rintro ⟨⟨⟨N, hN⟩, hone, hf⟩, hloc⟩
    exact ⟨⟨⟨N, (supportBelow_union_erasePlain_iff T Φ).mpr hN⟩,
      (atMostOnePartner_union_erasePlain_iff T Φ).mpr hone,
      (finiteClasses_union_erasePlain_iff T Φ).mpr hf⟩,
      (located_union_erasePlain_iff L T Φ).mpr hloc⟩

/-- **Orthogonality to any test does not see the plain rays**: the universe and the number of
classes are those of `E Φ`. Plain rays never link. -/
theorem orthogonal_erasePlain_iff (L : StableSite → Prop) (T Φ : RawConstellation signature) :
    Orthogonal L T Φ ↔ Orthogonal L T (erasePlain Φ) :=
  and_congr (universe_union_erasePlain_iff L T Φ) (singleClass_union_erasePlain_iff T Φ)

/-- **The same with `Φ` first**: `Orthogonal L Φ T ↔ Orthogonal L (E Φ) T`. -/
theorem orthogonal_erasePlain_iff_left (L : StableSite → Prop) (Φ T : RawConstellation signature) :
    Orthogonal L Φ T ↔ Orthogonal L (erasePlain Φ) T :=
  ⟨fun h => ((orthogonal_erasePlain_iff L T Φ).mp h.symm).symm,
    fun h => ((orthogonal_erasePlain_iff L T Φ).mpr h.symm).symm⟩

/-- **Nor does the universe.** -/
theorem universe_erasePlain_iff (L : StableSite → Prop) (Φ : RawConstellation signature) :
    Universe L Φ ↔ Universe L (erasePlain Φ) := by
  have e₁ := RawConstellation.disjointUnion_empty_left Φ
  have e₂ := RawConstellation.disjointUnion_empty_left (erasePlain Φ)
  constructor
  · intro h
    exact ((universe_union_erasePlain_iff L _ Φ).mp (h.of_equiv (fun _ h => h) e₁.symm)).of_equiv
      (fun _ h => h) e₂
  · intro h
    exact ((universe_union_erasePlain_iff L _ Φ).mpr (h.of_equiv (fun _ h => h) e₂.symm)).of_equiv
      (fun _ h => h) e₁

/-- **Membership does not see the plain rays**: `placed Θ Φ ↔ placed Θ (E Φ)`. -/
theorem placed_erasePlain_iff (Θ : Placement) (Φ : RawConstellation signature) :
    placed Θ Φ ↔ placed Θ (erasePlain Φ) :=
  and_congr (universe_erasePlain_iff _ Φ)
    (forall_congr' fun T => imp_congr Iff.rfl (orthogonal_erasePlain_iff _ T Φ))

end Erase

/-! ## Ray deletion: closure at one cut, at two staged cuts, and for the wired cut -/

section DropRays

open TreeExecution (siteColours freeze freezeRay contracted)

theorem ofFn_listStar (l : List (Term signature)) : List.ofFn (listStar l).2 = l :=
  List.ofFn_getElem

theorem ofFn_mapRays (f : Term signature → Term signature) (s : RawStar signature) :
    List.ofFn (s.mapRays f).2 = (List.ofFn s.2).map f := by
  rw [List.map_ofFn]
  rfl

/-- `decide` against whichever instance a filter carries. -/
theorem decide_iff_of_instance {p : Prop} (inst : Decidable p) : @decide p inst = true ↔ p :=
  decide_eq_true_iff

/-- Freezing and then deleting the plain rays deletes the rays at the cut and the plain ones. The
filters are given as Boolean tests, so that any decidability instance fits. -/
theorem filter_map_freezeRay (L : StableSite → Prop) {p q : Term signature → Bool}
    (hp : ∀ t, p t = true ↔ ¬ PlainTerm t)
    (hq : ∀ t, q t = true ↔ ¬ HasSelectedColour (siteColours L) t) (l : List (Term signature)) :
    (l.map (freezeRay L)).filter p = (l.filter q).filter p := by
  induction l with
  | nil => rfl
  | cons t l ih =>
      by_cases hs : HasSelectedColour (siteColours L) t
      · rw [List.map_cons, TreeExecution.freezeRay_of_sel hs, List.filter_cons_of_neg
          (fun h => (hp _).mp h (PlainTerm.underlying_is_plain t)), ih,
          List.filter_cons_of_neg (fun h => (hq t).mp h hs)]
      · rw [List.map_cons, TreeExecution.freezeRay_of_not hs,
          List.filter_cons_of_pos ((hq t).mpr hs)]
        by_cases hpl : PlainTerm t
        · rw [List.filter_cons_of_neg (fun h => (hp t).mp h hpl), List.filter_cons_of_neg
            (fun h => (hp t).mp h hpl), ih]
        · rw [List.filter_cons_of_pos ((hp t).mpr hpl), List.filter_cons_of_pos
            ((hp t).mpr hpl), ih]

/-- **`E (dropRaysAt L R) = E (freeze L R)`**: deleting the rays with a colour of `L` and freezing
them leave the same constellation once the plain rays are erased, star for star. -/
theorem erasePlain_dropRaysAt (L : StableSite → Prop) (R : RawConstellation signature) :
    erasePlain (dropRaysAt L R) = erasePlain (freeze L R) := by
  funext k
  show ((R k).map _).map _ = ((R k).map _).map _
  cases R k with
  | none => rfl
  | some s =>
      simp only [Option.map_some]
      rw [ofFn_listStar, ofFn_mapRays]
      congr 2
      refine (filter_map_freezeRay L ?_ ?_ _).symm <;> exact fun _ => decide_iff_of_instance _

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The closure of ray deletion at one cut**, in the form of `cut_closure`: for a member `Φ` of
`⊢ A, Γ` and a member `Ψ` of `⊢ A^⊥, Δ` (one address for `A` and `A^⊥`), the three placements
apart, under `hMGU`, the contraction of `Φ ⊎ Ψ` at the sites of `A` with the rays left at the cut
deleted is a member of `⊢ Γ, Δ`. Membership does not see plain rays, and the two policies leave the
same constellation once they are erased (`erasePlain_dropRaysAt`). -/
theorem dropRays_cut_closure {A : Formula} {w : SequentVertex} {Γ Δ : Placement}
    (hapΦ : PlacedApart ((A, w) :: Γ)) (hapΨ : PlacedApart ((A.dual, w) :: Δ))
    (hap : PlacedApart (Γ ++ Δ)) {Φ Ψ : RawConstellation signature}
    (hΦ : placed ((A, w) :: Γ) Φ) (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    placed (Γ ++ Δ) (policyCut hMGU dropRaysAt (formulaSites A w) Φ Ψ) := by
  rw [placed_erasePlain_iff, erasePlain_dropRaysAt, ← placed_erasePlain_iff]
  exact cut_closure hMGU hapΦ hapΨ hap hΦ hΨ

/-- **The staged cut with ray deletion at each stage**: the cut at `A` of `Φ` and `Ψ`, then at `B`
with `Ω`, each deleting the rays left at its cut, lies in `⊢ Γ, Δ', Δ`. The proof of
`two_cuts_staged`, with `dropRays_cut_closure` at each stage. -/
theorem dropRays_two_cuts_staged {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement}
    (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    placed (Γ ++ (Δ' ++ Δ)) (policyCut hMGU dropRaysAt (formulaSites B v)
      (policyCut hMGU dropRaysAt (formulaSites A w) Φ Ψ) Ω) := by
  have I := cutInterface hap
  have hBΓΔ' : PlacedApart ((B, v) :: (Γ ++ Δ')) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_append]
    exact .cons w (.cons_cons v ((List.Sublist.refl _).append
      (List.sublist_append_left _ _)))) hap
  have hΓBΔ' : PlacedApart (Γ ++ (B, v) :: Δ') := placedApart_perm List.perm_middle.symm hBΓΔ'
  have h₁ : placed (Γ ++ (B, v) :: Δ') (policyCut hMGU dropRaysAt (formulaSites A w) Φ Ψ) :=
    dropRays_cut_closure hMGU (Γ := Γ) (Δ := (B, v) :: Δ') I.hΦ I.hΨ hΓBΔ' hΦ hΨ
  have h₂ : placed ((B, v) :: (Γ ++ Δ')) (policyCut hMGU dropRaysAt (formulaSites A w) Φ Ψ) :=
    placed_perm List.perm_middle h₁
  have hap' : PlacedApart ((Γ ++ Δ') ++ Δ) := by rw [List.append_assoc]; exact I.hΓΔ
  have h₃ := dropRays_cut_closure hMGU (Γ := Γ ++ Δ') (Δ := Δ) hBΓΔ' I.hΩ hap' h₂ hΩ
  rw [List.append_assoc] at h₃
  exact h₃

/-- **The wired cut under a residual policy `P`**: `X` cut with the wiring at the sites of `A` at
`w`, then with `Y` at those of `A` at `w'`, each stage under `P`. With `P = freeze` it is the
reference wired cut (`wiredPolicyCut_freeze`). -/
noncomputable abbrev wiredPolicyCut
    (P : (StableSite → Prop) → RawConstellation signature → RawConstellation signature)
    (A : Formula) (w w' : SequentVertex) (X Y : RawConstellation signature) :
    RawConstellation signature :=
  policyCut hMGU P (formulaSites A w') (policyCut hMGU P (formulaSites A w) X (wiring A w w')) Y

theorem wiredPolicyCut_freeze (A : Formula) (w w' : SequentVertex)
    (X Y : RawConstellation signature) :
    wiredPolicyCut hMGU freeze A w w' X Y = wiredCut hMGU A w w' X Y := rfl

/-- **The closure of the wired cut with ray deletion at each stage**: for `X` with `A` at `w` and
contexts `Γ`, and `Y` with `A^⊥` at `w'` and contexts `Δ₀`, all apart, the wired cut that deletes
the rays left at each cut lies in `⊢ Γ, Δ₀`. The proof of `wiredCut_mem`. -/
theorem dropRays_wiredCut_mem {A : Formula} {w w' : SequentVertex} {Γ Δ₀ : Placement}
    (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ₀)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ₀) Y) :
    placed (Γ ++ Δ₀) (wiredPolicyCut hMGU dropRaysAt A w w' X Y) := by
  have h := dropRays_two_cuts_staged hMGU (Δ' := []) (by rw [List.nil_append]; exact hap) hX
    (placed_wiring hap) hY
  rwa [List.nil_append] at h

end DropRays

end TranscendentalSyntax.MLL.ProbeResidual
