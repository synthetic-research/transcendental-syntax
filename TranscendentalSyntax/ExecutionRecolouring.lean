import TranscendentalSyntax.ExecutionConstellation
import TranscendentalSyntax.PartialExecutionSets

/-!
# Recolouring a constellation

Two raw constellations `R` and `R'`, with selections `S` and `S'`, **correspond link
for link** (`RawConstellation.LinkCorrespondence`) when:
- they have the same occurrences, with the same number of rays at each;
- two rays are dual for `S` in `R` exactly when the rays at the same positions are
  dual for `S'` in `R'`;
- linked rays keep the solutions of their equation (`SameLinkSolutions`): placed at
  any two vertices, the colour-erased equation between two linked rays of `R` has the
  same solutions as that between the rays of `R'` at the same positions.

A **recolouring** (`RawConstellation.Recolouring`) is such a correspondence in which
every ray that changes is linkable in `R` for `S`: it is dual to some ray of `R`.

- **Diagrams move across** (`PresentedDiagram.across`): the same graph, vertex labels
  and ray positions, each ray replaced by the ray of `R'` at its position
  (`IndexedRay.across`), with the duality proofs carried by the links. Isomorphic
  diagrams move to isomorphic ones (`DiagramOverIsomorphism.across`), and moving back
  gives the diagram back up to isomorphism (`PresentedDiagram.acrossBackIsomorphism`).
- **Ray-injectivity, correctness and saturation are kept**: the ports are the same,
  the underlying equations have the same solutions
  (`PresentedDiagram.across_satisfied_iff`), and a port is linkable in one exactly
  when it is in the other (`PresentedDiagram.across_linkable_iff`), so saturation
  agrees by #185's criterion (`PresentedDiagram.across_saturated_iff`).
- **So the correct saturated classes correspond one to one**
  (`RayInjectiveCorrectSaturatedDiagram.acrossBijection`).
- **Along a recolouring, corresponding classes have the same entry**
  (`rayInjectiveExecution_recolour`): in a saturated diagram no free port is
  linkable, so the ray at a free port does not change, and the outputs coincide,
  with the same principal solution. So the executions are equivalent presentations,
  through the class bijection, multiplicities included
  (`rayInjectiveExecutionRaw_recolour`), and have the same entries
  (`rayInjectiveExecutionEntries_recolour`).

Both relations are symmetric (`RawConstellation.LinkCorrespondence.symm`,
`RawConstellation.Recolouring.symm`). Classes are moved through their
representatives presented on the raw constellation itself
(`RayInjectiveCorrectSaturatedDiagram.onRaw`), as in `ExecutionUnion`. #191's
reselection, two selections giving the same links on one constellation, is the
recolouring that changes no ray (`RawConstellation.SameLinks.recolouring`).

**Solutions, not colour-erased terms.** `Term.underlying` keeps the name of a colour,
as a plain symbol, so renaming a colour changes the colour-erased terms. What
correctness and principal solutions see is the solutions of the links' equations,
and renaming the head symbol of both sides of an equation `f(t₁, …) = f(u₁, …)` keeps
them (`SameLinkSolutions.rename_head`). Equal colour-erased terms are a special case
(`SameLinkSolutions.of_underlying`).

**Without the linkability clause, entries can change**, though classes still
correspond: a ray that is free in a saturated diagram appears in its entry, colour
included. `[+c(X)]` and `[+e(X)]`, for `{±c}` and `{±e}`, correspond link for link,
as nothing is linkable in either, but the entries of their corresponding classes are
`[+c(X)]` and `[+e(X)]`, as `RecolouringExamples` (`Calibration`) shows. So the
clause cannot be dropped from the theorem. It is a sufficient condition, not a
description of the changes that keep entries: it asks for a link somewhere in `R`,
not in every diagram.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU` for
entries. New implementation mathematics, not in the sources. It is meant for ES2022
Lemma 4.18, whose proof uses "a colouring ϕ depending on whether the ray is related
to a cut or not". Coloured per cut, the cut being reduced would become selectable, so
that #191's partial execution could apply (#135). That needs the per-cut colouring
to be a recolouring of Def 4.17's translation: every dual pair corresponding, the
links' solutions kept, and every recoloured ray linkable. None of this is proved
here, nor any part of Lemma 4.18. The theorem also gives a route to #135's (P2),
partial execution with a second constellation whose rays share colours with the
first, wherever the signature has fresh colours.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Link solutions -/

section Solutions

/-- Two pairs of rays **have the same link solutions** when, placed at any two vertices,
the colour-erased equation between the first pair has the same solutions as that
between the second. -/
def SameLinkSolutions (r s r' s' : Term σ) : Prop :=
  ∀ (V : Type) (v w : V) (θ : V → Nat → ScopedTerm σ V),
    ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v (Term.underlying r),
        ScopedTerm.fromTerm w (Term.underlying s)⟩ ↔
      ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v (Term.underlying r'),
        ScopedTerm.fromTerm w (Term.underlying s')⟩

theorem SameLinkSolutions.symm {r s r' s' : Term σ} (h : SameLinkSolutions r s r' s') :
    SameLinkSolutions r' s' r s :=
  fun V v w θ => (h V v w θ).symm

/-- **Equal colour-erased terms have the same link solutions.** -/
theorem SameLinkSolutions.of_underlying {r s r' s' : Term σ}
    (hr : Term.underlying r = Term.underlying r') (hs : Term.underlying s = Term.underlying s') :
    SameLinkSolutions r s r' s' := by
  intro V v w θ
  rw [hr, hs]

/-- An equation between two terms with the same head symbol holds exactly when the
equations between their arguments do. -/
theorem ScopedEquation.satisfied_app_iff {ι : Type} {θ : ι → Nat → ScopedTerm σ ι}
    {hd : Head σ} {a b : Fin hd.arity → ScopedTerm σ ι} :
    ScopedEquation.Satisfied θ ⟨.app hd a, .app hd b⟩ ↔
      ∀ k, ScopedEquation.Satisfied θ ⟨a k, b k⟩ := by
  constructor
  · intro H k
    have H' : ScopedTerm.app hd (fun i => ScopedTerm.subst θ (a i)) =
        ScopedTerm.app hd (fun i => ScopedTerm.subst θ (b i)) := H
    exact congrFun (eq_of_heq (ScopedTerm.app.inj H').2) k
  · intro H
    show ScopedTerm.app hd (fun i => ScopedTerm.subst θ (a i)) =
      ScopedTerm.app hd (fun i => ScopedTerm.subst θ (b i))
    exact congrArg (ScopedTerm.app hd) (funext H)

/-- **Renaming the head symbol of both sides keeps the link solutions**: when the
colour-erased terms are `f(t₁, …)` and `f(u₁, …)`, and `g(t₁, …)` and `g(u₁, …)`
with the same arguments, the two equations have the same solutions. This is a colour
`f` renamed to `g` at the head of two linked rays, as in `+c.t` and `−c.u` becoming
`+e.t` and `−e.u`. -/
theorem SameLinkSolutions.rename_head {r s r' s' : Term σ} {f g : Nat}
    (hfg : σ.arity f = σ.arity g) {a b : Fin (σ.arity f) → Term σ}
    {a' b' : Fin (σ.arity g) → Term σ}
    (hr : Term.underlying r = .app (.plain f) a) (hs : Term.underlying s = .app (.plain f) b)
    (hr' : Term.underlying r' = .app (.plain g) a')
    (hs' : Term.underlying s' = .app (.plain g) b')
    (ha : ∀ k, a' (Fin.cast hfg k) = a k) (hb : ∀ k, b' (Fin.cast hfg k) = b k) :
    SameLinkSolutions r s r' s' := by
  intro V v w θ
  rw [hr, hs, hr', hs']
  refine ScopedEquation.satisfied_app_iff.trans
    (Iff.trans ?_ ScopedEquation.satisfied_app_iff.symm)
  constructor
  · intro H j
    have hj : j = Fin.cast hfg (Fin.cast hfg.symm j) := Fin.ext rfl
    have ha' : a' j = a (Fin.cast hfg.symm j) := (congrArg a' hj).trans (ha _)
    have hb' : b' j = b (Fin.cast hfg.symm j) := (congrArg b' hj).trans (hb _)
    show ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v (a' j), ScopedTerm.fromTerm w (b' j)⟩
    rw [ha', hb']
    exact H _
  · intro H k
    have h := H (Fin.cast hfg k)
    show ScopedEquation.Satisfied θ ⟨ScopedTerm.fromTerm v (a k), ScopedTerm.fromTerm w (b k)⟩
    rw [← ha k, ← hb k]
    exact h

end Solutions

/-! ## Correspondences and recolourings -/

section Correspondence

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- Two raw constellations **correspond link for link**, for the selections `S` on `R`
and `S'` on `R'`: the same occurrences with the same number of rays, rays at the same
positions dual in one exactly when they are in the other, and linked rays with the
same link solutions. -/
structure RawConstellation.LinkCorrespondence (R R' : RawConstellation σ)
    (S S' : Bool → Nat → Prop) : Prop where
  /-- The same occurrences, with the same number of rays at each. -/
  shape : ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst
  /-- The same links. -/
  dual_iff : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j) (r' : IndexedRay R' i)
    (s' : IndexedRay R' j), r.index.val = r'.index.val → s.index.val = s'.index.val →
    (Dual S r.value s.value ↔ Dual S' r'.value s'.value)
  /-- Linked rays keep the solutions of their equation. -/
  solutions : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j) (r' : IndexedRay R' i)
    (s' : IndexedRay R' j), r.index.val = r'.index.val → s.index.val = s'.index.val →
    Dual S r.value s.value → SameLinkSolutions r.value s.value r'.value s'.value

/-- A **recolouring** of `R` into `R'`, for the selections `S` on `R` and `S'` on `R'`:
a link-for-link correspondence in which every ray that changes is linkable in `R`. -/
structure RawConstellation.Recolouring (R R' : RawConstellation σ)
    (S S' : Bool → Nat → Prop) : Prop
    extends RawConstellation.LinkCorrespondence R R' S S' where
  /-- Every ray that changes is linkable in `R`. -/
  linkable_of_ne : ∀ {i : Nat} (r : IndexedRay R i) (r' : IndexedRay R' i),
    r.index.val = r'.index.val → r.value ≠ r'.value →
    ∃ (j : Nat) (s : IndexedRay R j), Dual S r.value s.value

/-- The occurrences of two constellations with the same shape are the same. -/
theorem RawConstellation.occurs_of_shape (h : ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst)
    {i : Nat} (hi : Occurs R i) : Occurs R' i := by
  unfold Occurs at hi ⊢
  cases hR : R' i with
  | none =>
      have h' := h i
      rw [hR] at h'
      cases hRi : R i with
      | none => rw [hRi] at hi; cases hi
      | some x => rw [hRi] at h'; cases h'
  | some _ => rfl

/-- The stars of two constellations with the same shape, at one occurrence, have the
same number of rays. -/
theorem RawConstellation.starAt_count_of_shape
    (h : ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst) (o : R.Occurrence)
    (o' : R'.Occurrence) (ho : o.val = o'.val) : (R.starAt o).1 = (R'.starAt o').1 := by
  have h1 : (R o.val).map Sigma.fst = some (R.starAt o).1 := by
    rw [Option.map_eq_some_iff]
    exact ⟨_, (Option.some_get o.property).symm, rfl⟩
  have h2 : (R' o'.val).map Sigma.fst = some (R'.starAt o').1 := by
    rw [Option.map_eq_some_iff]
    exact ⟨_, (Option.some_get o'.property).symm, rfl⟩
  have h3 := h o.val
  rw [ho] at h3
  rw [ho] at h1
  exact Option.some.inj (h1.symm.trans (h3.trans h2))

/-- The **ray of `R'` at the position of a ray of `R`**, for constellations with the
same number of rays at each index. -/
def IndexedRay.across (h : ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst) {i : Nat}
    (r : IndexedRay R i) : IndexedRay R' i :=
  R'.rayAt ⟨i, RawConstellation.occurs_of_shape h r.occurrence.property⟩
    ⟨r.index.val, by
      have hc := RawConstellation.starAt_count_of_shape h r.occurrence
        ⟨i, RawConstellation.occurs_of_shape h r.occurrence.property⟩ rfl
      rw [← hc, r.starAt_occurrence]
      exact r.index.isLt⟩

@[simp] theorem IndexedRay.across_index (h : ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst)
    {i : Nat} (r : IndexedRay R i) : (r.across h).index.val = r.index.val :=
  rfl

/-- **A link-for-link correspondence goes both ways.** -/
theorem RawConstellation.LinkCorrespondence.symm (h : R.LinkCorrespondence R' S S') :
    R'.LinkCorrespondence R S' S where
  shape i := (h.shape i).symm
  dual_iff r' s' r s hr hs := (h.dual_iff r s r' s' hr.symm hs.symm).symm
  solutions r' s' r s hr hs hd :=
    (h.solutions r s r' s' hr.symm hs.symm ((h.dual_iff r s r' s' hr.symm hs.symm).mpr hd)).symm

/-- **A recolouring goes both ways**: a ray that changes is linkable in `R'` too, by
the same links. -/
theorem RawConstellation.Recolouring.symm (h : R.Recolouring R' S S') :
    R'.Recolouring R S' S where
  toLinkCorrespondence := h.toLinkCorrespondence.symm
  linkable_of_ne r' r hr hne := by
    obtain ⟨j, s, hd⟩ := h.linkable_of_ne r r' hr.symm (fun he => hne he.symm)
    exact ⟨j, s.across h.shape, (h.dual_iff r s r' (s.across h.shape) hr.symm rfl).mp hd⟩

/-- **#191's reselection is a recolouring that changes no ray**: two selections giving
the same links on one constellation. -/
theorem RawConstellation.SameLinks.recolouring (h : R.SameLinks S S') :
    R.Recolouring R S S' where
  shape _ := rfl
  dual_iff r s r' s' hr hs := by
    rw [← IndexedRay.value_eq_of_position r r' hr, ← IndexedRay.value_eq_of_position s s' hs]
    exact h r s
  solutions r s r' s' hr hs _ := SameLinkSolutions.of_underlying
    (congrArg Term.underlying (IndexedRay.value_eq_of_position r r' hr))
    (congrArg Term.underlying (IndexedRay.value_eq_of_position s s' hs))
  linkable_of_ne r r' hr hne := absurd (IndexedRay.value_eq_of_position r r' hr) hne

/-- A **dependency edge, across**: the rays at the same positions, dual by the links. -/
def DependencyEdge.across (h : R.LinkCorrespondence R' S S') (d : DependencyEdge R S) :
    DependencyEdge R' S' where
  source := d.source
  target := d.target
  left := d.left.across h.shape
  right := d.right.across h.shape
  dual := (h.dual_iff d.left d.right _ _ rfl rfl).mp d.dual

/-- A **diagram, across**: the same graph, vertex labels and ray positions. -/
def PresentedDiagram.across (h : R.LinkCorrespondence R' S S') (δ : PresentedDiagram R S) :
    PresentedDiagram R' S' where
  presentation :=
    { graph := δ.presentation.graph
      map :=
        { vertex := δ.presentation.map.vertex
          vertexDefined := fun v =>
            RawConstellation.occurs_of_shape h.shape (δ.presentation.map.vertexDefined v)
          edge := fun e => (δ.presentation.map.edge e).across h
          preservesSource := δ.presentation.map.preservesSource
          preservesTarget := δ.presentation.map.preservesTarget } }
  connected := δ.connected
  rayLinksSimple := δ.rayLinksSimple

variable {h : R.LinkCorrespondence R' S S'} {δ : PresentedDiagram R S}

/-- **Moving across keeps ray-injectivity**: the ports are the same. -/
theorem PresentedDiagram.across_rayInjective_iff :
    DiagramRayInjective (presentedDiagramOver (δ.across h)) ↔
      DiagramRayInjective (presentedDiagramOver δ) :=
  Iff.rfl

/-- **And the ports that edges use.** -/
theorem PresentedDiagram.across_portIncident_iff (p : RayPort δ.presentation.graph) :
    PortIncident (presentedDiagramOver (δ.across h)) p ↔ PortIncident (presentedDiagramOver δ) p :=
  Iff.rfl

/-- **The underlying equations have the same solutions**: each is the equation of a
link. -/
theorem PresentedDiagram.across_satisfied_iff
    (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (e : Fin δ.presentation.graph.edgeCount) :
    ScopedEquation.Satisfied θ ((presentedDiagramOver (δ.across h)).underlyingEquation e) ↔
      ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e) :=
  (h.solutions (δ.presentation.map.edge e).left (δ.presentation.map.edge e).right
    ((δ.presentation.map.edge e).left.across h.shape)
    ((δ.presentation.map.edge e).right.across h.shape) rfl rfl
    (δ.presentation.map.edge e).dual _ (δ.presentation.graph.source e)
    (δ.presentation.graph.target e) θ).symm

/-- **So correctness is the same.** -/
theorem PresentedDiagram.across_correct_iff :
    (presentedDiagramOver (δ.across h)).correct2022 ↔ (presentedDiagramOver δ).correct2022 :=
  ⟨fun ⟨θ, hθ⟩ => ⟨θ, fun e =>
      (PresentedDiagram.across_satisfied_iff (h := h) θ e).mp (hθ e)⟩,
    fun ⟨θ, hθ⟩ => ⟨θ, fun e =>
      (PresentedDiagram.across_satisfied_iff (h := h) θ e).mpr (hθ e)⟩⟩

/-- **And the available ports**: the stars have the same number of rays. -/
theorem PresentedDiagram.across_portAvailable_iff (p : RayPort δ.presentation.graph) :
    PortAvailable (presentedDiagramOver (δ.across h)) p ↔
      PortAvailable (presentedDiagramOver δ) p := by
  refine (DiagramOver.portAvailable_iff (δ := presentedDiagramOver (δ.across h)) p).trans
    (Iff.trans ?_ (DiagramOver.portAvailable_iff (δ := presentedDiagramOver δ) p).symm)
  have hc : ((presentedDiagramOver (δ.across h)).raw.starAt
        (RawConstellation.PresentationEquiv.vertexOccurrence
          (presentedDiagramOver (δ.across h)).diagram.presentation.map p.vertex)).1 =
      ((presentedDiagramOver δ).raw.starAt
        (RawConstellation.PresentationEquiv.vertexOccurrence
          (presentedDiagramOver δ).diagram.presentation.map p.vertex)).1 :=
    (RawConstellation.starAt_count_of_shape h.shape _ _ rfl).symm
  rw [hc]

/-- **And the free ports.** -/
theorem PresentedDiagram.across_freePort_iff (p : RayPort δ.presentation.graph) :
    FreePort (presentedDiagramOver (δ.across h)) p ↔ FreePort (presentedDiagramOver δ) p :=
  and_congr (PresentedDiagram.across_portAvailable_iff p) Iff.rfl

/-- **A port is linkable in one exactly when it is in the other**: a link at the
port's ray in one constellation is a link at the ray at the same position in the
other. -/
theorem PresentedDiagram.across_linkable_iff (p : RayPort δ.presentation.graph) :
    (presentedDiagramOver (δ.across h)).Linkable p ↔ (presentedDiagramOver δ).Linkable p :=
  ⟨fun ⟨out, d, hd, hk⟩ => ⟨out, d.across h.symm, hd, hk⟩,
    fun ⟨out, d, hd, hk⟩ => ⟨out, d.across h, hd, hk⟩⟩

/-- **So saturation is the same**, by #185's criterion: it is the absence of a
linkable port that no edge uses. -/
theorem PresentedDiagram.across_saturated_iff (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (δ.across h)), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw R') S') ↔
      RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw R) S) :=
  (rayInjectiveSaturated_iff_not_linkable (presentedDiagramOver (δ.across h)) hi).trans
    ((forall_congr' fun p => imp_congr Iff.rfl
      (not_congr (PresentedDiagram.across_linkable_iff (h := h) p))).trans
      (rayInjectiveSaturated_iff_not_linkable (presentedDiagramOver δ) hi).symm)

end Correspondence

/-! ## Isomorphisms -/

section Isomorphisms

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- **Isomorphic diagrams move to isomorphic diagrams**, by the same bijections: an
isomorphism mentions only vertex labels and ray positions. -/
def DiagramOverIsomorphism.across (h : R.LinkCorrespondence R' S S')
    {δ ε : PresentedDiagram R S}
    (i : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε)) :
    DiagramOverIsomorphism (presentedDiagramOver (δ.across h))
      (presentedDiagramOver (ε.across h)) where
  vertex := i.vertex
  edge := i.edge
  starLabel := i.starLabel
  rayLink := i.rayLink

/-- **Moving back gives the diagram back**, up to isomorphism: the same graph, labels
and ray positions. -/
def PresentedDiagram.acrossBackIsomorphism (h : R.LinkCorrespondence R' S S')
    (δ : PresentedDiagram R S) :
    DiagramOverIsomorphism (presentedDiagramOver ((δ.across h).across h.symm))
      (presentedDiagramOver δ) where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel _ := rfl
  rayLink _ := SameUndirectedLink.refl _ _

end Isomorphisms

/-! ## Classes -/

section Classes

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- A **correct saturated class, across**: its representative on the raw
constellation, moved across. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.across (h : R.LinkCorrespondence R' S S')
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S' :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (d.onRaw.across h)), d.onRaw_rayInjective⟩,
    (PresentedDiagram.across_saturated_iff (h := h) d.onRaw_rayInjective).mpr d.onRaw_saturated,
    PresentedDiagram.across_correct_iff.mpr d.onRaw_correct⟩

/-- **The class across is that of any representative on the raw constellation, moved
across.** -/
theorem RayInjectiveCorrectSaturatedDiagram.across_class (h : R.LinkCorrespondence R' S S')
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) (δ : PresentedDiagram R S)
    (hδ : sourceDiagramOf (presentedDiagramOver δ) = c.val.val) :
    (c.across h).val.val = sourceDiagramOf (presentedDiagramOver (δ.across h)) := by
  obtain ⟨j⟩ := Quotient.exact (c.onRaw_class.trans hδ.symm)
  exact sourceDiagram_eq_of_iso (j.across h)

/-- **Moving a class across and back gives it back.** -/
theorem RayInjectiveCorrectSaturatedDiagram.across_across (h : R.LinkCorrespondence R' S S')
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    (d.across h).across h.symm = d :=
  Subtype.ext (Subtype.ext
    ((RayInjectiveCorrectSaturatedDiagram.across_class h.symm (d.across h)
        (d.onRaw.across h) rfl).trans
      ((sourceDiagram_eq_of_iso (d.onRaw.acrossBackIsomorphism h)).trans d.onRaw_class)))

/-- **The correct saturated classes of two constellations that correspond link for link
correspond one to one.** -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.acrossBijection
    (h : R.LinkCorrespondence R' S S') :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S') where
  forward := RayInjectiveCorrectSaturatedDiagram.across h
  backward := RayInjectiveCorrectSaturatedDiagram.across h.symm
  leftInv d := RayInjectiveCorrectSaturatedDiagram.across_across h d
  rightInv d := RayInjectiveCorrectSaturatedDiagram.across_across h.symm d

end Classes

/-! ## Entries and the execution -/

section Entries

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {h : R.Recolouring R' S S'}
  {δ : PresentedDiagram R S}

/-- **At a saturated diagram, the ray at a free port does not change**: the port is
not linkable, and every ray that changes is. -/
theorem PresentedDiagram.across_value_of_free (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (p : RayPort δ.presentation.graph) (hp : FreePort (presentedDiagramOver δ) p)
    (r : IndexedRay R (δ.presentation.map.vertex p.vertex)) (hr : r.index.val = p.position) :
    (r.across h.shape).value = r.value := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨j, s, hd⟩ := h.linkable_of_ne r (r.across h.shape) rfl (fun he => hne he.symm)
  exact (rayInjectiveSaturated_iff_not_linkable (presentedDiagramOver δ) hi).mp hsat p hp.2
    ⟨true, ⟨_, j, r, s, hd⟩, rfl, hr⟩

/-- **So a free port carries the same ray in a saturated diagram and in its
recolouring.** -/
theorem PresentedDiagram.across_freeRayTerm (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S))
    (p : RayPort δ.presentation.graph) (hp : FreePort (presentedDiagramOver δ) p)
    (hp' : FreePort (presentedDiagramOver (δ.across h.toLinkCorrespondence)) p) :
    (presentedDiagramOver (δ.across h.toLinkCorrespondence)).freeRayTerm ⟨p, hp'⟩ =
      (presentedDiagramOver δ).freeRayTerm ⟨p, hp⟩ := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort p hp.1
  rw [DiagramOver.freeRayTerm_witness
      (δ := presentedDiagramOver (δ.across h.toLinkCorrespondence))
      ⟨p, r.across h.shape, hr, hp'⟩,
    DiagramOver.freeRayTerm_witness (δ := presentedDiagramOver δ) ⟨p, r, hr, hp⟩]
  exact congrArg (ScopedTerm.fromTerm p.vertex)
    (PresentedDiagram.across_value_of_free (h := h) hi hsat p hp r hr)

/-- **A class and the class of a recoloured representative have the same entry**: a
principal solution of one is one of the other, since the equations have the same
solutions, and the free rays are the same. -/
theorem rayInjectiveExecution_recolour
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
    (hc : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    (c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S')
    (hc' : sourceDiagramOf (presentedDiagramOver (δ.across h.toLinkCorrespondence)) =
      c'.val.val) :
    rayInjectiveExecution hMGU c' = rayInjectiveExecution hMGU c := by
  have hcorrect : (presentedDiagramOver δ).correct2022 := by
    have h0 := c.property.2
    rw [← hc] at h0
    exact h0
  have hi : DiagramRayInjective (presentedDiagramOver δ) := by
    have h0 := c.val.property
    rw [← hc] at h0
    exact h0
  have hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw R) S) := by
    have hv : (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
        RayInjectiveDiagram (quotientOfRaw R) S) = c.val := Subtype.ext hc
    rw [hv]
    exact c.property.1
  obtain ⟨u⟩ :=
    (presentedDiagramOver δ).principalProblemSolution_exists_of_singleMGU hcorrect (hMGU _)
  let u' : (presentedDiagramOver (δ.across h.toLinkCorrespondence)).PrincipalProblemSolution :=
    ⟨u.substitution,
      fun e => (PresentedDiagram.across_satisfied_iff (h := h.toLinkCorrespondence) _ e).mpr
        (u.solves e),
      fun η hη => u.principal η fun e =>
        (PresentedDiagram.across_satisfied_iff (h := h.toLinkCorrespondence) η e).mp (hη e)⟩
  have hout : OutputEquivalent u'.actualisation u.actualisation :=
    ⟨{ forward := fun p => ⟨p.val,
          (PresentedDiagram.across_freePort_iff (h := h.toLinkCorrespondence) (δ := δ)
            p.val).mp p.property⟩
       backward := fun p => ⟨p.val,
          (PresentedDiagram.across_freePort_iff (h := h.toLinkCorrespondence) (δ := δ)
            p.val).mpr p.property⟩
       leftInv := fun _ => rfl
       rightInv := fun _ => rfl },
      ⟨fun v x => .var v x, fun p => (ScopedTerm.substAcross_var _).trans (congrArg
        (ScopedTerm.subst u.substitution)
          (PresentedDiagram.across_freeRayTerm (h := h) hi hsat p.val _ p.property))⟩,
      ⟨fun v x => .var v x, fun p => (ScopedTerm.substAcross_var _).trans (congrArg
        (ScopedTerm.subst u.substitution)
          (PresentedDiagram.across_freeRayTerm (h := h) hi hsat p.val p.property _).symm)⟩⟩
  rw [rayInjectiveExecution_eq hMGU
      (⟨presentedDiagramOver (δ.across h.toLinkCorrespondence), hc', u'⟩ : c'.Presentation),
    rayInjectiveExecution_eq hMGU (⟨presentedDiagramOver δ, hc, u⟩ : c.Presentation)]
  exact Quotient.sound (hout.variant.outputRawStar_variant _ _ _ _)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Along a recolouring, corresponding classes have the same entry.** -/
theorem rayInjectiveExecution_recolourClass (h : R.Recolouring R' S S')
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    rayInjectiveExecution hMGU (d.across h.toLinkCorrespondence) = rayInjectiveExecution hMGU d :=
  rayInjectiveExecution_recolour hMGU (h := h) (δ := d.onRaw) d d.onRaw_class
    (d.across h.toLinkCorrespondence) rfl

/-- **A recolouring gives equivalent executions**, multiplicities included:
corresponding classes, with equal entries (`RawConstellation.ofFamilyEquiv`). -/
noncomputable def rayInjectiveExecutionRaw_recolour (h : R.Recolouring R' S S') :
    (rayInjectiveExecutionRaw hMGU R S).PresentationEquiv (rayInjectiveExecutionRaw hMGU R' S') :=
  RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (RayInjectiveCorrectSaturatedDiagram.acrossBijection h.toLinkCorrespondence)
    fun d => Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans
      ((rayInjectiveExecution_recolourClass hMGU h d).symm.trans
        (UnorderedAlphaStar.rep_spec _).symm))

/-- **And the same sets of entries.** -/
theorem rayInjectiveExecutionEntries_recolour (h : R.Recolouring R' S S') :
    rayInjectiveExecutionEntries hMGU R S = rayInjectiveExecutionEntries hMGU R' S' :=
  funext fun _ => propext
    ⟨fun ⟨d, hd⟩ => ⟨d.across h.toLinkCorrespondence,
        (rayInjectiveExecution_recolourClass hMGU h d).trans hd⟩,
      fun ⟨d, hd⟩ => ⟨d.across h.symm.toLinkCorrespondence,
        (rayInjectiveExecution_recolourClass hMGU h.symm d).trans hd⟩⟩

end Entries

end TranscendentalSyntax.SourceStellar
