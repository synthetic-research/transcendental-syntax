import TranscendentalSyntax.DiagramCodes
import TranscendentalSyntax.DiagramGluing
import TranscendentalSyntax.PresentationExecution

/-!
# The execution as a constellation

#135, gate 4. The ray-injective execution (`rayInjectiveExecution`, ES2022
Def 2.27 and thesis §49.42 on the ray-injective domain) is a family indexed by the
correct saturated classes, with entries up to α and reindexing
(`UnorderedAlphaStar`). ES2022 Lemma 3.17, Thm 3.18 and Def 5.1 use it as a
constellation, and #135 decided to give it one as a chosen presentation.

A family of raw stars becomes a raw constellation by placing each star at a
number (`RawConstellation.ofFamily`). The numbering must be injective for the
occurrences to be the family's indices (`RawConstellation.ofFamilyOccurrences`):
otherwise stars that share a number are lost. Two families numbered injectively
and related by a bijection of their indices and variants of their stars give
equivalent presentations (`RawConstellation.ofFamilyEquiv`, #155). The execution
is placed at the classes' codes (`DiagramCodes`), with a chosen raw star for each
entry (`rayInjectiveExecutionRaw`, `rayInjectiveExecutionConstellation`):
- its occurrences are exactly the correct saturated classes
  (`rayInjectiveExecutionRaw_occurrences`), so classes with equal entries are
  different occurrences, and thesis §52.3's multiplicity is kept;
- its star at each occurrence presents that class's entry
  (`rayInjectiveExecutionRaw_starAt`);
- **any other numbering of the classes, and any other raw stars for the entries,
  give an equivalent presentation**
  (`rayInjectiveExecutionRaw_presentationEquivalent_of`);
- **equivalent presentations of the input give equivalent presentations of the
  execution** (`rayInjectiveExecutionConstellation_presentationEquivalent`), by
  gate 3; in particular two raw presentations of one constellation do
  (`rayInjectiveExecutionConstellation_presentationEquivalent_of_eq`).

A class can be presented on the raw constellation itself, by a chosen
representative renamed onto it (`RayInjectiveCorrectSaturatedDiagram.onRaw`, with
its class, ray-injectivity, correctness and saturation; from #189).

So the execution as a constellation is defined up to the equivalence of gate 1,
and does not depend on the choices made to build it. Not here: composition
(Lemma 3.17, Thm 3.18, Def 3.15), which is gate 5.

**Maps that keep the ports** (`PresentedDiagram.PortMap`). The transports of
executions along a relabelling (`ExecutionUnion`), a link-for-link correspondence
(`ExecutionRecolouring`) and a split (`ExecutionSplitting`) move a diagram to another
raw constellation on the same graph: each vertex gets a new label, at a star with as
many rays, and each edge a new dependency edge, with its rays at the same positions.
The moved diagram (`PresentedDiagram.PortMap.diagram`) is connected with simple ray
links, and its ray-injectivity, its ports that edges use and its available and free
ports are those of the original (`PortMap.rayInjective_iff`, `PortMap.portIncident_iff`,
`PortMap.portAvailable_iff`, `PortMap.freePort_iff`). The rest is stated once, for what
the map keeps:
- saturation, by #185's criterion, when a port that no edge uses is linkable in the
  moved diagram only if it is in the original (`PortMap.saturated`), or exactly when
  (`PortMap.saturated_iff`);
- isomorphisms, when corresponding vertices get the same labels
  (`PortMap.isomorphism`), and a map back that restores the labels
  (`PortMap.backIsomorphism`);
- correctness and principal solutions, when the equations have the same solutions
  (`PortMap.SameSolutions`, `PortMap.correct_iff`, `PortMap.principalProblemSolution`,
  and back, `PortMap.principalProblemSolutionBack`, moved here from
  `StagedExecutionContraction` by #58 record 7540818610);
- entries: a class and the class of a representative moved by a port map have the
  same entry when principal solutions correspond and actualise each free ray alike
  (`rayInjectiveExecution_portMap`), as they do when the equations have the same
  solutions and the free rays the same values
  (`rayInjectiveExecution_portMap_of_solutions`);
- larger selections and the way back, moved here from the hiding-adequacy stack
  (PRs 598 to 606) by #58 record 7552934197: a port map for a larger selection
  (`PortMap.mono`, from `EnrichedExecutionExpansion`); a diagram for `S₀` is one
  for any larger selection, by the port map that keeps its graph, labels and rays
  (`PresentedDiagram.monoMap`, `PresentedDiagram.mono`), and isomorphisms move with
  it (`DiagramOverIsomorphism.mono`), from `EnrichedExecutionRoundTrip`; and
  diagrams moved by port maps that are isomorphic come from isomorphic diagrams,
  when corresponding vertices had the same old label (`PortMap.isomorphismBack`,
  the converse of `PortMap.isomorphism`, from `EnrichedExecutionRigidity`). None
  depends on `Classical.choice`.
This is implementation mathematics, not in the sources.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- A variant, as data. -/
noncomputable def RawStar.Variant.toVariantMap {a b : RawStar σ} (h : a.Variant b) :
    a.VariantMap b :=
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose_spec (Classical.choose_spec h)⟩

/-- A chosen raw star presenting a star up to α and reindexing. -/
noncomputable def UnorderedAlphaStar.rep (s : UnorderedAlphaStar σ) : RawStar σ :=
  Classical.choose (Quotient.exists_rep s)

theorem UnorderedAlphaStar.rep_spec (s : UnorderedAlphaStar σ) :
    (Quotient.mk _ s.rep : UnorderedAlphaStar σ) = s :=
  Classical.choose_spec (Quotient.exists_rep s)

/-! ## A family of stars as a constellation -/

section Family

variable {ι κ : Type}

open Classical in
/-- A **family of raw stars placed in a constellation**: the star of `i` at the
number `code i`, and no star elsewhere. Only an injective numbering keeps the
family: if two indices share a number, the star of one of them is chosen there
and the others are lost. So the occurrences and the equivalences below assume
`Function.Injective code`. -/
noncomputable def RawConstellation.ofFamily (code : ι → Nat) (star : ι → RawStar σ) :
    RawConstellation σ :=
  fun k => if h : ∃ i, code i = k then some (star (Classical.choose h)) else none

private theorem ofFamily_exists {code : ι → Nat} {star : ι → RawStar σ} {k : Nat}
    (h : (RawConstellation.ofFamily code star k).isSome) : ∃ i, code i = k := by
  by_cases hex : ∃ i, code i = k
  · exact hex
  · simp [RawConstellation.ofFamily, hex] at h

/-- The index placed at an occurrence. -/
noncomputable def RawConstellation.ofFamilyIndex {code : ι → Nat} {star : ι → RawStar σ}
    (o : (RawConstellation.ofFamily code star).Occurrence) : ι :=
  Classical.choose (ofFamily_exists o.property)

theorem RawConstellation.ofFamilyIndex_code {code : ι → Nat} {star : ι → RawStar σ}
    (o : (RawConstellation.ofFamily code star).Occurrence) :
    code (RawConstellation.ofFamilyIndex o) = o.val :=
  Classical.choose_spec (ofFamily_exists o.property)

private theorem ofFamily_eq {code : ι → Nat} {star : ι → RawStar σ}
    (o : (RawConstellation.ofFamily code star).Occurrence) :
    RawConstellation.ofFamily code star o.val = some (star (RawConstellation.ofFamilyIndex o)) := by
  unfold RawConstellation.ofFamily
  rw [dite_eq_left (ofFamily_exists o.property)]
  rfl

/-- The star at an occurrence is the star of its index. -/
theorem RawConstellation.ofFamily_starAt {code : ι → Nat} {star : ι → RawStar σ}
    (o : (RawConstellation.ofFamily code star).Occurrence) :
    (RawConstellation.ofFamily code star).starAt o = star (RawConstellation.ofFamilyIndex o) :=
  Option.get_of_eq_some _ (ofFamily_eq o)

private theorem ofFamily_isSome {code : ι → Nat} {star : ι → RawStar σ} (i : ι) :
    (RawConstellation.ofFamily code star (code i)).isSome := by
  unfold RawConstellation.ofFamily
  rw [dite_eq_left ⟨i, rfl⟩]
  rfl

/-- **The occurrences are the indices**, when the numbering is injective. -/
noncomputable def RawConstellation.ofFamilyOccurrences {code : ι → Nat}
    (hc : Function.Injective code) (star : ι → RawStar σ) :
    IndexBijection (RawConstellation.ofFamily code star).Occurrence ι where
  forward := RawConstellation.ofFamilyIndex
  backward i := ⟨code i, ofFamily_isSome i⟩
  leftInv o := Subtype.ext (RawConstellation.ofFamilyIndex_code o)
  rightInv i := hc (RawConstellation.ofFamilyIndex_code ⟨code i, ofFamily_isSome i⟩)

/-- **Families related by a bijection of their indices and variants of their
stars give equivalent presentations.** -/
noncomputable def RawConstellation.ofFamilyEquiv {code : ι → Nat} {code' : κ → Nat}
    (hc : Function.Injective code) (hc' : Function.Injective code')
    {star : ι → RawStar σ} {star' : κ → RawStar σ} (b : IndexBijection ι κ)
    (hv : ∀ i, (star i).Variant (star' (b.forward i))) :
    (RawConstellation.ofFamily code star).PresentationEquiv (RawConstellation.ofFamily code' star') where
  occurrence := ((RawConstellation.ofFamilyOccurrences hc star).trans b).trans
    (RawConstellation.ofFamilyOccurrences hc' star').symm
  star o := (RawStar.VariantMap.ofEq (RawConstellation.ofFamily_starAt o)).trans
    ((hv _).toVariantMap.trans (RawStar.VariantMap.ofEq
      ((RawConstellation.ofFamily_starAt _).trans (congrArg star'
        ((RawConstellation.ofFamilyOccurrences hc' star').rightInv _))).symm))

end Family

/-! ## Classes on the raw constellation -/

section OnRaw

variable {R : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **A class, presented on the raw constellation**: a chosen representative,
renamed onto it. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.onRaw
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) : PresentedDiagram R S :=
  D.val.val.rep.onRaw

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_class
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    sourceDiagramOf (presentedDiagramOver D.onRaw) = D.val.val :=
  (DiagramOver.onRaw_class _).trans (SourceDiagram.rep_class _)

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_rayInjective
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    DiagramRayInjective (presentedDiagramOver D.onRaw) :=
  D.rayInjective_of_class D.onRaw_class

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_correct
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    (presentedDiagramOver D.onRaw).correct2022 :=
  D.correct_of_class D.onRaw_class

theorem RayInjectiveCorrectSaturatedDiagram.onRaw_saturated
    (D : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver D.onRaw),
      D.onRaw_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw R) S) :=
  D.saturated_of_class D.onRaw_class

end OnRaw

/-! ## Maps that keep the ports -/

section PortMaps

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- A **port map** of a diagram `δ` over `R` into the raw constellation `R'`, for the
selection `S'`: on the same graph, each vertex gets a new label, at a star of `R'` with
as many rays as the star at its old one, and each edge a dependency edge of `R'` between
the new labels of its ends, with its two rays at the positions of the old edge's rays.
So the ports, a vertex with a ray position, stay: a port is available in the new diagram
exactly when it is in `δ`, and the edges use the same ports. -/
structure PresentedDiagram.PortMap (δ : PresentedDiagram R S) (R' : RawConstellation σ)
    (S' : Bool → Nat → Prop) where
  /-- The new labels and edges. -/
  map : GraphHomomorphism R' S' δ.presentation.graph
  /-- The star at a new label has as many rays as the star at the old one. -/
  shape : ∀ v,
    (R (δ.presentation.map.vertex v)).map Sigma.fst = (R' (map.vertex v)).map Sigma.fst
  /-- An edge's left ray stays at its position. -/
  left_index : ∀ e, (map.edge e).left.index.val = (δ.presentation.map.edge e).left.index.val
  /-- And so does its right ray. -/
  right_index : ∀ e, (map.edge e).right.index.val = (δ.presentation.map.edge e).right.index.val

namespace PresentedDiagram.PortMap

variable {δ : PresentedDiagram R S} (m : δ.PortMap R' S')

/-- The **diagram over `R'`** that `m` moves `δ` to: the same graph, with the new labels
and edges. It is connected, as `δ` is, and its ray links are simple, since its edges use
the ports that `δ`'s do. -/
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

/-- **The new edges use the ports that the old ones use.** -/
theorem leftPort (e : Fin δ.presentation.graph.edgeCount) :
    (presentedDiagramOver m.diagram).diagram.presentation.leftPort e =
      (presentedDiagramOver δ).diagram.presentation.leftPort e :=
  congrArg (RayPort.mk _) (m.left_index e)

theorem rightPort (e : Fin δ.presentation.graph.edgeCount) :
    (presentedDiagramOver m.diagram).diagram.presentation.rightPort e =
      (presentedDiagramOver δ).diagram.presentation.rightPort e :=
  congrArg (RayPort.mk _) (m.right_index e)

/-- **An edge uses the same ports in the new diagram.** -/
theorem portUsedBy_iff (p : RayPort δ.presentation.graph)
    (e : Fin δ.presentation.graph.edgeCount) :
    PortUsedBy (presentedDiagramOver m.diagram) p e ↔ PortUsedBy (presentedDiagramOver δ) p e :=
  or_congr (by rw [m.leftPort e]; exact Iff.rfl) (by rw [m.rightPort e]; exact Iff.rfl)

/-- **So the ports that edges use are the same.** -/
theorem portIncident_iff (p : RayPort δ.presentation.graph) :
    PortIncident (presentedDiagramOver m.diagram) p ↔ PortIncident (presentedDiagramOver δ) p :=
  exists_congr fun e => m.portUsedBy_iff p e

/-- **And so is ray-injectivity.** -/
theorem rayInjective_iff :
    DiagramRayInjective (presentedDiagramOver m.diagram) ↔
      DiagramRayInjective (presentedDiagramOver δ) :=
  forall_congr' fun p => forall_congr' fun e => forall_congr' fun f =>
    imp_congr (m.portUsedBy_iff p e) (imp_congr (m.portUsedBy_iff p f) Iff.rfl)

/-- **The available ports are the same**: the stars at the new labels have as many rays as
those at the old ones. -/
theorem portAvailable_iff (p : RayPort δ.presentation.graph) :
    PortAvailable (presentedDiagramOver m.diagram) p ↔
      PortAvailable (presentedDiagramOver δ) p := by
  have key : ∀ (Φ : RawConstellation σ) (k : Nat),
      (∃ s : IndexedAlphaStar σ, quotientOfRaw Φ k = some s ∧ p.position < s.1) ↔
        ∃ n, (Φ k).map Sigma.fst = some n ∧ p.position < n := by
    intro Φ k
    unfold quotientOfRaw
    cases Φ k with
    | none => simp
    | some a => simp [alphaClassOfRaw]
  show (∃ s : IndexedAlphaStar σ,
      quotientOfRaw R' (m.map.vertex p.vertex) = some s ∧ p.position < s.1) ↔
    ∃ s : IndexedAlphaStar σ,
      quotientOfRaw R (δ.presentation.map.vertex p.vertex) = some s ∧ p.position < s.1
  rw [key, key, m.shape]

/-- **And so are the free ports.** -/
theorem freePort_iff (p : RayPort δ.presentation.graph) :
    FreePort (presentedDiagramOver m.diagram) p ↔ FreePort (presentedDiagramOver δ) p :=
  and_congr (m.portAvailable_iff p) (not_congr (m.portIncident_iff p))

/-- The free ports of the new diagram, as those of `δ`. -/
def freePortBijection :
    IndexBijection {p // FreePort (presentedDiagramOver m.diagram) p}
      {p // FreePort (presentedDiagramOver δ) p} where
  forward p := ⟨p.val, (m.freePort_iff p.val).mp p.property⟩
  backward p := ⟨p.val, (m.freePort_iff p.val).mpr p.property⟩
  leftInv _ := rfl
  rightInv _ := rfl

/-- The new diagram's equations **have the same solutions** as `δ`'s: under every
substitution, they hold exactly when `δ`'s do. -/
def SameSolutions : Prop :=
  ∀ (θ : Fin δ.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin δ.presentation.graph.vertexCount))
    (e : Fin δ.presentation.graph.edgeCount),
    ScopedEquation.Satisfied θ ((presentedDiagramOver m.diagram).underlyingEquation e) ↔
      ScopedEquation.Satisfied θ ((presentedDiagramOver δ).underlyingEquation e)

/-- **Correctness is the same** when the equations have the same solutions. -/
theorem correct_iff (hsol : m.SameSolutions) :
    (presentedDiagramOver m.diagram).correct2022 ↔ (presentedDiagramOver δ).correct2022 :=
  ⟨fun ⟨θ, hθ⟩ => ⟨θ, fun e => (hsol θ e).mp (hθ e)⟩,
    fun ⟨θ, hθ⟩ => ⟨θ, fun e => (hsol θ e).mpr (hθ e)⟩⟩

/-- **Saturation moves along a port map** when every port of `δ` that no edge uses, and
that is linkable in the new diagram, is linkable in `δ`: by #185's criterion
(`rayInjectiveSaturated_iff_not_linkable`), saturation is the absence of such a port. -/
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

/-- **And saturation is the same** when such a port is linkable in the new diagram exactly
when it is in `δ`. -/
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

/-- **Isomorphic diagrams move to isomorphic diagrams**, by the same bijections, when
corresponding vertices get the same new label: an isomorphism mentions only labels and
ports. -/
def isomorphism {ε : PresentedDiagram R S}
    (f : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε))
    (m' : ε.PortMap R' S') (hlabel : ∀ v, m.map.vertex v = m'.map.vertex (f.vertex.forward v)) :
    DiagramOverIsomorphism (presentedDiagramOver m.diagram) (presentedDiagramOver m'.diagram) where
  vertex := f.vertex
  edge := f.edge
  starLabel := hlabel
  rayLink e := by
    rw [m.leftPort e, m.rightPort e, m'.leftPort (f.edge.forward e),
      m'.rightPort (f.edge.forward e)]
    exact f.rayLink e

/-- **Moving back gives the diagram back**, up to isomorphism: by a port map of the new
diagram back to `R` that restores the old labels. -/
def backIsomorphism (m' : m.diagram.PortMap R S)
    (hlabel : ∀ v, m'.map.vertex v = δ.presentation.map.vertex v) :
    DiagramOverIsomorphism (presentedDiagramOver m'.diagram) (presentedDiagramOver δ) where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel := hlabel
  rayLink e := by
    rw [m'.leftPort e, m'.rightPort e, m.leftPort e, m.rightPort e]
    exact SameUndirectedLink.refl _ _

/-- **A principal solution of `δ` is one of the new diagram** when the equations have the
same solutions. -/
def principalProblemSolution (hsol : m.SameSolutions)
    (u : (presentedDiagramOver δ).PrincipalProblemSolution) :
    (presentedDiagramOver m.diagram).PrincipalProblemSolution where
  substitution := u.substitution
  solves e := (hsol _ e).mpr (u.solves e)
  principal η hη := u.principal η fun e => (hsol η e).mp (hη e)

/-- **A free port carries the same ray** in the new diagram when the ray of `δ` there has
the value of the ray of `R'` at the same position of the new label. -/
theorem freeRayTerm (p : RayPort δ.presentation.graph) (hp : FreePort (presentedDiagramOver δ) p)
    (hp' : FreePort (presentedDiagramOver m.diagram) p)
    (hray : ∀ r : IndexedRay R (δ.presentation.map.vertex p.vertex), r.index.val = p.position →
      ∃ r' : IndexedRay R' (m.map.vertex p.vertex), r'.index.val = p.position ∧
        r'.value = r.value) :
    (presentedDiagramOver m.diagram).freeRayTerm ⟨p, hp'⟩ =
      (presentedDiagramOver δ).freeRayTerm ⟨p, hp⟩ := by
  obtain ⟨r, hr⟩ := (presentedDiagramOver δ).rawRayAtAvailablePort p hp.1
  obtain ⟨r', hr', hv⟩ := hray r hr
  rw [DiagramOver.freeRayTerm_witness (δ := presentedDiagramOver m.diagram) ⟨p, r', hr', hp'⟩,
    DiagramOver.freeRayTerm_witness (δ := presentedDiagramOver δ) ⟨p, r, hr, hp⟩]
  exact congrArg (ScopedTerm.fromTerm p.vertex) hv

end PresentedDiagram.PortMap

/-- A principal solution of the diagram a port map moves `δ` to is one of `δ`, when the
equations have the same solutions: the converse of
`PresentedDiagram.PortMap.principalProblemSolution`. -/
def PresentedDiagram.PortMap.principalProblemSolutionBack {σ : Signature}
    {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {δ : PresentedDiagram R S}
    (m : δ.PortMap R' S') (hsol : m.SameSolutions)
    (u : (presentedDiagramOver m.diagram).PrincipalProblemSolution) :
    (presentedDiagramOver δ).PrincipalProblemSolution where
  substitution := u.substitution
  solves e := (hsol _ e).mp (u.solves e)
  principal η hη := u.principal η fun e => (hsol η e).mpr (hη e)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {δ : PresentedDiagram R S}

/-- **Entries along a port map.** If `δ` represents the class `c`, the diagram that `m` moves
it to represents `c'`, and every principal solution `u` of `δ` gives a principal solution
`F u` of the new diagram that actualises each free ray as `u` does, then `c` and `c'`
have the same entry. -/
theorem rayInjectiveExecution_portMap (m : δ.PortMap R' S')
    {c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S}
    (hc : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    {c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S'}
    (hc' : sourceDiagramOf (presentedDiagramOver m.diagram) = c'.val.val)
    (F : (presentedDiagramOver δ).PrincipalProblemSolution →
      (presentedDiagramOver m.diagram).PrincipalProblemSolution)
    (hF : ∀ (u : (presentedDiagramOver δ).PrincipalProblemSolution)
      (p : RayPort δ.presentation.graph) (hp : FreePort (presentedDiagramOver δ) p)
      (hp' : FreePort (presentedDiagramOver m.diagram) p),
      (F u).actualisation ⟨p, hp'⟩ = u.actualisation ⟨p, hp⟩) :
    rayInjectiveExecution hMGU c' = rayInjectiveExecution hMGU c := by
  obtain ⟨u⟩ := (presentedDiagramOver δ).principalProblemSolution_exists_of_singleMGU
    (c.correct_of_class hc) (hMGU _)
  exact rayInjectiveExecution_eq_of_outputEquivalent hMGU ⟨_, hc, u⟩ ⟨_, hc', F u⟩
    (OutputEquivalent.of_eq m.freePortBijection fun p => hF u p.val _ p.property)

/-- **Entries along a port map that keeps the solutions and the free rays**: when the
equations have the same solutions, and the ray at each free port of `δ` has the value of
the ray of `R'` at the same position of its new label, the classes have the same entry,
under the same principal solution. -/
theorem rayInjectiveExecution_portMap_of_solutions (m : δ.PortMap R' S')
    {c : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S}
    (hc : sourceDiagramOf (presentedDiagramOver δ) = c.val.val)
    {c' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R') S'}
    (hc' : sourceDiagramOf (presentedDiagramOver m.diagram) = c'.val.val)
    (hsol : m.SameSolutions)
    (hray : ∀ p, FreePort (presentedDiagramOver δ) p →
      ∀ r : IndexedRay R (δ.presentation.map.vertex p.vertex), r.index.val = p.position →
        ∃ r' : IndexedRay R' (m.map.vertex p.vertex), r'.index.val = p.position ∧
          r'.value = r.value) :
    rayInjectiveExecution hMGU c' = rayInjectiveExecution hMGU c :=
  rayInjectiveExecution_portMap hMGU m hc hc' (m.principalProblemSolution hsol) fun u p hp hp' =>
    congrArg (ScopedTerm.subst u.substitution) (m.freeRayTerm p hp hp' (hray p hp))

end PortMaps

/-! ## Port maps for a larger selection -/

namespace PresentedDiagram.PortMap

variable {R R' : RawConstellation σ} {S S' S'' : Bool → Nat → Prop} {δ : PresentedDiagram R S}

/-- **A port map for a larger selection**: the same labels, and each edge for the larger
selection (`DependencyEdge.mono`), with the same rays. -/
def mono (m : δ.PortMap R' S') (h : ∀ p f, S' p f → S'' p f) : δ.PortMap R' S'' where
  map :=
    { vertex := m.map.vertex
      vertexDefined := m.map.vertexDefined
      edge := fun e => (m.map.edge e).mono h
      preservesSource := m.map.preservesSource
      preservesTarget := m.map.preservesTarget }
  shape := m.shape
  left_index := m.left_index
  right_index := m.right_index

end PresentedDiagram.PortMap

/-! ## Larger selections -/

namespace PresentedDiagram

variable {R : RawConstellation σ} {S₀ S₁ : Bool → Nat → Prop}

/-- **The port map of a diagram to a larger selection**: the same labels, and each edge for the
larger selection (`DependencyEdge.mono`), with the same rays. -/
def monoMap (δ : PresentedDiagram R S₀) (h : ∀ p f, S₀ p f → S₁ p f) : δ.PortMap R S₁ where
  map :=
    { vertex := δ.presentation.map.vertex
      vertexDefined := δ.presentation.map.vertexDefined
      edge := fun e => (δ.presentation.map.edge e).mono h
      preservesSource := δ.presentation.map.preservesSource
      preservesTarget := δ.presentation.map.preservesTarget }
  shape _ := rfl
  left_index _ := rfl
  right_index _ := rfl

/-- **A diagram for `S₀` is one for any larger selection `S₁`** (`monoMap`): the same graph,
labels and rays. -/
def mono (δ : PresentedDiagram R S₀) (h : ∀ p f, S₀ p f → S₁ p f) : PresentedDiagram R S₁ :=
  (δ.monoMap h).diagram

end PresentedDiagram

/-- **Isomorphic diagrams for `S₀` are isomorphic for a larger selection**, by the same bijections
(`PresentedDiagram.PortMap.isomorphism`, along `PresentedDiagram.monoMap`). -/
def DiagramOverIsomorphism.mono {R : RawConstellation σ} {S₀ S₁ : Bool → Nat → Prop}
    {δ ε : PresentedDiagram R S₀}
    (φ : DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε))
    (h : ∀ p f, S₀ p f → S₁ p f) :
    DiagramOverIsomorphism (presentedDiagramOver (δ.mono h)) (presentedDiagramOver (ε.mono h)) :=
  (δ.monoMap h).isomorphism φ (ε.monoMap h) φ.starLabel

/-! ## Port maps, back -/

namespace PresentedDiagram.PortMap

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {δ ε : PresentedDiagram R S}

/-- **Moved diagrams that are isomorphic come from isomorphic diagrams**, by the same bijections,
when corresponding vertices had the same old label: the converse of `PortMap.isomorphism`. An
isomorphism mentions only labels and ports, and a port map keeps the graph and the ports
(`PortMap.leftPort`, `PortMap.rightPort`). -/
def isomorphismBack (m : δ.PortMap R' S') (m' : ε.PortMap R' S')
    (f : DiagramOverIsomorphism (presentedDiagramOver m.diagram) (presentedDiagramOver m'.diagram))
    (hlabel : ∀ v, δ.presentation.map.vertex v = ε.presentation.map.vertex (f.vertex.forward v)) :
    DiagramOverIsomorphism (presentedDiagramOver δ) (presentedDiagramOver ε) where
  vertex := f.vertex
  edge := f.edge
  starLabel := hlabel
  rayLink e := by
    have h := f.rayLink e
    rw [m.leftPort e, m.rightPort e, m'.leftPort (f.edge.forward e),
      m'.rightPort (f.edge.forward e)] at h
    exact h

end PresentedDiagram.PortMap

/-! ## The execution -/

section Execution

variable {A : Bool → Nat → Prop} {Φ Φ' : RawConstellation σ}

/-- Different correct saturated classes have different codes. -/
theorem RayInjectiveCorrectSaturatedDiagram.natCode_injective :
    Function.Injective fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A =>
      d.val.val.natCode :=
  fun _ _ h => Subtype.ext (Subtype.ext (SourceDiagram.natCode_injective h))

/-- The **ray-injective execution as a raw constellation**: the entry of each
correct saturated class, as a chosen raw star, at the number coding the class. -/
noncomputable def rayInjectiveExecutionRaw
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) : RawConstellation σ :=
  RawConstellation.ofFamily
    (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A => d.val.val.natCode)
    fun d => (rayInjectiveExecution hMGU d).rep

/-- The **ray-injective execution as a constellation.** -/
noncomputable def rayInjectiveExecutionConstellation
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (Φ : RawConstellation σ) (A : Bool → Nat → Prop) : Constellation σ :=
  quotientOfRaw (rayInjectiveExecutionRaw hMGU Φ A)

/-- **Its occurrences are the correct saturated classes**: classes with equal
entries are different occurrences. -/
noncomputable def rayInjectiveExecutionRaw_occurrences
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    IndexBijection (rayInjectiveExecutionRaw hMGU Φ A).Occurrence
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) :=
  RawConstellation.ofFamilyOccurrences RayInjectiveCorrectSaturatedDiagram.natCode_injective _

/-- **Its star at an occurrence presents the entry of that class.** -/
theorem rayInjectiveExecutionRaw_starAt
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (o : (rayInjectiveExecutionRaw hMGU Φ A).Occurrence) :
    (Quotient.mk _ ((rayInjectiveExecutionRaw hMGU Φ A).starAt o) : UnorderedAlphaStar σ) =
      rayInjectiveExecution hMGU ((rayInjectiveExecutionRaw_occurrences hMGU).forward o) :=
  (congrArg (Quotient.mk _) (RawConstellation.ofFamily_starAt
    (code := fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A => d.val.val.natCode)
    (star := fun d => (rayInjectiveExecution hMGU d).rep) o)).trans
    (UnorderedAlphaStar.rep_spec _)

/-- **Any other placement gives an equivalent presentation**: any injective
numbering of the classes, and any raw stars presenting their entries. -/
theorem rayInjectiveExecutionRaw_presentationEquivalent_of
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {code : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A → Nat}
    (hc : Function.Injective code)
    {star : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A → RawStar σ}
    (hs : ∀ d, (Quotient.mk _ (star d) : UnorderedAlphaStar σ) = rayInjectiveExecution hMGU d) :
    (rayInjectiveExecutionRaw hMGU Φ A).PresentationEquivalent
      (RawConstellation.ofFamily code star) :=
  ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective hc
    (IndexBijection.identity _)
    fun d => Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans (hs d).symm)⟩

/-- **Equivalent presentations of the input give equivalent presentations of the
execution**: the classes correspond, and corresponding entries are equal
(`rayInjectiveExecution_transport`). -/
theorem rayInjectiveExecutionRaw_presentationEquiv
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    (rayInjectiveExecutionRaw hMGU Φ A).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU Φ' A) :=
  ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
    RayInjectiveCorrectSaturatedDiagram.natCode_injective
    (RayInjectiveCorrectSaturatedDiagram.transportBijection e)
    fun d => Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans
      ((rayInjectiveExecution_transport hMGU e d).symm.trans (UnorderedAlphaStar.rep_spec _).symm))⟩

theorem rayInjectiveExecutionConstellation_presentationEquivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    (rayInjectiveExecutionConstellation hMGU Φ A).PresentationEquivalent
      (rayInjectiveExecutionConstellation hMGU Φ' A) :=
  ⟨_, _, rfl, rfl, rayInjectiveExecutionRaw_presentationEquiv hMGU e⟩

/-- **Two raw presentations of one constellation give equivalent executions.** -/
theorem rayInjectiveExecutionConstellation_presentationEquivalent_of_eq
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (h : quotientOfRaw Φ = quotientOfRaw Φ') :
    (rayInjectiveExecutionConstellation hMGU Φ A).PresentationEquivalent
      (rayInjectiveExecutionConstellation hMGU Φ' A) :=
  let ⟨e⟩ := RawConstellation.presentationEquivalent_of_quotient_eq h
  rayInjectiveExecutionConstellation_presentationEquivalent hMGU e

end Execution

end TranscendentalSyntax.SourceStellar
