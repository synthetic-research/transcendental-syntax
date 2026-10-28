import TranscendentalSyntax.AcyclicConstellation
import TranscendentalSyntax.ExecutionConstellation
import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.PartialExecutionNormalisation

/-!
# Tree components and the census of an execution

#135's plan for ES2022 Thm 4.19 (Lemma 4.18's simulation of cut elimination) needs
the census of `Ex_B(Ψ_R)` in Lemma 4.18's axiom–cut case: for the cut's colour, the
axiom–cut–axiom triple is a path component, and every other star is unlinked. This
module proves the census in general, under #202's conditions: bounded support
(`RawConstellation.SupportBelow`), unique partners (`RawConstellation.UniquePartners`)
and renaming links (`RawConstellation.RenamingLinked`). A component whose dependency
graph is a tree is then the only correct saturated class containing its stars, so
when every component is a tree, `Ex_B(Φ)` has one star for each component. Of the
renaming links, the component's class only needs every diagram to be correct
(`RawConstellation.componentClassOf`, `RawConstellation.TreeComponent.eq_componentClassOf`,
for `RawConstellation.DiagramsCorrect`).

- **Tree components** (`RawConstellation.TreeComponent`): the constellation of the
  component's stars alone (`RawConstellation.restrict`) is acyclic for `B` in #151's
  sense (`DependencyAcyclic`, ES2022 Def 3.9), so no non-backtracking walk among them
  returns to the star it started from. In an acyclic constellation every component is
  a tree (`DependencyAcyclic.treeComponent`). Over a tree component a ray-injective
  diagram uses each star once, by #151's forest lemma
  (`RawConstellation.TreeComponent.vertex_injective`).
- **A sufficient condition for acyclicity**
  (`RawConstellation.UniquePartners.dependencyAcyclic`): under unique partners, if
  every link has an end at a star with at most one ray for `B`
  (`RawConstellation.AtMostOneSelected`), `D[Φ; B]` is acyclic. Leaving a star by the
  ray one arrived by is going back (`RawConstellation.UniquePartners.reverses`), so a
  walk that does not go back passes only through stars with two or more rays for `B`.
  No link joins two of those, so the walk has at most two traversals, and it cannot
  return. This covers a path of three stars whose middle star has two rays for `B`
  and whose ends have one each, as the axiom–cut–axiom triple.
- **Uniqueness** (`RawConstellation.TreeComponent.iso`): a ray-injective saturated
  diagram with a vertex at `o`, whose component is a tree, is isomorphic to the
  component's diagram (`RawConstellation.componentDiagram`, #202). The argument is a
  covering one:
  - the diagram's stars are in the component, since it is connected
    (`RawConstellation.mem_component_of_vertex`);
  - by saturation every ray for `B` is at an edge
    (`RawConstellation.UniquePartners.exists_edge_at`, #185's criterion), whose other
    end is at the ray's one partner, so every star of the component is at a vertex
    (`RawConstellation.UniquePartners.exists_vertex`);
  - the tree makes that vertex unique;
  - each edge joins two partners, so it is an edge of the component's diagram, and
    ray-injectivity on both sides makes this a bijection.

  Correctness is not used. For classes: a correct saturated class with a vertex at
  `o` (`RayInjectiveCorrectSaturatedDiagram.HasVertexAt`) is the class of `o`'s
  component (`RawConstellation.TreeComponent.eq_componentClass`,
  `RawConstellation.componentClass`), whose stars are exactly the component's
  (`RawConstellation.componentClass_hasVertexAt_iff`).
- **The census**, when every component is a tree:
  - every class is a component's class (`RawConstellation.exists_eq_componentClass`),
    and two stars have one class exactly when they are linked
    (`RawConstellation.componentClass_eq_iff`); the same when every diagram is correct
    (`RawConstellation.exists_eq_componentClassOf`,
    `RawConstellation.componentClassOf_eq_iff`);
  - given one star of each component, the classes correspond one to one to them
    (`RawConstellation.componentCensus`);
  - so `rayInjectiveExecutionRaw hMGU Φ B` is presented, up to equivalence, by one star
    for each component, at any distinct numbers, presenting the entry of the
    component's class (`rayInjectiveExecutionRaw_presentationEquivalent_components`);
  - a star with no ray for `B` is a tree component on its own
    (`RawConstellation.treeComponent_of_noSelected`). Its class is that of the
    one-vertex diagram (`RawConstellation.componentClass_eq_single`), and its entry is
    the star itself (`RawConstellation.componentClass_entry_of_noSelected`, through
    #179's `rayInjectiveExecution_of_single`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. The
census is an equivalence of presentations, so classes with equal entries stay
distinct stars (thesis §52.3). Without the tree, uniqueness can fail: a loop's star
lies in two correct saturated classes (`TreeComponentsExamples.loop_two_classes`).
That is one cyclic example, not a claim about every cycle, and the condition for
acyclicity above is sufficient, not necessary. New
implementation mathematics for the census of `Ex_B(Ψ_R)`; the instantiation for
`Ψ_R` and the rest of Lemma 4.18 are not here.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The stars of a component, as a constellation -/

section Restriction

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- The stars of `Φ` at the indices in `K`, and no star elsewhere. -/
def RawConstellation.restrict (Φ : RawConstellation σ) (K : List Nat) : RawConstellation σ :=
  fun j => if j ∈ K then Φ j else none

theorem RawConstellation.restrict_of_mem {K : List Nat} {j : Nat} (hj : j ∈ K) :
    Φ.restrict K j = Φ j := by
  simp [RawConstellation.restrict, hj]

/-- A ray of a star in `K`, as a ray of the restriction. -/
def IndexedRay.restrict {K : List Nat} {j : Nat} (r : IndexedRay Φ j) (hj : j ∈ K) :
    IndexedRay (Φ.restrict K) j where
  count := r.count
  star := r.star
  found := (RawConstellation.restrict_of_mem hj).trans r.found
  index := r.index

/-- The restriction has stars only in `K`. -/
theorem IndexedRay.mem_of_restrict {K : List Nat} {j : Nat} (r : IndexedRay (Φ.restrict K) j) :
    j ∈ K := by
  have h := r.found
  by_cases hj : j ∈ K
  · exact hj
  · simp [RawConstellation.restrict, hj] at h

/-- A ray of the restriction, as a ray of `Φ`. -/
def IndexedRay.unrestrict {K : List Nat} {j : Nat} (r : IndexedRay (Φ.restrict K) j) :
    IndexedRay Φ j where
  count := r.count
  star := r.star
  found := (RawConstellation.restrict_of_mem r.mem_of_restrict).symm.trans r.found
  index := r.index

/-- A traversal of a link of the restriction, as a traversal of the same link of `Φ`. -/
def DependencyDart.unrestrict {K : List Nat} (t : DependencyDart (Φ.restrict K) B) :
    DependencyDart Φ B :=
  ⟨⟨t.link.source, t.link.target, t.link.left.unrestrict, t.link.right.unrestrict, t.link.dual⟩,
    t.reverse⟩

/-- A walk of the restriction is a walk of `Φ`, through the same stars by the same
rays. -/
theorem DependencyWalk.unrestrict {K : List Nat} {t l : DependencyDart (Φ.restrict K) B}
    (h : DependencyWalk t l) : DependencyWalk t.unrestrict l.unrestrict := by
  induction h with
  | single => exact .single _
  | @cons t u _ chain forward _ ih =>
      exact DependencyWalk.cons (t := t.unrestrict) (u := u.unrestrict) chain forward ih

/-- **Acyclicity passes to the stars of any part**: a closed walk among them is a
closed walk of `Φ`. -/
theorem DependencyAcyclic.restrict (h : DependencyAcyclic Φ B) (K : List Nat) :
    DependencyAcyclic (Φ.restrict K) B :=
  fun _ _ hw => h _ _ hw.unrestrict

/-- A diagram whose stars are all in `K`, as a diagram of the restriction, with the
same graph, stars and ray positions. -/
def PresentedDiagram.restrict {K : List Nat} (δ : PresentedDiagram Φ B)
    (hK : ∀ v, δ.presentation.map.vertex v ∈ K) : PresentedDiagram (Φ.restrict K) B where
  presentation :=
    { graph := δ.presentation.graph
      map :=
        { vertex := δ.presentation.map.vertex
          vertexDefined := fun v => by
            unfold Occurs
            rw [RawConstellation.restrict_of_mem (hK v)]
            exact δ.presentation.map.vertexDefined v
          edge := fun e =>
            ⟨(δ.presentation.map.edge e).source, (δ.presentation.map.edge e).target,
              (δ.presentation.map.edge e).left.restrict (by
                rw [δ.presentation.map.preservesSource e]
                exact hK _),
              (δ.presentation.map.edge e).right.restrict (by
                rw [δ.presentation.map.preservesTarget e]
                exact hK _),
              (δ.presentation.map.edge e).dual⟩
          preservesSource := δ.presentation.map.preservesSource
          preservesTarget := δ.presentation.map.preservesTarget } }
  connected := δ.connected
  rayLinksSimple := δ.rayLinksSimple

/-- Ray-injectivity passes to the restriction: the ports and edges are the same. -/
theorem PresentedDiagram.restrict_rayInjective {K : List Nat} (δ : PresentedDiagram Φ B)
    (hK : ∀ v, δ.presentation.map.vertex v ∈ K)
    (hi : DiagramRayInjective (presentedDiagramOver δ)) :
    DiagramRayInjective (presentedDiagramOver (δ.restrict hK)) :=
  hi

end Restriction

/-! ## Tree components -/

section Trees

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- The component of `o` is a **tree**: the constellation of its stars alone has an
acyclic dependency graph for `B` (`DependencyAcyclic`, #151, ES2022 Def 3.9). No
non-backtracking walk among its stars returns to the star it started from. -/
def RawConstellation.TreeComponent (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (N o : Nat) : Prop :=
  DependencyAcyclic (Φ.restrict (Φ.component B N o)) B

/-- **In an acyclic constellation every component is a tree.** -/
theorem DependencyAcyclic.treeComponent (h : DependencyAcyclic Φ B) (N o : Nat) :
    Φ.TreeComponent B N o :=
  h.restrict _

/-- **Over a tree component, a ray-injective diagram uses each star once**: #151's
forest lemma, on the constellation of the component's stars. -/
theorem RawConstellation.TreeComponent.vertex_injective {N o : Nat}
    (htree : Φ.TreeComponent B N o) (δ : PresentedDiagram Φ B)
    (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hK : ∀ v, δ.presentation.map.vertex v ∈ Φ.component B N o) :
    Function.Injective δ.presentation.map.vertex :=
  (presentedDiagramOver (δ.restrict hK)).vertex_injective_of_acyclic htree
    (δ.restrict_rayInjective hK hi)

/-- A star with no ray for `B` reaches only itself. -/
theorem RawConstellation.LinkReach.eq_of_noSelected {o j : Nat}
    (hno : ∀ r : IndexedRay Φ o, ¬ HasSelectedColour B r.value) (h : Φ.LinkReach B o j) :
    j = o := by
  induction h with
  | refl => rfl
  | tail _ hl ih =>
      subst ih
      obtain ⟨r, _, hd⟩ := hl
      exact (hno r hd.1).elim

/-- **A star with no ray for `B` is a tree component on its own**: no link joins the
stars of its component, which is the star alone. -/
theorem RawConstellation.treeComponent_of_noSelected {N o : Nat}
    (hno : ∀ r : IndexedRay Φ o, ¬ HasSelectedColour B r.value) : Φ.TreeComponent B N o := by
  intro t _ _
  exfalso
  have key : ∀ {j : Nat} (r : IndexedRay Φ j), j = o → ¬ HasSelectedColour B r.value :=
    fun r h => by
      subst h
      exact hno r
  exact key t.link.left.unrestrict
    (RawConstellation.LinkReach.eq_of_noSelected hno
      (Φ.mem_component.mp t.link.left.mem_of_restrict).2.2) t.link.dual.1

end Trees

/-! ## A sufficient condition for acyclicity -/

section Leaves

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- The rays a traversal leaves and arrives by are dual. -/
theorem DependencyDart.rays_dual (t : DependencyDart Φ B) :
    Dual B t.tailRay.2.value t.headRay.2.value := by
  obtain ⟨d, b⟩ := t
  cases b
  · exact d.dual
  · exact d.dual.symm

theorem DependencyDart.tailRay_key (t : DependencyDart Φ B) :
    t.tailRay.2.key = (t.tail, t.tailPosition) :=
  Prod.ext t.tail_eq.symm t.tailPosition_eq.symm

theorem DependencyDart.headRay_key (t : DependencyDart Φ B) :
    t.headRay.2.key = (t.head, t.headPosition) :=
  Prod.ext t.head_eq.symm t.headPosition_eq.symm

/-- A traversal goes from one end of its link to the other. -/
theorem DependencyDart.ends (t : DependencyDart Φ B) :
    (t.tail = t.link.source ∧ t.head = t.link.target) ∨
      (t.tail = t.link.target ∧ t.head = t.link.source) := by
  obtain ⟨d, b⟩ := t
  cases b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- **Under unique partners, leaving a star by the ray one arrived by is going
back**: the ray's one partner is the ray one came from. -/
theorem RawConstellation.UniquePartners.reverses (hup : Φ.UniquePartners B)
    {t u : DependencyDart Φ B} (chain : u.tail = t.head)
    (hpos : u.tailPosition = t.headPosition) : t.Reverses u := by
  have hk : u.tailRay.2.key = t.headRay.2.key := by
    rw [u.tailRay_key, t.headRay_key, chain, hpos]
  have hs := t.rays_dual.2.1
  have h₁ : u.headRay.2.key = (hup.ray t.headRay.2 hs).key :=
    hup.key_eq _ hs _ (by
      rw [← IndexedRay.value_eq_of_key _ _ hk]
      exact u.rays_dual)
  have h₂ : t.tailRay.2.key = (hup.ray t.headRay.2 hs).key := hup.key_eq _ hs _ t.rays_dual.symm
  have h₃ : (u.head, u.headPosition) = (t.tail, t.tailPosition) := by
    rw [← u.headRay_key, ← t.tailRay_key, h₁, h₂]
  exact ⟨chain, hpos, congrArg Prod.fst h₃, congrArg Prod.snd h₃⟩

/-- A star has **at most one ray for `B`**. -/
def RawConstellation.AtMostOneSelected (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (i : Nat) : Prop :=
  ∀ r s : IndexedRay Φ i, HasSelectedColour B r.value → HasSelectedColour B s.value →
    r.index.val = s.index.val

/-- Two rays for `B` at such a star have one key. -/
theorem RawConstellation.AtMostOneSelected.key_eq {i j k : Nat}
    (h : Φ.AtMostOneSelected B i) (r : IndexedRay Φ j) (s : IndexedRay Φ k) (hj : j = i)
    (hk : k = i) (hr : HasSelectedColour B r.value) (hs : HasSelectedColour B s.value) :
    r.key = s.key := by
  subst hj hk
  exact Prod.ext rfl (h r s hr hs)

/-- Under unique partners, a walk that does not go back passes only through stars
with two or more rays for `B`. -/
theorem RawConstellation.UniquePartners.not_atMostOneSelected (hup : Φ.UniquePartners B)
    {t u : DependencyDart Φ B} (chain : u.tail = t.head) (forward : ¬ t.Reverses u) :
    ¬ Φ.AtMostOneSelected B t.head := fun hleaf => by
  apply forward (hup.reverses chain _)
  rw [u.tailPosition_eq, t.headPosition_eq]
  exact congrArg Prod.snd (hleaf.key_eq u.tailRay.2 t.headRay.2 (u.tail_eq.symm.trans chain)
    t.head_eq.symm u.rays_dual.1 t.rays_dual.2.1)

/-- No traversal returns to its star at a star with at most one ray for `B`: its two
rays would be one ray, dual to itself. -/
private theorem closed_one {t : DependencyDart Φ B}
    (hleaf : Φ.AtMostOneSelected B t.tail ∨ Φ.AtMostOneSelected B t.head)
    (hcycle : t.head = t.tail) : False := by
  have hl : Φ.AtMostOneSelected B t.head := by
    rcases hleaf with h | h
    · rw [hcycle]
      exact h
    · exact h
  have hk := hl.key_eq t.tailRay.2 t.headRay.2 (t.tail_eq.symm.trans hcycle.symm)
    t.head_eq.symm t.rays_dual.1 t.rays_dual.2.1
  have hd := t.rays_dual
  rw [IndexedRay.value_eq_of_key _ _ hk] at hd
  exact not_dual_self B _ hd

/-- Two traversals that do not go back and return to the star they started from, at
a star with at most one ray for `B`, are impossible: the second would arrive by the
first one's ray, so it would come from the first one's partner ray. -/
private theorem closed_two (hup : Φ.UniquePartners B) {t u : DependencyDart Φ B}
    (hleaf : Φ.AtMostOneSelected B t.tail) (chain : u.tail = t.head)
    (forward : ¬ t.Reverses u) (hcycle : u.head = t.tail) : False := by
  apply forward
  have hk := hleaf.key_eq u.headRay.2 t.tailRay.2 (u.head_eq.symm.trans hcycle)
    t.tail_eq.symm u.rays_dual.2.1 t.rays_dual.1
  have hs := t.rays_dual.1
  have h₁ : u.tailRay.2.key = (hup.ray t.tailRay.2 hs).key :=
    hup.key_eq _ hs _ (by
      rw [← IndexedRay.value_eq_of_key _ _ hk]
      exact u.rays_dual.symm)
  have h₂ : t.headRay.2.key = (hup.ray t.tailRay.2 hs).key := hup.key_eq _ hs _ t.rays_dual
  have h₃ : (u.tail, u.tailPosition) = (t.head, t.headPosition) := by
    rw [← u.tailRay_key, ← t.headRay_key, h₁, h₂]
  exact hup.reverses chain (congrArg Prod.snd h₃)

/-- **A sufficient condition for acyclicity.** Under unique partners, if every link
has an end at a star with at most one ray for `B`, the dependency graph `D[Φ; B]` is
acyclic. A walk that does not go back passes only through stars with two or more
rays for `B`, and no link joins two of them, so it has at most two traversals; and
it cannot return. Each component is then one star, or one star linked to stars with
one ray for `B` each, as the axiom–cut–axiom path of ES2022 Lemma 4.18. -/
theorem RawConstellation.UniquePartners.dependencyAcyclic (hup : Φ.UniquePartners B)
    (hleaf : ∀ d : DependencyEdge Φ B,
      Φ.AtMostOneSelected B d.source ∨ Φ.AtMostOneSelected B d.target) :
    DependencyAcyclic Φ B := by
  have leaf : ∀ t : DependencyDart Φ B,
      Φ.AtMostOneSelected B t.tail ∨ Φ.AtMostOneSelected B t.head := by
    intro t
    rcases t.ends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    · exact hleaf t.link
    · exact (hleaf t.link).symm
  intro t l hw hcycle
  cases hw with
  | single => exact closed_one (leaf _) hcycle
  | @cons _ u _ chain forward rest =>
      have ht := hup.not_atMostOneSelected chain forward
      cases rest with
      | single => exact closed_two hup ((leaf t).resolve_right ht) chain forward hcycle
      | cons chain' forward' _ =>
          rcases leaf u with h | h
          · rw [chain] at h
            exact ht h
          · exact hup.not_atMostOneSelected chain' forward' h

end Leaves

/-! ## A tree component is the only saturated diagram at its stars -/

section Uniqueness

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N o : Nat}

/-- **Every star of a diagram with a vertex at `o` is in the component of `o`**: the
diagram is connected, and each of its edges is a link. -/
theorem RawConstellation.mem_component_of_vertex (hN : Φ.SupportBelow N)
    (δ : PresentedDiagram Φ B) {v₀ : Fin δ.presentation.graph.vertexCount}
    (hv₀ : δ.presentation.map.vertex v₀ = o) (v : Fin δ.presentation.graph.vertexCount) :
    δ.presentation.map.vertex v ∈ Φ.component B N o := by
  have ho : (Φ o).isSome := by
    have h := δ.presentation.map.vertexDefined v₀
    rw [hv₀] at h
    exact h
  have step : ∀ {u w : Fin δ.presentation.graph.vertexCount},
      FiniteMultigraph.Walk δ.presentation.graph u w →
      δ.presentation.map.vertex u ∈ Φ.component B N o →
      δ.presentation.map.vertex w ∈ Φ.component B N o := by
    intro u w walk
    induction walk with
    | refl => exact id
    | step e adjacent _ ih =>
        intro hu
        apply ih
        have hs := δ.presentation.map.preservesSource e
        have ht := δ.presentation.map.preservesTarget e
        rcases adjacent with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← hs] at hu
          rw [← ht]
          exact Φ.mem_component_of_linked hN hu
            ⟨(δ.presentation.map.edge e).left, (δ.presentation.map.edge e).right,
              (δ.presentation.map.edge e).dual⟩
        · rw [← ht] at hu
          rw [← hs]
          exact Φ.mem_component_of_linked hN hu
            ⟨(δ.presentation.map.edge e).right, (δ.presentation.map.edge e).left,
              (δ.presentation.map.edge e).dual.symm⟩
  apply step (δ.connected.2 v₀ v)
  rw [hv₀]
  exact Φ.self_mem_component hN ho

/-- **In a saturated diagram, every ray for `B` is at an edge**: otherwise the link
to its partner would extend the diagram (#185's criterion). -/
theorem RawConstellation.UniquePartners.exists_edge_at (hup : Φ.UniquePartners B)
    (δ : PresentedDiagram Φ B)
    (hsat : ∀ p, ¬ PortIncident (presentedDiagramOver δ) p →
      ¬ (presentedDiagramOver δ).Linkable p)
    (v : Fin δ.presentation.graph.vertexCount) {j : Nat}
    (hj : δ.presentation.map.vertex v = j) (r : IndexedRay Φ j)
    (hr : HasSelectedColour B r.value) :
    ∃ e : Fin δ.presentation.graph.edgeCount,
      δ.presentation.leftPort e = ⟨v, r.index.val⟩ ∨
        δ.presentation.rightPort e = ⟨v, r.index.val⟩ := by
  by_cases hinc : PortIncident (presentedDiagramOver δ) ⟨v, r.index.val⟩
  · exact hinc
  · exact (hsat _ hinc ⟨true, ⟨j, _, r, hup.ray r hr, hup.dual r hr⟩, hj.symm, rfl⟩).elim

/-- An edge with an end at a ray for `B` has its other end at the ray's partner. -/
private theorem other_end (hup : Φ.UniquePartners B) {i j k : Nat} (r : IndexedRay Φ i)
    (hr : HasSelectedColour B r.value) (x : IndexedRay Φ j) (y : IndexedRay Φ k)
    (hxy : Dual B x.value y.value) (hx : x.key = r.key) : y.key = (hup.ray r hr).key :=
  hup.key_eq r hr y (by
    rw [← IndexedRay.value_eq_of_key x r hx]
    exact hxy)

/-- **A saturated diagram with a vertex at `o` has a vertex at every star of `o`'s
component**: each ray for `B` is at an edge, whose other end is at the ray's
partner. -/
theorem RawConstellation.UniquePartners.exists_vertex (hup : Φ.UniquePartners B)
    (δ : PresentedDiagram Φ B)
    (hsat : ∀ p, ¬ PortIncident (presentedDiagramOver δ) p →
      ¬ (presentedDiagramOver δ).Linkable p)
    {v₀ : Fin δ.presentation.graph.vertexCount} (hv₀ : δ.presentation.map.vertex v₀ = o)
    {j : Nat} (hj : Φ.LinkReach B o j) : ∃ v, δ.presentation.map.vertex v = j := by
  induction hj with
  | refl => exact ⟨v₀, hv₀⟩
  | tail _ hl ih =>
      obtain ⟨v, hv⟩ := ih
      obtain ⟨r, s, hd⟩ := hl
      have hs : s.key = (hup.ray r hd.1).key := hup.key_eq r hd.1 s hd
      obtain ⟨e, he | he⟩ := hup.exists_edge_at δ hsat v hv r hd.1
      · refine ⟨δ.presentation.graph.target e, ?_⟩
        have hsrc : δ.presentation.graph.source e = v := congrArg RayPort.vertex he
        have hpos : (δ.presentation.map.edge e).left.index.val = r.index.val :=
          congrArg RayPort.position he
        have hkey : (δ.presentation.map.edge e).left.key = r.key := by
          show ((δ.presentation.map.edge e).source,
            (δ.presentation.map.edge e).left.index.val) = (_, r.index.val)
          rw [hpos, δ.presentation.map.preservesSource e, hsrc, hv]
        have h := other_end hup r hd.1 _ _ (δ.presentation.map.edge e).dual hkey
        exact (δ.presentation.map.preservesTarget e).symm.trans
          (congrArg Prod.fst (h.trans hs.symm))
      · refine ⟨δ.presentation.graph.source e, ?_⟩
        have htgt : δ.presentation.graph.target e = v := congrArg RayPort.vertex he
        have hpos : (δ.presentation.map.edge e).right.index.val = r.index.val :=
          congrArg RayPort.position he
        have hkey : (δ.presentation.map.edge e).right.key = r.key := by
          show ((δ.presentation.map.edge e).target,
            (δ.presentation.map.edge e).right.index.val) = (_, r.index.val)
          rw [hpos, δ.presentation.map.preservesTarget e, htgt, hv]
        have h := other_end hup r hd.1 _ _ (δ.presentation.map.edge e).dual.symm hkey
        exact (δ.presentation.map.preservesSource e).symm.trans
          (congrArg Prod.fst (h.trans hs.symm))

private theorem sameUndirectedLink_left {α : Type} {a b a' b' c d : α}
    (h : SameUndirectedLink a b c d) (h' : SameUndirectedLink a' b' c d) : a = a' ∨ a = b' := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact Or.inl (h₁.trans h₃.symm)
  · exact Or.inr (h₁.trans h₄.symm)
  · exact Or.inr (h₁.trans h₄.symm)
  · exact Or.inl (h₁.trans h₃.symm)

private theorem sameUndirectedLink_used {α : Type} {a b c d x : α}
    (h : SameUndirectedLink a b c d) (hx : a = x ∨ b = x) : c = x ∨ d = x := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases hx with hx | hx
    · exact Or.inl (h₁.symm.trans hx)
    · exact Or.inr (h₂.symm.trans hx)
  · rcases hx with hx | hx
    · exact Or.inr (h₁.symm.trans hx)
    · exact Or.inl (h₂.symm.trans hx)

/-- **A tree component is the only saturated diagram at its stars.** Under bounded
support and unique partners, a ray-injective saturated diagram with a vertex at `o`,
whose component is a tree, is isomorphic to the component's diagram
(`RawConstellation.componentDiagram`, #202). Its stars are in the component, since
it is connected (`RawConstellation.mem_component_of_vertex`); it has a vertex at
each of them, since it is saturated (`RawConstellation.UniquePartners.exists_vertex`);
and only one, since the component is a tree
(`RawConstellation.TreeComponent.vertex_injective`). Each edge joins two partners,
so it is an edge of the component's diagram, and ray-injectivity on both sides makes
this a bijection. Correctness is not needed.

This is the uniqueness in thesis §62.16 for the component, and the monovalent case of
ES2022 Lemma 3.12, on the ray-injective domain and under unique partners, which asks
more than monovalence. -/
noncomputable def RawConstellation.TreeComponent.iso (htree : Φ.TreeComponent B N o)
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (ho : (Φ o).isSome)
    (δ : PresentedDiagram Φ B) (hi : DiagramRayInjective (presentedDiagramOver δ))
    (hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver δ), hi⟩ :
      RayInjectiveDiagram (quotientOfRaw Φ) B))
    {v₀ : Fin δ.presentation.graph.vertexCount} (hv₀ : δ.presentation.map.vertex v₀ = o) :
    DiagramOverIsomorphism (presentedDiagramOver δ)
      (presentedDiagramOver (Φ.componentDiagram N o hN hup ho)) := by
  have hsat' := (rayInjectiveSaturated_iff_not_linkable _ hi).mp hsat
  have hK := Φ.mem_component_of_vertex hN δ hv₀
  let f : Fin δ.presentation.graph.vertexCount → Fin (Φ.component B N o).length :=
    fun v => Φ.componentVertex N o (hK v)
  have hf : ∀ v, (Φ.component B N o)[f v] = δ.presentation.map.vertex v :=
    fun v => Φ.componentVertex_label (hK v)
  have finj : Function.Injective f := fun v w h =>
    htree.vertex_injective δ hi hK ((hf v).symm.trans
      ((congrArg (fun x : Fin (Φ.component B N o).length => (Φ.component B N o)[x]) h).trans
        (hf w)))
  have fsurj : ∀ w, ∃ v, f v = w := by
    intro w
    obtain ⟨v, hv⟩ := hup.exists_vertex δ hsat' hv₀
      (Φ.mem_component.mp (List.getElem_mem w.isLt)).2.2
    exact ⟨v, Φ.component_vertex_inj ((hf v).trans hv)⟩
  let F : IndexBijection (Fin δ.presentation.graph.vertexCount)
      (Fin (Φ.componentGraph N o hN hup).vertexCount) := IndexBijection.ofBijective f finj fsurj
  have hedge : ∀ e : Fin δ.presentation.graph.edgeCount,
      ∃ e' : Fin (Φ.leftPorts N o hup).length,
        ((Φ.edgeRay N o hup e').key = (δ.presentation.map.edge e).left.key ∧
          (hup.ray (Φ.edgeRay N o hup e') (Φ.edgeRay_selected hup e')).key =
            (δ.presentation.map.edge e).right.key) ∨
        ((Φ.edgeRay N o hup e').key = (δ.presentation.map.edge e).right.key ∧
          (hup.ray (Φ.edgeRay N o hup e') (Φ.edgeRay_selected hup e')).key =
            (δ.presentation.map.edge e).left.key) := by
    intro e
    have hsK : (δ.presentation.map.edge e).source ∈ Φ.component B N o := by
      rw [δ.presentation.map.preservesSource e]
      exact hK _
    exact Φ.exists_edge_of_dual hN hup hsK _ _ (δ.presentation.map.edge e).dual
  let g : Fin δ.presentation.graph.edgeCount → Fin (Φ.leftPorts N o hup).length :=
    fun e => Classical.choose (hedge e)
  have hmap : ∀ p : RayPort δ.presentation.graph,
      Φ.portKey hN hup (mapRayPort F p) = (δ.presentation.map.vertex p.vertex, p.position) :=
    fun p => Prod.ext (hf p.vertex) rfl
  have rayLink : ∀ e, SameUndirectedLink (mapRayPort F (δ.presentation.leftPort e))
      (mapRayPort F (δ.presentation.rightPort e))
      ((Φ.componentPresentation N o hN hup).leftPort (g e))
      ((Φ.componentPresentation N o hN hup).rightPort (g e)) := by
    intro e
    have hl : Φ.portKey hN hup (mapRayPort F (δ.presentation.leftPort e)) =
        (δ.presentation.map.edge e).left.key :=
      (hmap _).trans (Prod.ext (δ.presentation.map.preservesSource e).symm rfl)
    have hr : Φ.portKey hN hup (mapRayPort F (δ.presentation.rightPort e)) =
        (δ.presentation.map.edge e).right.key :=
      (hmap _).trans (Prod.ext (δ.presentation.map.preservesTarget e).symm rfl)
    rcases Classical.choose_spec (hedge e) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨Φ.port_eq_of_key hN hup (hl.trans (h₁.symm.trans
          (Φ.leftPort_key hN hup (g e)).symm)),
        Φ.port_eq_of_key hN hup (hr.trans (h₂.symm.trans (Φ.rightPort_key hN hup (g e)).symm))⟩
    · exact Or.inr ⟨Φ.port_eq_of_key hN hup (hl.trans (h₂.symm.trans
          (Φ.rightPort_key hN hup (g e)).symm)),
        Φ.port_eq_of_key hN hup (hr.trans (h₁.symm.trans (Φ.leftPort_key hN hup (g e)).symm))⟩
  have mapInj : ∀ {p q : RayPort δ.presentation.graph}, mapRayPort F p = mapRayPort F q → p = q :=
    fun {p q} h => by rw [← mapRayPort_symm F p, ← mapRayPort_symm F q, h]
  have ginj : Function.Injective g := by
    intro e₁ e₂ h
    have k₁ := rayLink e₁
    rw [h] at k₁
    apply hi (δ.presentation.leftPort e₁) e₁ e₂ (Or.inl rfl)
    rcases sameUndirectedLink_left k₁ (rayLink e₂) with h' | h'
    · exact Or.inl (mapInj h').symm
    · exact Or.inr (mapInj h').symm
  have gsurj : ∀ e', ∃ e, g e = e' := by
    intro e'
    obtain ⟨v, hv⟩ := fsurj ((Φ.componentGraph N o hN hup).source e')
    have hlab : δ.presentation.map.vertex v =
        (Φ.component B N o)[((Φ.leftPorts N o hup)[e']).1] :=
      (hf v).symm.trans (congrArg (fun x : Fin (Φ.component B N o).length =>
        (Φ.component B N o)[x]) hv)
    obtain ⟨e, he⟩ := hup.exists_edge_at δ hsat' v hlab (Φ.edgeRay N o hup e')
      (Φ.edgeRay_selected hup e')
    have hp : mapRayPort F ⟨v, (Φ.edgeRay N o hup e').index.val⟩ =
        (Φ.componentPresentation N o hN hup).leftPort e' := by
      change (⟨f v, _⟩ : RayPort _) = ⟨(Φ.componentGraph N o hN hup).source e', _⟩
      rw [hv]
      rfl
    refine ⟨e, Φ.componentDiagram_rayInjective hN hup ho _ (g e) e' ?_ (Or.inl rfl)⟩
    refine sameUndirectedLink_used (rayLink e) ?_
    rcases he with he | he
    · exact Or.inl ((congrArg (mapRayPort F) he).trans hp)
    · exact Or.inr ((congrArg (mapRayPort F) he).trans hp)
  exact
    { vertex := F
      edge := IndexBijection.ofBijective g ginj gsurj
      starLabel := fun v => (hf v).symm
      rayLink := rayLink }

end Uniqueness

/-! ## Classes and the census -/

section Census

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- A class **has a vertex at** the star `o` when a representative has a vertex
labelled `o`, as normalisation asks (`RawConstellation.Normalising`). -/
def RayInjectiveCorrectSaturatedDiagram.HasVertexAt {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (d : RayInjectiveCorrectSaturatedDiagram Ψ A) (o : Nat) : Prop :=
  ∃ δ : DiagramOver Ψ A, sourceDiagramOf δ = d.val.val ∧
    ∃ v, δ.diagram.presentation.map.vertex v = o

/-- Then every representative has a vertex at `o`: an isomorphism keeps the stars. -/
theorem RayInjectiveCorrectSaturatedDiagram.HasVertexAt.of_class {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {d : RayInjectiveCorrectSaturatedDiagram Ψ A} {o : Nat}
    (h : d.HasVertexAt o) (ε : DiagramOver Ψ A) (hε : sourceDiagramOf ε = d.val.val) :
    ∃ v, ε.diagram.presentation.map.vertex v = o := by
  obtain ⟨δ, hδ, v, hv⟩ := h
  obtain ⟨iso⟩ := Quotient.exact (hδ.trans hε.symm)
  exact ⟨iso.vertex.forward v, (iso.starLabel v).symm.trans hv⟩

/-- The **class of the component** of `o`: the class of the component's diagram,
correct and saturated (#202). When the component is a tree, it is the only correct
saturated class at its stars (`RawConstellation.TreeComponent.eq_componentClass`):
thesis §62.16 for that component, renaming links being its exactness, and the monovalent
case of ES2022 Lemma 3.12, under unique partners. -/
noncomputable def RawConstellation.componentClass (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) (o : Φ.Occurrence) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (Φ.componentDiagram N o.val hN hup o.property)),
      Φ.componentDiagram_rayInjective hN hup o.property⟩,
    Φ.componentDiagram_saturated hN hup o.property,
    Φ.componentDiagram_correct hN hup hlink o.property⟩

/-- **The stars of a component's class are the stars of the component.** -/
theorem RawConstellation.componentClass_hasVertexAt_iff (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) (o : Φ.Occurrence) {j : Nat} :
    (Φ.componentClass hN hup hlink o).HasVertexAt j ↔ j ∈ Φ.component B N o.val := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ :=
      h.of_class (presentedDiagramOver (Φ.componentDiagram N o.val hN hup o.property)) rfl
    rw [← hw]
    exact List.getElem_mem w.isLt
  · intro hj
    exact ⟨_, rfl, Φ.componentVertex N o.val hj, Φ.componentVertex_label hj⟩

/-- **A tree component's class is the only correct saturated class at its stars**:
a class with a vertex at `o`, whose component is a tree, is that component's class.
Its representative on `Φ` (`RayInjectiveCorrectSaturatedDiagram.onRaw`) has a vertex
at `o`, so it is isomorphic to the component's diagram
(`RawConstellation.TreeComponent.iso`). -/
theorem RawConstellation.TreeComponent.eq_componentClass {o : Φ.Occurrence}
    (htree : Φ.TreeComponent B N o.val) (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (hlink : Φ.RenamingLinked B) {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B}
    (hd : d.HasVertexAt o.val) : d = Φ.componentClass hN hup hlink o := by
  obtain ⟨v, hv⟩ := hd.of_class (presentedDiagramOver d.onRaw) d.onRaw_class
  exact Subtype.ext (Subtype.ext (d.onRaw_class.symm.trans (sourceDiagram_eq_of_iso
    (htree.iso hN hup o.property d.onRaw d.onRaw_rayInjective d.onRaw_saturated hv))))

/-- The **class of the component** of `o`, when every diagram for `B` is correct
(`RawConstellation.DiagramsCorrect`): the class of the component's diagram, as in
`RawConstellation.componentClass`, which is the case of renaming links
(`RawConstellation.componentClass_eq_componentClassOf`). -/
noncomputable def RawConstellation.componentClassOf (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B) (o : Φ.Occurrence) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (Φ.componentDiagram N o.val hN hup o.property)),
      Φ.componentDiagram_rayInjective hN hup o.property⟩,
    Φ.componentDiagram_saturated hN hup o.property, hcorr _⟩

/-- With renaming links, the two are one class. -/
theorem RawConstellation.componentClass_eq_componentClassOf (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) (o : Φ.Occurrence) :
    Φ.componentClass hN hup hlink o = Φ.componentClassOf hN hup hlink.diagramsCorrect o :=
  rfl

/-- **A tree component's class is the only correct saturated class at its stars**, when
every diagram is correct. -/
theorem RawConstellation.TreeComponent.eq_componentClassOf {o : Φ.Occurrence}
    (htree : Φ.TreeComponent B N o.val) (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (hcorr : Φ.DiagramsCorrect B) {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B}
    (hd : d.HasVertexAt o.val) : d = Φ.componentClassOf hN hup hcorr o := by
  obtain ⟨v, hv⟩ := hd.of_class (presentedDiagramOver d.onRaw) d.onRaw_class
  exact Subtype.ext (Subtype.ext (d.onRaw_class.symm.trans (sourceDiagram_eq_of_iso
    (htree.iso hN hup o.property d.onRaw d.onRaw_rayInjective d.onRaw_saturated hv))))

/-- **When every component is a tree, every class is a component's class**: a class
has a vertex, at some star, and that star's component's class is the only one
there. -/
theorem RawConstellation.exists_eq_componentClass (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) :
    ∃ o : Φ.Occurrence, d = Φ.componentClass hN hup hlink o := by
  let v : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  let o : Φ.Occurrence :=
    ⟨d.onRaw.presentation.map.vertex v, d.onRaw.presentation.map.vertexDefined v⟩
  exact ⟨o, (htree o).eq_componentClass (o := o) hN hup hlink
    ⟨presentedDiagramOver d.onRaw, d.onRaw_class, v, rfl⟩⟩

/-- **When every component is a tree, every class is a component's class**, when every
diagram is correct. -/
theorem RawConstellation.exists_eq_componentClassOf (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) :
    ∃ o : Φ.Occurrence, d = Φ.componentClassOf hN hup hcorr o := by
  let v : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
  let o : Φ.Occurrence :=
    ⟨d.onRaw.presentation.map.vertex v, d.onRaw.presentation.map.vertexDefined v⟩
  exact ⟨o, (htree o).eq_componentClassOf (o := o) hN hup hcorr
    ⟨presentedDiagramOver d.onRaw, d.onRaw_class, v, rfl⟩⟩

/-- **The stars of a component's class are the stars of the component**, when every
diagram is correct. -/
theorem RawConstellation.componentClassOf_hasVertexAt_iff (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B) (o : Φ.Occurrence) {j : Nat} :
    (Φ.componentClassOf hN hup hcorr o).HasVertexAt j ↔ j ∈ Φ.component B N o.val := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ :=
      h.of_class (presentedDiagramOver (Φ.componentDiagram N o.val hN hup o.property)) rfl
    rw [← hw]
    exact List.getElem_mem w.isLt
  · intro hj
    exact ⟨_, rfl, Φ.componentVertex N o.val hj, Φ.componentVertex_label hj⟩

/-- **When every component is a tree, two stars have one component class exactly when
they are linked**, when every diagram is correct. -/
theorem RawConstellation.componentClassOf_eq_iff (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) (o o' : Φ.Occurrence) :
    Φ.componentClassOf hN hup hcorr o = Φ.componentClassOf hN hup hcorr o' ↔
      Φ.LinkReach B o.val o'.val := by
  constructor
  · intro h
    have hv := (Φ.componentClassOf_hasVertexAt_iff hN hup hcorr o').mpr
      (Φ.self_mem_component hN o'.property)
    rw [← h] at hv
    exact (Φ.mem_component.mp ((Φ.componentClassOf_hasVertexAt_iff hN hup hcorr o).mp hv)).2.2
  · intro h
    exact (htree o').eq_componentClassOf hN hup hcorr
      ((Φ.componentClassOf_hasVertexAt_iff hN hup hcorr o).mpr
        (Φ.mem_component.mpr ⟨hN _ o'.property, o'.property, h⟩))

/-- **When every component is a tree, two stars have one component class exactly when
they are linked.** -/
theorem RawConstellation.componentClass_eq_iff (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) (o o' : Φ.Occurrence) :
    Φ.componentClass hN hup hlink o = Φ.componentClass hN hup hlink o' ↔
      Φ.LinkReach B o.val o'.val := by
  constructor
  · intro h
    have hv := (Φ.componentClass_hasVertexAt_iff hN hup hlink o').mpr
      (Φ.self_mem_component hN o'.property)
    rw [← h] at hv
    exact (Φ.mem_component.mp ((Φ.componentClass_hasVertexAt_iff hN hup hlink o).mp hv)).2.2
  · intro h
    exact (htree o').eq_componentClass hN hup hlink
      ((Φ.componentClass_hasVertexAt_iff hN hup hlink o).mpr
        (Φ.mem_component.mpr ⟨hN _ o'.property, o'.property, h⟩))

/-- **The census**: when every component is a tree, the correct saturated classes
correspond one to one to the components. Given one star `occ i` of each component,
every star being reached from one of them and none from another, the class of
index `i` is the class of `occ i`'s component. -/
noncomputable def RawConstellation.componentCensus (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) {ι : Type}
    (occ : ι → Φ.Occurrence) (hcover : ∀ o : Φ.Occurrence, ∃ i, Φ.LinkReach B (occ i).val o.val)
    (hsep : ∀ i j, Φ.LinkReach B (occ i).val (occ j).val → i = j) :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) ι :=
  (IndexBijection.ofBijective (fun i => Φ.componentClass hN hup hlink (occ i))
    (fun i j h => hsep i j ((Φ.componentClass_eq_iff hN hup hlink htree _ _).mp h))
    (fun d => by
      obtain ⟨o, rfl⟩ := Φ.exists_eq_componentClass hN hup hlink htree d
      obtain ⟨i, hi⟩ := hcover o
      exact ⟨i, (Φ.componentClass_eq_iff hN hup hlink htree _ _).mpr hi⟩)).symm

/-- **The execution has one star for each component**: when every component is a tree,
`Ex_B(Φ)` is presented, up to equivalence, by placing at distinct numbers `code i`
stars presenting the entries of the classes of the components of the `occ i`. -/
theorem rayInjectiveExecutionRaw_presentationEquivalent_components
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (htree : ∀ o : Φ.Occurrence, Φ.TreeComponent B N o.val) {ι : Type}
    (occ : ι → Φ.Occurrence) (hcover : ∀ o : Φ.Occurrence, ∃ i, Φ.LinkReach B (occ i).val o.val)
    (hsep : ∀ i j, Φ.LinkReach B (occ i).val (occ j).val → i = j) {code : ι → Nat}
    (hc : Function.Injective code) {star : ι → RawStar σ}
    (hs : ∀ i, (Quotient.mk _ (star i) : UnorderedAlphaStar σ) =
      rayInjectiveExecution hMGU (Φ.componentClass hN hup hlink (occ i))) :
    (rayInjectiveExecutionRaw hMGU Φ B).PresentationEquivalent
      (RawConstellation.ofFamily code star) := by
  let c := Φ.componentCensus hN hup hlink htree occ hcover hsep
  exact ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective hc c
    fun d => Quotient.exact ((UnorderedAlphaStar.rep_spec _).trans
      ((congrArg (rayInjectiveExecution hMGU) (c.leftInv d)).symm.trans (hs _).symm))⟩

/-- **A star with no ray for `B` is its own component**: the class of its component
is the class of the one-vertex diagram on it. -/
theorem RawConstellation.componentClass_eq_single (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) (o : Φ.Occurrence)
    (hno : ∀ r : IndexedRay Φ o.val, ¬ HasSelectedColour B r.value) :
    sourceDiagramOf (DiagramOver.single B o) = (Φ.componentClass hN hup hlink o).val.val := by
  have key : ∀ {j : Nat} (r : IndexedRay Φ j), j = o.val → ¬ HasSelectedColour B r.value :=
    fun r h => by
      subst h
      exact hno r
  have hsat : RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver
      (PresentedDiagram.single B o)), DiagramOver.single_rayInjective o⟩ :
        RayInjectiveDiagram (quotientOfRaw Φ) B) := by
    apply rayInjectiveSaturated_of_not_linkable
    rintro p - ⟨out, d, hd, -⟩
    cases out with
    | true => exact key d.left hd d.dual.1
    | false => exact key d.right hd d.dual.2.1
  exact sourceDiagram_eq_of_iso ((Φ.treeComponent_of_noSelected hno).iso hN hup o.property
    (PresentedDiagram.single B o) (DiagramOver.single_rayInjective o) hsat
    (v₀ := ⟨0, Nat.zero_lt_one⟩) rfl)

/-- **The entry of a star with no ray for `B` is the star itself**, as with no link at
all (#179's `rayInjectiveExecution_single`). -/
theorem RawConstellation.componentClass_entry_of_noSelected
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (o : Φ.Occurrence) (hno : ∀ r : IndexedRay Φ o.val, ¬ HasSelectedColour B r.value) :
    rayInjectiveExecution hMGU (Φ.componentClass hN hup hlink o) = Quotient.mk _ (Φ.starAt o) :=
  rayInjectiveExecution_of_single hMGU (Φ.componentClass_eq_single hN hup hlink o hno)

end Census

end TranscendentalSyntax.SourceStellar
