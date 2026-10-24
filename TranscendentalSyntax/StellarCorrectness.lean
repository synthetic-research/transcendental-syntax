import TranscendentalSyntax.CorrectionGraphs
import TranscendentalSyntax.DependencyCycles
import TranscendentalSyntax.ProofStructureTestUnion

/-!
# The stellar correctness criterion: ES2022 Thm 4.31 and Cor 4.32

ES2022 Thm 4.31 tests a proof-structure `S` by executing, for each switching
`ϕ`, its test beside its vehicle, `Φ_ϕ = Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S` for `{±c, ±t}`: `S` is
MLL-certifiable exactly when every `Ex(Φ_ϕ)` is the star of its conclusions' roots
`[p_{v₁}(X), …, p_{vₙ}(X)]`. Cor 4.32 reads, for one switching, an acyclic
`S^ϕ` as `|Ex_A(Φ_ϕ)| < ∞`, a tree as `|Ex(Φ_ϕ)| = 1`, and a tree again as `Φ_ϕ` normalising
into the star of its uncoloured rays. This module assembles both, for well-formed cut-free
structures, from #234's Lemma 4.28 (the dependency graph of `Φ_ϕ` is acyclic, or connected,
exactly when `S^ϕ` is), #237 (an acyclic union has one class per component, and a connected one
the roots' star as entry) and #231 with #238 (a cycle of the dependency graph gives infinitely
many classes).

- **Thm 4.31, counting classes** (`ProofStructure.correctMLL_iff_passesTest`): a well-formed,
  well-typed, cut-free structure is `CorrectMLL` exactly when it has a live position and, for
  every switching, the test beside its vehicle has exactly one correct saturated class, whose
  entry is the roots' star (`ProofStructure.PassesTest`). One class makes the dependency graph
  acyclic (#238) and connected (#237).
- **Thm 4.31, on sets of entries** (`ProofStructure.correctMLL_iff_passesTestEntries`), for a
  structure with a conclusion: the execution's one entry is the roots' star
  (`ProofStructure.PassesTestEntries`). A cycle whose component has a free ray gives infinitely
  many entries. A cycle in a closed component (`RawConstellation.ClosedComponent`: no free ray)
  gives the entry `[]` (`RawConstellation.entry_eq_empty_of_closedComponent`), which a
  conclusion's root tells apart from the roots' star
  (`ProofStructure.union_acyclic_of_singleEntry`).
- **Thm 4.31 through `⊥^R`** (`ProofStructure.correctMLL_iff_orthogonalRootsClasses`,
  `ProofStructure.correctMLL_iff_orthogonalRoots`), with #204's `Roots`, as printed.
- **Cor 4.32, for each switching:**
  - first point, counting classes: `S^ϕ` is acyclic exactly when `Φ ⊥^fin Ψ` counting classes
    (`ProofStructure.forest_iff_orthogonalFinClasses`);
  - first point, on sets of entries: an acyclic `S^ϕ` gives finitely many entries
    (`ProofStructure.orthogonalFin_of_forest`), and exactly, the entries are finitely many when
    every component that is not a tree is closed (`ProofStructure.orthogonalFin_iff_closedComponents`,
    from the general `RawConstellation.finiteEntries_iff_closedComponents`). So the converse
    fails on sets: a switched par can detach a sub-net with a cycle, without any cut
    (`StellarCorrectnessExamples.cor4_32_first_point_fails_on_sets`);
  - second point: acyclic and connected exactly when `⊥^1`, counting classes, for a structure
    with a live position (`ProofStructure.forest_connected_iff_orthogonalOneClasses`), and on
    sets, for one with a conclusion (`ProofStructure.forest_connected_iff_orthogonalOne`);
  - third point: the same with `⊥^R` (`ProofStructure.forest_connected_iff_orthogonalRootsClasses`,
    `ProofStructure.forest_connected_iff_orthogonalRoots`).
- **MLL+MIX** (`ProofStructure.correctMIX_iff_orthogonalFinClasses`): `CorrectMIX` exactly when
  every test beside its vehicle has finitely many classes. On sets, `CorrectMIX` gives finitely
  many entries (`ProofStructure.orthogonalFin_of_correctMIX`); the converse holds over all
  switchings, since another switching reattaches a detached cycle to a conclusion
  (`StellarCorrectnessMix`).
- **Membership** (`ProofStructure.mem_of_correctMLL`): for an MLL-correct structure, the behaviour
  of the vehicle contains each test and its execution, for `⊥^fin` and `⊥^1`, in both readings.
- **General facts:** sizes of stars (`UnorderedAlphaStar.size_mk`,
  `UnorderedAlphaStar.size_empty`), unique partners on a set of stars closed under links
  (`RawConstellation.UniquePartners.restrict_of_closed`), components inside such a set
  (`RawConstellation.component_subset_of_closed`) and inside an acyclic part
  (`RawConstellation.treeComponent_of_subset`).

Scope: ES2022 Thm 4.31 and Cor 4.32, for well-formed, well-typed, cut-free structures, as the
library reconstructs them: the ray-injective execution, with entries under `hMGU` and #204's
`Roots`, as printed. `CorrectMLL` and `CorrectMIX` (`ProofStructures`: every switching graph a
tree, or a forest) are the criterion's conditions. ES2022 identifies them with MLL- and
MLL+MIX-certifiability through Thms 4.26 and 4.25, which it cites and which are not proved
here; read for the library's structures, those need at least a typing and, for MLL+MIX, a
nonempty structure (`ProofStructures`). Read for unlabelled structures, the printed criterion
fails with cuts: `CertifiabilityExamples.untypedCorrect` (`Calibration`) passes every test and
has no typing (#250). Thesis Thm 68.19 and Cor 68.21 state the criterion in
another encoding, which is not formalised: vertex symbols as colours with no constant `g`, the
head-polarised vehicle `Φ^ax+`, and a pre-executed test. Both readings of `|Ex|` are given: they agree on Thm
4.31 and on Cor 4.32's second and third points, and part ways on its first point, where the
reading on sets misses cycles in closed components. That failure is proved in this
reconstruction. ES2022's Def 2.27 takes every correct saturated diagram, not only the
ray-injective ones; that its execution fails the same way is not shown here, though the
printed proof's step from infinitely many diagrams to infinitely many entries is the gap.
Structures with cuts are #135's T5.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Closed components and the entries counted as a set -/

section Closed

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

private theorem linkReach_trans' {i j k : Nat} (h₁ : Φ.LinkReach B i j)
    (h₂ : Φ.LinkReach B j k) : Φ.LinkReach B i k := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hl ih => exact .tail ih hl

private theorem linkReach_symm' {i j : Nat} (h : Φ.LinkReach B i j) : Φ.LinkReach B j i := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      exact linkReach_trans' (.tail .refl ⟨s, r, hd.symm⟩) ih

/-- The number of rays of a star's class is the star's. -/
theorem UnorderedAlphaStar.size_mk (a : RawStar σ) :
    UnorderedAlphaStar.size (Quotient.mk (RawStar.variantSetoid σ) a) = a.1 :=
  rfl

/-- The empty star has no ray. -/
theorem UnorderedAlphaStar.size_empty :
    UnorderedAlphaStar.size (UnorderedAlphaStar.empty : UnorderedAlphaStar σ) = 0 :=
  rfl

/-- The component of `o` is **closed** for `B`: every ray of its stars has a colour in `B`, so
none can be a free ray of a saturated diagram over it. -/
def RawConstellation.ClosedComponent (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (N o : Nat) : Prop :=
  ∀ j ∈ Φ.component B N o, ∀ r : IndexedRay Φ j, HasSelectedColour B r.value

/-- **A class at a closed component has the empty entry** `[]`: under unique partners, every
ray of its stars is at an edge of a saturated representative (#207's
`RawConstellation.UniquePartners.exists_edge_at`), so the representative is closed (#136's
`rayInjectiveExecution_ofClosed`). -/
theorem RawConstellation.entry_eq_empty_of_closedComponent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) {o : Nat}
    (hv : ∃ v, d.onRaw.presentation.map.vertex v = o) (hcl : Φ.ClosedComponent B N o) :
    rayInjectiveExecution hMGU d = UnorderedAlphaStar.empty := by
  obtain ⟨v₀, hv₀⟩ := hv
  have hi := d.onRaw_rayInjective
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ hi).mp d.onRaw_saturated
  have hK := Φ.mem_component_of_vertex hN d.onRaw hv₀
  have hclosed : DiagramClosed (presentedDiagramOver d.onRaw) := by
    rintro ⟨q, havail, hinc⟩
    obtain ⟨r, hr⟩ := (presentedDiagramOver d.onRaw).rawRayAtAvailablePort q havail
    obtain ⟨e, he⟩ := hup.exists_edge_at d.onRaw hsat q.vertex rfl r (hcl _ (hK q.vertex) r)
    apply hinc
    have hq : (⟨q.vertex, r.index.val⟩ : RayPort d.onRaw.presentation.graph) = q := by
      rw [hr]
      rfl
    rw [← hq]
    exact ⟨e, he⟩
  have hd : d = RayInjectiveCorrectSaturatedDiagram.ofClosed (presentedDiagramOver d.onRaw) hi
      hclosed d.onRaw_correct :=
    Subtype.ext (Subtype.ext d.onRaw_class.symm)
  rw [hd]
  exact rayInjectiveExecution_ofClosed hMGU _ hi hclosed _

/-- A star of the restriction to `K` is in `K`, at either end of a traversal. -/
private theorem tail_mem_of_restrict {K : List Nat} (t : DependencyDart (Φ.restrict K) B) :
    t.tail ∈ K := by
  unfold DependencyDart.tail
  split
  · exact t.link.right.mem_of_restrict
  · exact t.link.left.mem_of_restrict

/-- **ES2022 Cor 4.32's first point, on sets of entries**: under bounded support, unique partners
and renaming links, the execution has finitely many entries exactly when every component that is
not a tree is closed. A tree component has one class (#207); a closed component's classes all
have the entry `[]`, however many there are; and a cycle in a component with a free ray gives
ever longer entries (#238). So, counted as a set, finitely many entries do not give an acyclic
dependency graph: a cycle may sit in a closed component. -/
theorem RawConstellation.finiteEntries_iff_closedComponents
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) :
    FiniteEntries (rayInjectiveExecutionEntries hMGU Φ B) ↔
      ∀ o : Φ.Occurrence, ¬ Φ.TreeComponent B N o.val → Φ.ClosedComponent B N o.val := by
  classical
  constructor
  · intro hf o hnt
    refine Classical.byContradiction fun hcl => ?_
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hcl
    obtain ⟨hjK, hr⟩ := not_imp.mp hj
    obtain ⟨r, hr⟩ := Classical.not_forall.mp hr
    obtain ⟨t, ht⟩ := Classical.not_forall.mp hnt
    obtain ⟨l, hl⟩ := Classical.not_forall.mp ht
    obtain ⟨hw, hcyc⟩ := not_imp.mp hl
    have htK := tail_mem_of_restrict t
    obtain ⟨-, -, hot⟩ := Φ.mem_component.mp htK
    obtain ⟨hjN, hjs, hoj⟩ := Φ.mem_component.mp hjK
    exact RawConstellation.not_finiteEntries_of_closedWalk hMGU hN hup hlink hw.unrestrict
      (Classical.not_not.mp hcyc)
      ⟨j, Φ.mem_component.mpr ⟨hjN, hjs, linkReach_trans' (linkReach_symm' hot) hoj⟩, r, hr⟩ hf
  · intro h
    refine ⟨UnorderedAlphaStar.empty :: (List.range N).filterMap (fun i =>
        if hi : (Φ i).isSome then
          some (rayInjectiveExecution hMGU (Φ.componentClass hN hup hlink ⟨i, hi⟩))
        else none), ?_⟩
    rintro s ⟨d, rfl⟩
    let v : Fin d.onRaw.presentation.graph.vertexCount := ⟨0, d.onRaw.connected.1⟩
    let o : Φ.Occurrence :=
      ⟨d.onRaw.presentation.map.vertex v, d.onRaw.presentation.map.vertexDefined v⟩
    by_cases ht : Φ.TreeComponent B N o.val
    · rw [ht.eq_componentClass (o := o) hN hup hlink ⟨presentedDiagramOver d.onRaw,
        d.onRaw_class, v, rfl⟩]
      refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr
        ⟨o.val, List.mem_range.mpr (hN o.val o.property), ?_⟩)
      simp [o.property]
    · rw [Φ.entry_eq_empty_of_closedComponent hMGU hN hup d ⟨v, rfl⟩ (h o ht)]
      exact List.mem_cons_self

/-- **Unique partners pass to the stars of a set closed under links.** -/
theorem RawConstellation.UniquePartners.restrict_of_closed (hup : Φ.UniquePartners B)
    {K : List Nat} (hK : ∀ {i j : Nat}, i ∈ K → Φ.Linked B i j → j ∈ K) :
    (Φ.restrict K).UniquePartners B := by
  intro i r hr
  obtain ⟨j, s, hd, huniq⟩ := hup r.unrestrict hr
  have hj : j ∈ K := hK r.mem_of_restrict ⟨r.unrestrict, s, hd⟩
  exact ⟨j, s.restrict hj, hd, fun j' s' hd' => huniq j' s'.unrestrict hd'⟩

/-- **A component inside a set closed under links stays there.** -/
theorem RawConstellation.component_subset_of_closed {K : List Nat}
    (hK : ∀ {i j : Nat}, i ∈ K → Φ.Linked B i j → j ∈ K) {o : Nat} (ho : o ∈ K) :
    ∀ j ∈ Φ.component B N o, j ∈ K := by
  intro j hj
  obtain ⟨-, -, hreach⟩ := Φ.mem_component.mp hj
  clear hj
  induction hreach with
  | refl => exact ho
  | tail _ hl ih => exact hK ih hl

/-- **A component inside an acyclic part is a tree**: restricting to the component's stars
restricts the part (#207's `DependencyAcyclic.restrict`). -/
theorem RawConstellation.treeComponent_of_subset {K : List Nat}
    (hK : DependencyAcyclic (Φ.restrict K) B) {o : Nat}
    (hsub : ∀ j ∈ Φ.component B N o, j ∈ K) : Φ.TreeComponent B N o := by
  have heq : Φ.restrict (Φ.component B N o) = (Φ.restrict K).restrict (Φ.component B N o) := by
    funext j
    by_cases hj : j ∈ Φ.component B N o
    · simp [RawConstellation.restrict, hj, hsub j hj]
    · simp [RawConstellation.restrict, hj]
  unfold RawConstellation.TreeComponent
  rw [heq]
  exact hK.restrict _

end Closed

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## A test beside its vehicle -/

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **#202's three conditions for a test beside its vehicle** (#237): bounded support, unique
partners, and renaming links, from equal links. -/
theorem union_conditions (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    ∃ N, (R.disjointUnion V).SupportBelow N ∧ (R.disjointUnion V).UniquePartners selectCT ∧
      (R.disjointUnion V).RenamingLinked selectCT :=
  let ⟨N, hN⟩ := test_vehicle_supportBelow hR hV
  ⟨N, hN, test_vehicle_uniquePartners hwf hcut hR hV,
    RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hR hV)⟩

/-- **A structure with a live position puts a star in the union**: the star that carries the
position's positive `c`-key (#234's `union_carries_of_keyInUse`). -/
theorem union_occurrence (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) (hlive : p.live ≠ []) :
    Nonempty (R.disjointUnion V).Occurrence := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hlive
  obtain ⟨k, r, -⟩ := union_carries_of_keyInUse hwf hcut hR hV (κ := .c true u) hu
  exact ⟨⟨k, r.isSome⟩⟩

/-- **A structure with a conclusion has a live position.** -/
theorem live_ne_nil_of_conclusions (hc : p.conclusions ≠ []) : p.live ≠ [] := fun h =>
  hc (by unfold conclusions; rw [h]; rfl)

/-- **One class makes the union's dependency graph acyclic** (#238's
`RawConstellation.dependencyAcyclic_of_singleClass`). -/
theorem union_acyclic_of_singleClass (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (h : (R.disjointUnion V).SingleClass selectCT) : DependencyAcyclic (R.disjointUnion V) selectCT :=
  let ⟨_, hN, hup, hlink⟩ := union_conditions hwf hcut hR hV
  RawConstellation.dependencyAcyclic_of_singleClass hN hup hlink h

/-- **And connected**: when the graph is acyclic, two stars that do not reach each other have
two component classes (#237's `RawConstellation.not_singleClass_of_not_reach`). -/
theorem union_linkConnected_of_singleClass (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (h : (R.disjointUnion V).SingleClass selectCT) :
    (R.disjointUnion V).LinkConnected selectCT := by
  obtain ⟨N, hN, hup, hlink⟩ := union_conditions hwf hcut hR hV
  have hac := union_acyclic_of_singleClass hwf hcut hR hV h
  intro i j hi hj
  exact Classical.byContradiction fun hsep => RawConstellation.not_singleClass_of_not_reach hN hup
    hlink (fun o => hac.treeComponent N o.val) (o := ⟨i, hi⟩) (o' := ⟨j, hj⟩) hsep h

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **One entry, counted as a set, makes the union's dependency graph acyclic**, when the
structure has a conclusion. A cycle whose component has a free ray gives infinitely many
entries (#238). A cycle in a closed component gives the entry `[]`
(`RawConstellation.entry_eq_empty_of_closedComponent`), while the first conclusion's component
gives an entry with its root (#237's `componentClass_entry`): two entries. -/
theorem union_acyclic_of_singleEntry (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) (hc : p.conclusions ≠ [])
    (h : SingleEntry (rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT)) :
    DependencyAcyclic (R.disjointUnion V) selectCT := by
  obtain ⟨-, atoms, hatoms, hRL⟩ := test?_stars hR
  have hRL' : R = RawConstellation.ofList (testStars p choices atoms) := hRL
  subst hRL'
  obtain ⟨N, hN, hup, hlink⟩ := union_conditions hwf hcut hR hV
  obtain ⟨s, hs⟩ := h
  have hfin : FiniteEntries (rayInjectiveExecutionEntries hMGU (testUnion p choices atoms V)
      selectCT) := ⟨[s], fun s' hs' => by rw [(hs s').mp hs']; exact List.mem_singleton_self _⟩
  intro t l hw hcyc
  by_cases hfree : ∃ j, j ∈ (testUnion p choices atoms V).component selectCT N t.tail ∧
      ∃ r : IndexedRay (testUnion p choices atoms V) j, ¬ HasSelectedColour selectCT r.value
  · exact RawConstellation.not_finiteEntries_of_closedWalk hMGU hN hup hlink hw hcyc hfree hfin
  · have hcl : (testUnion p choices atoms V).ClosedComponent selectCT N t.tail := fun j hj r =>
      Classical.byContradiction fun hr => hfree ⟨j, hj, r, hr⟩
    let ot : (testUnion p choices atoms V).Occurrence := ⟨t.tail, t.tail_isSome⟩
    have hv := (((testUnion p choices atoms V).componentClass_hasVertexAt_iff hN hup hlink ot).mpr
      ((testUnion p choices atoms V).self_mem_component hN ot.property)).of_class _
        ((testUnion p choices atoms V).componentClass hN hup hlink ot).onRaw_class
    have he₁ := (testUnion p choices atoms V).entry_eq_empty_of_closedComponent hMGU hN hup _ hv hcl
    have h0 : 0 < p.conclusions.length := List.length_pos_iff.mpr hc
    have hentry := componentClass_entry hMGU hwf hcut hR hatoms hV hN (conclusionOcc hcut h0)
    obtain ⟨k, -⟩ := hentry.2.2 0 h0
      ((testUnion p choices atoms V).self_mem_component hN (conclusionOcc hcut h0).property)
    have e₀ := (hs _).mp ⟨(testUnion p choices atoms V).componentClass hN hup hlink
      (conclusionOcc hcut h0), rfl⟩
    have e₁ := (hs _).mp ⟨(testUnion p choices atoms V).componentClass hN hup hlink ot, rfl⟩
    have hsize := congrArg UnorderedAlphaStar.size (e₀.trans e₁.symm)
    rw [hentry.1, he₁] at hsize
    rw [UnorderedAlphaStar.size_mk, UnorderedAlphaStar.size_empty] at hsize
    have hk := k.isLt
    omega

/-- **And connected**: two stars that do not reach each other, in an acyclic graph, give two
entries when the structure has a conclusion (#237). -/
theorem union_linkConnected_of_singleEntry (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) (hc : p.conclusions ≠ [])
    (h : SingleEntry (rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT)) :
    (R.disjointUnion V).LinkConnected selectCT := by
  have hac := union_acyclic_of_singleEntry hMGU hwf hcut hR hV hc h
  intro i j hi hj
  exact Classical.byContradiction fun hsep => (test_vehicle_not_orthogonalOne_of_disconnected hMGU
    hwf hcut hR hV hac (o := ⟨i, hi⟩) (o' := ⟨j, hj⟩) hsep hc).1 h

/-- **An acyclic connected union passes the test** (#237's
`test_vehicle_entries_of_connected`), when the structure has a live position. -/
theorem union_passes_of_acyclic_connected (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) (hlive : p.live ≠ [])
    (hac : DependencyAcyclic (R.disjointUnion V) selectCT)
    (hcon : (R.disjointUnion V).LinkConnected selectCT) :
    ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion V)) selectCT,
      (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = rootsStar p := by
  obtain ⟨o⟩ := union_occurrence hwf hcut hR hV hlive
  obtain ⟨-, -, d, hd, he⟩ := test_vehicle_entries_of_connected hMGU hwf hcut hR hV hac o
    (fun o' => hcon o.val o'.val o.property o'.property)
  exact ⟨d, hd, he⟩

end Union

/-! ## ES2022 Cor 4.32, for each switching -/

section Corollary

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **ES2022 Cor 4.32 (first point), counting classes**: for a well-formed cut-free structure
and a switching, `S^ϕ` is acyclic exactly when the union of the test and its vehicle has
finitely many correct saturated classes, `Φ ⊥^fin Ψ` counting classes. Lemma 4.28 (#234) and
#238. -/
theorem forest_iff_orthogonalFinClasses (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (p.switching choices).forest = true ↔ OrthogonalFinClasses selectCT R V := by
  obtain ⟨N, hN, hup, hlink⟩ := union_conditions hwf hcut hR hV
  rw [← dependencyAcyclic_iff_forest hwf hcut hR hV]
  exact (orthogonalFinClasses_iff_dependencyAcyclic hN hup hlink).symm

/-- **ES2022 Cor 4.32 (second point), counting classes**: for a structure with a live position,
`S^ϕ` is acyclic and connected exactly when the union has exactly one class, `Φ ⊥^1 Ψ`
counting classes. -/
theorem forest_connected_iff_orthogonalOneClasses (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (hlive : p.live ≠ []) :
    ((p.switching choices).forest = true ∧ (p.switching choices).connected = true) ↔
      OrthogonalOneClasses selectCT R V := by
  rw [← dependencyAcyclic_iff_forest hwf hcut hR hV, ← linkConnected_iff_connected hwf hcut hR hV]
  constructor
  · rintro ⟨hac, hcon⟩
    obtain ⟨o⟩ := union_occurrence hwf hcut hR hV hlive
    exact test_vehicle_orthogonalOneClasses_of_connected hwf hcut hR hV hac o
      (fun o' => hcon o.val o'.val o.property o'.property)
  · intro h
    exact ⟨union_acyclic_of_singleClass hwf hcut hR hV h,
      union_linkConnected_of_singleClass hwf hcut hR hV h⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Cor 4.32 (first point), on sets of entries, one way**: an acyclic `S^ϕ` gives
finitely many entries (#237). The converse fails: see `orthogonalFin_iff_closedComponents`. -/
theorem orthogonalFin_of_forest (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (h : (p.switching choices).forest = true) : OrthogonalFin hMGU selectCT R V :=
  test_vehicle_orthogonalFin_of_acyclic hMGU hwf hcut hR hV
    ((dependencyAcyclic_iff_forest hwf hcut hR hV).mpr h)

/-- **ES2022 Cor 4.32 (first point), on sets of entries, exactly**: the union of a test and its
vehicle has finitely many entries exactly when each of its components that is not a tree is
closed (`RawConstellation.finiteEntries_iff_closedComponents`). For a test, the closed
components are those without a conclusion's star (#237's `union_unselected`): a switched par
can detach a sub-net with a cycle, and its classes then all have the entry `[]`. -/
theorem orthogonalFin_iff_closedComponents (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {N : Nat}
    (hN : (R.disjointUnion V).SupportBelow N) :
    OrthogonalFin hMGU selectCT R V ↔ ∀ o : (R.disjointUnion V).Occurrence,
      ¬ (R.disjointUnion V).TreeComponent selectCT N o.val →
        (R.disjointUnion V).ClosedComponent selectCT N o.val :=
  RawConstellation.finiteEntries_iff_closedComponents hMGU hN
    (test_vehicle_uniquePartners hwf hcut hR hV)
    (RawConstellation.EqualLinked.renamingLinked (test_vehicle_equalLinked hwf hcut hR hV))

/-- **ES2022 Cor 4.32 (second point), on sets of entries**: for a structure with a conclusion,
`S^ϕ` is acyclic and connected exactly when the execution has exactly one entry, `Φ ⊥^1 Ψ`. -/
theorem forest_connected_iff_orthogonalOne (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) (hc : p.conclusions ≠ []) :
    ((p.switching choices).forest = true ∧ (p.switching choices).connected = true) ↔
      OrthogonalOne hMGU selectCT R V := by
  rw [← dependencyAcyclic_iff_forest hwf hcut hR hV, ← linkConnected_iff_connected hwf hcut hR hV]
  constructor
  · rintro ⟨hac, hcon⟩
    obtain ⟨o⟩ := union_occurrence hwf hcut hR hV (live_ne_nil_of_conclusions hc)
    exact test_vehicle_orthogonalOne_of_connected hMGU hwf hcut hR hV hac o
      (fun o' => hcon o.val o'.val o.property o'.property)
  · intro h
    exact ⟨union_acyclic_of_singleEntry hMGU hwf hcut hR hV hc h,
      union_linkConnected_of_singleEntry hMGU hwf hcut hR hV hc h⟩

/-- **ES2022 Cor 4.32 (third point), counting classes**: for a structure with a live position,
`S^ϕ` is acyclic and connected exactly when the union normalises into the star of its uncoloured
rays, `Φ ⊥^R Ψ` counting classes (#204's `Roots`, as printed). -/
theorem forest_connected_iff_orthogonalRootsClasses (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (hlive : p.live ≠ []) :
    ((p.switching choices).forest = true ∧ (p.switching choices).connected = true) ↔
      OrthogonalRootsClasses hMGU selectCT R V := by
  constructor
  · intro h
    have hac := (dependencyAcyclic_iff_forest hwf hcut hR hV).mpr h.1
    have hcon := (linkConnected_iff_connected hwf hcut hR hV).mpr h.2
    obtain ⟨o⟩ := union_occurrence hwf hcut hR hV hlive
    exact test_vehicle_orthogonalRootsClasses_of_connected hMGU hwf hcut hR hV hac o
      (fun o' => hcon o.val o'.val o.property o'.property)
  · rintro ⟨_, _, d, hd, _⟩
    exact (forest_connected_iff_orthogonalOneClasses hwf hcut hR hV hlive).mpr ⟨d, hd⟩

/-- **ES2022 Cor 4.32 (third point), on sets of entries**, for a structure with a conclusion. -/
theorem forest_connected_iff_orthogonalRoots (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) (hc : p.conclusions ≠ []) :
    ((p.switching choices).forest = true ∧ (p.switching choices).connected = true) ↔
      OrthogonalRoots hMGU selectCT R V := by
  constructor
  · intro h
    have hac := (dependencyAcyclic_iff_forest hwf hcut hR hV).mpr h.1
    have hcon := (linkConnected_iff_connected hwf hcut hR hV).mpr h.2
    obtain ⟨o⟩ := union_occurrence hwf hcut hR hV (live_ne_nil_of_conclusions hc)
    exact test_vehicle_orthogonalRoots_of_connected hMGU hwf hcut hR hV hac o
      (fun o' => hcon o.val o'.val o.property o'.property)
  · intro h
    exact (forest_connected_iff_orthogonalOne hMGU hwf hcut hR hV hc).mpr
      (OrthogonalRoots.orthogonalOne hMGU selectCT h)

end Corollary

/-! ## ES2022 Thm 4.31 -/

section Criterion

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The test passes, counting classes** (the equation of ES2022 Thm 4.31, with thesis
§69.4's classes): the union of the test and its vehicle has exactly one correct saturated
class, and its entry is the star of the conclusions' roots `[p_{v₁}(X), …, p_{vₙ}(X)]`. -/
def PassesTest (p : ProofStructure n) (R V : RawConstellation signature) : Prop :=
  ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (R.disjointUnion V)) selectCT,
    (∀ d', d' = d) ∧ rayInjectiveExecution hMGU d = rootsStar p

/-- **The test passes, on sets of entries** (ES2022 Def 2.27's execution as a set): its one
entry is the star of the conclusions' roots. -/
def PassesTestEntries (p : ProofStructure n) (R V : RawConstellation signature) : Prop :=
  ∀ s, rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT s ↔ s = rootsStar p

/-- Passing counting classes passes on sets. -/
theorem PassesTest.entries {R V : RawConstellation signature} (h : PassesTest hMGU p R V) :
    PassesTestEntries hMGU p R V := by
  obtain ⟨d, hd, he⟩ := h
  intro s
  constructor
  · rintro ⟨d', rfl⟩
    rw [hd d', he]
  · rintro rfl
    exact ⟨d, he⟩

/-- **ES2022 Thm 4.31, counting classes**: a well-formed, well-typed, cut-free structure is
MLL-correct (`CorrectMLL`: every switching graph is a tree) exactly when it has a live position
and, for every switching, its test beside its vehicle passes: exactly one correct saturated
class, whose entry is `[p_{v₁}(X), …, p_{vₙ}(X)]`. (⇒) is #234's Lemma 4.28
with #237. (⇐): one class makes the dependency graph acyclic (#238) and connected (#237), and
Lemma 4.28 carries both back to `S^ϕ`. -/
theorem correctMLL_iff_passesTest (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMLL = true ↔ p.live ≠ [] ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        p.test? choices = some R → p.testVehicle? = some V → PassesTest hMGU p R V := by
  rw [correctMLL_iff_dependency hwf hcut hty]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun choices R V hR hV => union_passes_of_acyclic_connected hMGU hwf hcut hR hV hne
      (h choices R V hR hV).1 (h choices R V hR hV).2⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun choices R V hR hV => ?_⟩
    obtain ⟨d, hd, -⟩ := h choices R V hR hV
    exact ⟨union_acyclic_of_singleClass hwf hcut hR hV ⟨d, hd⟩,
      union_linkConnected_of_singleClass hwf hcut hR hV ⟨d, hd⟩⟩

/-- **ES2022 Thm 4.31, on sets of entries**, for a structure with a conclusion: MLL-correct
exactly when, for every switching, the execution of the test beside its vehicle has exactly one
entry, `[p_{v₁}(X), …, p_{vₙ}(X)]`. For (⇐), a cycle whose component has a free ray gives
infinitely many entries; one in a closed component gives the entry `[]`
(`union_acyclic_of_singleEntry`). -/
theorem correctMLL_iff_passesTestEntries (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (hc : p.conclusions ≠ []) :
    p.CorrectMLL = true ↔ ∀ (choices : List Bool) (R V : RawConstellation signature),
      p.test? choices = some R → p.testVehicle? = some V → PassesTestEntries hMGU p R V := by
  constructor
  · intro h choices R V hR hV
    exact (((correctMLL_iff_passesTest hMGU hwf hcut hty).mp h).2 choices R V hR hV).entries hMGU
  · intro h
    refine (correctMLL_iff_dependency hwf hcut hty).mpr
      ⟨live_ne_nil_of_conclusions hc, fun choices R V hR hV => ?_⟩
    have hs : SingleEntry (rayInjectiveExecutionEntries hMGU (R.disjointUnion V) selectCT) :=
      ⟨_, h choices R V hR hV⟩
    exact ⟨union_acyclic_of_singleEntry hMGU hwf hcut hR hV hc hs,
      union_linkConnected_of_singleEntry hMGU hwf hcut hR hV hc hs⟩

/-- **Thm 4.31 through `⊥^R`, counting classes** (Cor 4.32's third point, for every switching):
MLL-correct exactly when the structure has a live position and, for every switching, the test
and its vehicle are orthogonal for `⊥^R` counting classes. -/
theorem correctMLL_iff_orthogonalRootsClasses (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMLL = true ↔ p.live ≠ [] ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        p.test? choices = some R → p.testVehicle? = some V →
          OrthogonalRootsClasses hMGU selectCT R V := by
  rw [correctMLL_iff]
  constructor
  · rintro ⟨-, hne, h⟩
    exact ⟨hne, fun choices R V hR hV => (forest_connected_iff_orthogonalRootsClasses hMGU hwf
      hcut hR hV hne).mp (h choices (test?_stars hR).1)⟩
  · rintro ⟨hne, h⟩
    refine ⟨hwf, hne, fun c hc => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hc)
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact (forest_connected_iff_orthogonalRootsClasses hMGU hwf hcut hR hV hne).mpr
      (h c R V hR hV)

/-- **Thm 4.31 through `⊥^R`, on sets of entries**, for a structure with a conclusion. -/
theorem correctMLL_iff_orthogonalRoots (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (hc : p.conclusions ≠ []) :
    p.CorrectMLL = true ↔ ∀ (choices : List Bool) (R V : RawConstellation signature),
      p.test? choices = some R → p.testVehicle? = some V → OrthogonalRoots hMGU selectCT R V := by
  rw [correctMLL_iff]
  constructor
  · rintro ⟨-, -, h⟩ choices R V hR hV
    exact (forest_connected_iff_orthogonalRoots hMGU hwf hcut hR hV hc).mp
      (h choices (test?_stars hR).1)
  · intro h
    refine ⟨hwf, live_ne_nil_of_conclusions hc, fun c hc' => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hc')
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact (forest_connected_iff_orthogonalRoots hMGU hwf hcut hR hV hc).mpr (h c R V hR hV)

/-- **For an MLL-correct structure, the behaviour of the vehicle contains each test and its
execution**, for `⊥^fin` and `⊥^1`, on sets of entries and counting classes (#237's
`test_vehicle_mem_of_connected`). -/
theorem mem_of_correctMLL (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (h : p.CorrectMLL = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) :
    ∀ O ∈ [OrthogonalFin hMGU selectCT, OrthogonalOne hMGU selectCT,
        OrthogonalFinClasses selectCT, OrthogonalOneClasses selectCT],
      PreBehaviour.orthogonal O (fun Φ' => Φ' = V) R ∧
        PreBehaviour.orthogonal O (fun Φ' => Φ' = V) (rayInjectiveExecutionRaw hMGU R selectCT) := by
  obtain ⟨hne, hd⟩ := (correctMLL_iff_dependency hwf hcut hty).mp h
  obtain ⟨o⟩ := union_occurrence hwf hcut hR hV hne
  exact test_vehicle_mem_of_connected hMGU hwf hcut hR hV (hd choices R V hR hV).1 o
    (fun o' => (hd choices R V hR hV).2 o.val o'.val o.property o'.property)

end Criterion

/-! ## MLL+MIX -/

section Mix

/-- **The MLL+MIX criterion, counting classes** (Cor 4.32's first point with #234's
`correctMIX_iff_dependencyAcyclic`): a well-formed, well-typed, cut-free structure is
MLL+MIX-correct (`CorrectMIX`: every switching graph is a forest) exactly when, for every
switching, its test beside its vehicle has finitely many classes, `Φ ⊥^fin Ψ` counting
classes. -/
theorem correctMIX_iff_orthogonalFinClasses (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMIX = true ↔ ∀ (choices : List Bool) (R V : RawConstellation signature),
      p.test? choices = some R → p.testVehicle? = some V → OrthogonalFinClasses selectCT R V := by
  rw [correctMIX_iff_dependencyAcyclic hwf hcut hty]
  constructor
  · intro h choices R V hR hV
    obtain ⟨N, hN, hup, hlink⟩ := union_conditions hwf hcut hR hV
    exact (orthogonalFinClasses_iff_dependencyAcyclic hN hup hlink).mpr (h choices R V hR hV)
  · intro h choices R V hR hV
    obtain ⟨N, hN, hup, hlink⟩ := union_conditions hwf hcut hR hV
    exact (orthogonalFinClasses_iff_dependencyAcyclic hN hup hlink).mp (h choices R V hR hV)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **On sets of entries, MLL+MIX-correctness gives finitely many entries for every
switching.** -/
theorem orthogonalFin_of_correctMIX (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (h : p.CorrectMIX = true)
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) : OrthogonalFin hMGU selectCT R V :=
  OrthogonalFinClasses.orthogonalFin hMGU selectCT
    ((correctMIX_iff_orthogonalFinClasses hwf hcut hty).mp h choices R V hR hV)

end Mix

end ProofStructure

end TranscendentalSyntax.MLL
