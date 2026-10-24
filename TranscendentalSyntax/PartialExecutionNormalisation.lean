import TranscendentalSyntax.Indexing
import TranscendentalSyntax.PartialExecutionRenaming

/-!
# Normalisation from unique partners

Normalisation (H2, `RawConstellation.Normalising`, #184) asks that every star of `Φ`
lie in a correct saturated class for `B`. This module gives a sufficient condition
on the rays of `Φ` alone:
- **Bounded support** (`RawConstellation.SupportBelow`): the stars of `Φ` are at
  indices below some `N`.
- **Unique partners** (`RawConstellation.UniquePartners`): every ray with a colour
  in `B` is dual for `B` to exactly one ray of `Φ`, at one star occurrence and one
  position.
- **Renaming links** (`RawConstellation.RenamingLinked`, #199): the colour-erased
  terms of any two rays dual for `B` are variants.

Under them every star lies in a correct saturated class for `B`
(`RawConstellation.UniquePartners.normalising`). Of the renaming links, the proof only
uses that every diagram is correct (`RawConstellation.DiagramsCorrect`), so the
general statement takes that instead
(`RawConstellation.UniquePartners.normalising_of_diagramsCorrect`). The class is that of the star's
**component** (`RawConstellation.componentDiagram`): the stars it reaches through
links for `B` (`RawConstellation.component`), each once, with one edge for each pair
of partners, oriented from the smaller of their positions, compared as pairs of a
star's index and a ray's position. Duality is symmetric (`Dual.symm`) and no ray is
dual to itself (`not_dual_self`), so partnership is an involution without fixed
points. The diagram is then
- connected, since every star of the component is reached through links;
- ray-injective, with simple ray links, since every ray has one partner and so is
  used by at most one edge;
- correct, by the solution that only identifies variables
  (`DiagramOver.renamingSolution`, #199);
- saturated, by #185's criterion, since every ray with a colour in `B` is used and
  no other ray is dual for `B` to anything.

The component may contain cycles, which correct diagrams allow, and an edge may join
two rays of one star. Neither finiteness of a component nor acyclicity is assumed
beyond the bounded support.

The condition is meant for the tests of ES2022 Def 4.27 (#198): in a well-formed
cut-free proof-structure, each `c`-ray `±c.p_v(g·X)` of a test is dual for `{±c}`
exactly to the ray `∓c.p_v(g·X)` of opposite sign with the same `v`. #203 proves
that instantiation (`ProofStructure.test?_uniquePartners`,
`ProofStructure.test?_normalising`, in `ProofStructureTestNormalisation`).

Scope: the ray-injective reconstruction of ES2022's diagrams and execution. The three
conditions are thesis §62.9's classes, one of them strengthened:
- bounded support, for some `N`, is finiteness;
- renaming links are the thesis's exactness, α-equivalent rays at each link, and that they
  make every diagram correct (`RawConstellation.RenamingLinked.diagramsCorrect`) is §62.14,
  for every diagram rather than only the saturated ones. ES2022 Def 3.9's exactness, each
  induced equation of the shape `t ?= t`, read literally is syntactic identity in a fixed
  presentation, which is stronger;
- unique partners is stronger than the thesis's determinism, which only asks that no ray be
  branching, of degree above one (§49.14): unique partners asks every ray with a colour in
  `B` to have degree exactly one, so that none of them is free. "Deterministic" is the
  thesis's word here: ES2022 Def 3.9 also calls replicating constellations deterministic,
  and their rays can branch.

When a component is a tree, its diagram is moreover the only ray-injective saturated
diagram through its stars, up to isomorphism, and its class is correct
(`RawConstellation.TreeComponent.iso`, `RawConstellation.componentClass`, in
`PartialExecutionTreeComponents`): thesis §62.16 for that component, and the monovalent
case of ES2022 Lemma 3.12, under unique partners. New mathematics: no source states H2,
nor that the three conditions give it without acyclicity. The condition is sufficient,
not necessary: a star may lie in a correct saturated class without every ray having a
unique partner.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The conditions -/

section Conditions

/-- **Bounded support**: every star of `Φ` is at an index below `N`. Some `N` bounds the
support exactly when `Φ` is finite in thesis §62.9's sense. -/
def RawConstellation.SupportBelow (Φ : RawConstellation σ) (N : Nat) : Prop :=
  ∀ i, (Φ i).isSome → i < N

/-- **Unique partners for `B`**: every ray of `Φ` with a colour in `B` is dual for
`B` to exactly one ray of `Φ`, at one star occurrence and one position, so it has
degree one (thesis §49.14). That is stronger than thesis §62.9's determinism, which
only asks that no ray have degree above one. -/
def RawConstellation.UniquePartners (Φ : RawConstellation σ) (B : Bool → Nat → Prop) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i), HasSelectedColour B r.value →
    ∃ (j : Nat) (s : IndexedRay Φ j), Dual B r.value s.value ∧
      ∀ (j' : Nat) (s' : IndexedRay Φ j'), Dual B r.value s'.value →
        j' = j ∧ s'.index.val = s.index.val

end Conditions

/-! ## Rays by their keys -/

section Keys

variable {Φ : RawConstellation σ}

/-- The **key** of a ray: its star's index and its position. -/
def IndexedRay.key {j : Nat} (r : IndexedRay Φ j) : Nat × Nat := (j, r.index.val)

/-- **Rays of one star with one position are equal.** -/
theorem IndexedRay.eq_of_index {j : Nat} (r s : IndexedRay Φ j)
    (h : r.index.val = s.index.val) : r = s := by
  cases r with
  | mk n star hr k =>
      cases s with
      | mk m other hs l =>
          have hstar : (⟨n, star⟩ : RawStar σ) = ⟨m, other⟩ := Option.some.inj (hr.symm.trans hs)
          cases hstar
          have hkl : k = l := Fin.ext h
          cases hkl
          rfl

/-- The strict lexicographic order on keys. -/
def KeyLt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

instance (a b : Nat × Nat) : Decidable (KeyLt a b) := by
  unfold KeyLt
  infer_instance

theorem KeyLt.irrefl (a : Nat × Nat) : ¬ KeyLt a a := by
  rintro (h | ⟨-, h⟩) <;> omega

theorem KeyLt.trans {a b c : Nat × Nat} (h₁ : KeyLt a b) (h₂ : KeyLt b c) : KeyLt a c := by
  unfold KeyLt at *
  omega

theorem KeyLt.total {a b : Nat × Nat} (h : a ≠ b) : KeyLt a b ∨ KeyLt b a := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  unfold KeyLt
  simp only [ne_eq, Prod.mk.injEq] at h ⊢
  omega

end Keys

/-! ## Partners -/

section Partners

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- The star of a ray's partner. -/
noncomputable def RawConstellation.UniquePartners.occ (hup : Φ.UniquePartners B) {i : Nat}
    (r : IndexedRay Φ i) (hr : HasSelectedColour B r.value) : Nat :=
  Classical.choose (hup r hr)

/-- A ray's **partner**. -/
noncomputable def RawConstellation.UniquePartners.ray (hup : Φ.UniquePartners B) {i : Nat}
    (r : IndexedRay Φ i) (hr : HasSelectedColour B r.value) : IndexedRay Φ (hup.occ r hr) :=
  Classical.choose (Classical.choose_spec (hup r hr))

theorem RawConstellation.UniquePartners.dual (hup : Φ.UniquePartners B) {i : Nat}
    (r : IndexedRay Φ i) (hr : HasSelectedColour B r.value) :
    Dual B r.value (hup.ray r hr).value :=
  (Classical.choose_spec (Classical.choose_spec (hup r hr))).1

/-- **The partner is the only ray dual to it**, as a key. -/
theorem RawConstellation.UniquePartners.key_eq (hup : Φ.UniquePartners B) {i j : Nat}
    (r : IndexedRay Φ i) (hr : HasSelectedColour B r.value) (s : IndexedRay Φ j)
    (hd : Dual B r.value s.value) : s.key = (hup.ray r hr).key := by
  obtain ⟨hj, hk⟩ := (Classical.choose_spec (Classical.choose_spec (hup r hr))).2 j s hd
  exact Prod.ext hj hk

/-- **The partner's partner is the ray**, as a key: duality is symmetric. -/
theorem RawConstellation.UniquePartners.key_partner_partner (hup : Φ.UniquePartners B) {i : Nat}
    (r : IndexedRay Φ i) (hr : HasSelectedColour B r.value)
    (hs : HasSelectedColour B (hup.ray r hr).value) :
    (hup.ray (hup.ray r hr) hs).key = r.key :=
  (hup.key_eq (hup.ray r hr) hs r (hup.dual r hr).symm).symm

/-- **Rays with one key have partners with one key.** -/
theorem RawConstellation.UniquePartners.key_congr (hup : Φ.UniquePartners B) {i j : Nat}
    (r : IndexedRay Φ i) (s : IndexedRay Φ j) (h : r.key = s.key)
    (hr : HasSelectedColour B r.value) (hs : HasSelectedColour B s.value) :
    (hup.ray r hr).key = (hup.ray s hs).key := by
  have hij : i = j := congrArg Prod.fst h
  subst hij
  obtain rfl : r = s := IndexedRay.eq_of_index r s (congrArg Prod.snd h)
  rfl

/-- **A ray's key differs from its partner's**: no ray is dual to itself. -/
theorem RawConstellation.UniquePartners.key_ne (hup : Φ.UniquePartners B) {i : Nat}
    (r : IndexedRay Φ i) (hr : HasSelectedColour B r.value) : r.key ≠ (hup.ray r hr).key := by
  intro h
  have hij : i = hup.occ r hr := congrArg Prod.fst h
  have hd := hup.dual r hr
  revert hd
  generalize hup.ray r hr = s at h
  generalize hup.occ r hr = j at hij s h
  subst hij
  obtain rfl : r = s := IndexedRay.eq_of_index r s (congrArg Prod.snd h)
  exact not_dual_self B r.value

end Partners

/-! ## The component of a star -/

section Component

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- Two stars are **linked** for `B` when a ray of the first is dual to a ray of the
second. -/
def RawConstellation.Linked (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (i j : Nat) : Prop :=
  ∃ (r : IndexedRay Φ i) (s : IndexedRay Φ j), Dual B r.value s.value

/-- **Reachability** through links. -/
inductive RawConstellation.LinkReach (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (o : Nat) :
    Nat → Prop
  | refl : RawConstellation.LinkReach Φ B o o
  | tail {j k : Nat} :
      RawConstellation.LinkReach Φ B o j → Φ.Linked B j k → RawConstellation.LinkReach Φ B o k

open Classical in
/-- The **component** of `o`: the stars below `N` that `o` reaches. -/
noncomputable def RawConstellation.component (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (N o : Nat) : List Nat :=
  (List.range N).filter fun j => decide ((Φ j).isSome ∧ Φ.LinkReach B o j)

theorem RawConstellation.mem_component {N o j : Nat} :
    j ∈ Φ.component B N o ↔ j < N ∧ (Φ j).isSome ∧ Φ.LinkReach B o j := by
  unfold RawConstellation.component
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]

theorem RawConstellation.component_nodup (N o : Nat) : (Φ.component B N o).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem RawConstellation.isSome_of_mem_component {N o j : Nat} (h : j ∈ Φ.component B N o) :
    (Φ j).isSome :=
  (Φ.mem_component.mp h).2.1

theorem RawConstellation.self_mem_component {N o : Nat} (hN : Φ.SupportBelow N)
    (ho : (Φ o).isSome) : o ∈ Φ.component B N o :=
  Φ.mem_component.mpr ⟨hN o ho, ho, .refl⟩

/-- A star of a ray is present. -/
theorem IndexedRay.isSome {j : Nat} (r : IndexedRay Φ j) : (Φ j).isSome := by
  rw [r.found]
  rfl

/-- **The component is closed under links.** -/
theorem RawConstellation.mem_component_of_linked {N o j k : Nat} (hN : Φ.SupportBelow N)
    (hj : j ∈ Φ.component B N o) (hl : Φ.Linked B j k) : k ∈ Φ.component B N o := by
  obtain ⟨-, -, hreach⟩ := Φ.mem_component.mp hj
  have ⟨_, s, _⟩ := hl
  exact Φ.mem_component.mpr ⟨hN k s.isSome, s.isSome, hreach.tail hl⟩

end Component

/-! ## The component's diagram -/

section Diagram

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

variable (N o : Nat)

/-- The vertex of a star of the component. -/
noncomputable def RawConstellation.componentVertex {j : Nat} (hj : j ∈ Φ.component B N o) :
    Fin (Φ.component B N o).length :=
  ⟨(Φ.component B N o).idxOf j, List.idxOf_lt_length_iff.mpr hj⟩

variable {N o}

theorem RawConstellation.componentVertex_label {j : Nat} (hj : j ∈ Φ.component B N o) :
    (Φ.component B N o)[Φ.componentVertex N o hj] = j :=
  List.getElem_idxOf _

theorem RawConstellation.componentVertex_getElem (v : Fin (Φ.component B N o).length) :
    Φ.componentVertex N o (List.getElem_mem v.isLt) = v :=
  Fin.ext ((Φ.component_nodup N o).idxOf_getElem v v.isLt)

/-- **Vertices with one star are one vertex.** -/
theorem RawConstellation.component_vertex_inj {v w : Fin (Φ.component B N o).length}
    (h : (Φ.component B N o)[v] = (Φ.component B N o)[w]) : v = w := by
  rw [← Φ.componentVertex_getElem v, ← Φ.componentVertex_getElem w]
  exact Fin.ext (congrArg (fun j => (Φ.component B N o).idxOf j) h)

/-- The star occurrence of a vertex. -/
noncomputable def RawConstellation.componentOcc (v : Fin (Φ.component B N o).length) :
    Φ.Occurrence :=
  ⟨(Φ.component B N o)[v], Φ.isSome_of_mem_component (List.getElem_mem v.isLt)⟩

variable (N o)

/-- The **ports** of the component's diagram: a vertex, and a position of its star. -/
abbrev RawConstellation.ComponentPort (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (N o : Nat) :=
  Σ v : Fin (Φ.component B N o).length, Fin (Φ.starAt (Φ.componentOcc v)).1

/-- All the ports, without repetition (`sigmaList`). -/
noncomputable def RawConstellation.componentPorts : List (Φ.ComponentPort B N o) :=
  sigmaList fun v => (Φ.starAt (Φ.componentOcc v)).1

variable {N o}

/-- The ray at a port. -/
noncomputable def RawConstellation.portRay (p : Φ.ComponentPort B N o) :
    IndexedRay Φ (Φ.component B N o)[p.1] :=
  Φ.rayAt (Φ.componentOcc p.1) p.2

theorem RawConstellation.portRay_key (p : Φ.ComponentPort B N o) :
    (Φ.portRay p).key = ((Φ.component B N o)[p.1], p.2.val) := rfl

/-- A port is the **left end** of an edge when its ray has a colour in `B` and a
smaller key than its partner. -/
def RawConstellation.IsLeftPort (hup : Φ.UniquePartners B) (p : Φ.ComponentPort B N o) : Prop :=
  HasSelectedColour B (Φ.portRay p).value ∧
    ∀ hr, KeyLt (Φ.portRay p).key (hup.ray (Φ.portRay p) hr).key

variable (N o)

open Classical in
/-- The **left ends** of the edges, without repetition. -/
noncomputable def RawConstellation.leftPorts (hup : Φ.UniquePartners B) :
    List (Φ.ComponentPort B N o) :=
  (Φ.componentPorts N o).filter fun p => decide (Φ.IsLeftPort hup p)

variable {N o}

theorem RawConstellation.mem_leftPorts (hup : Φ.UniquePartners B) (p : Φ.ComponentPort B N o) :
    p ∈ Φ.leftPorts N o hup ↔ Φ.IsLeftPort hup p := by
  unfold RawConstellation.leftPorts
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨(mem_sigmaList _ p), h⟩⟩

theorem RawConstellation.leftPorts_nodup (hup : Φ.UniquePartners B) :
    (Φ.leftPorts N o hup).Nodup :=
  List.Nodup.sublist List.filter_sublist (sigmaList_nodup _)

theorem RawConstellation.leftPorts_isLeft (hup : Φ.UniquePartners B)
    (e : Fin (Φ.leftPorts N o hup).length) : Φ.IsLeftPort hup (Φ.leftPorts N o hup)[e] :=
  (Φ.mem_leftPorts hup _).mp (List.getElem_mem e.isLt)

/-- **Rays with one key have one value.** -/
theorem IndexedRay.value_eq_of_key {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j)
    (h : r.key = s.key) : r.value = s.value := by
  have hij : i = j := congrArg Prod.fst h
  subst hij
  rw [IndexedRay.eq_of_index r s (congrArg Prod.snd h)]

/-- The port of a ray of a star of the component. -/
noncomputable def RawConstellation.portOf {j : Nat} (hj : j ∈ Φ.component B N o)
    (r : IndexedRay Φ j) : Φ.ComponentPort B N o :=
  ⟨Φ.componentVertex N o hj, Fin.cast (congrArg (fun q => (Φ.starAt q).1)
    (Subtype.ext (Φ.componentVertex_label hj).symm)) r.position⟩

theorem RawConstellation.portRay_portOf_key {j : Nat} (hj : j ∈ Φ.component B N o)
    (r : IndexedRay Φ j) : (Φ.portRay (Φ.portOf hj r)).key = r.key :=
  Prod.ext (Φ.componentVertex_label hj) rfl

/-- **A ray with a colour in `B` and a smaller key than its partner is at a left
end.** -/
theorem RawConstellation.portOf_mem_leftPorts (hup : Φ.UniquePartners B) {j : Nat}
    (hj : j ∈ Φ.component B N o) (r : IndexedRay Φ j) (hr : HasSelectedColour B r.value)
    (hlt : KeyLt r.key (hup.ray r hr).key) : Φ.portOf hj r ∈ Φ.leftPorts N o hup := by
  have hk := Φ.portRay_portOf_key hj r
  have hv : (Φ.portRay (Φ.portOf hj r)).value = r.value := IndexedRay.value_eq_of_key _ _ hk
  refine (Φ.mem_leftPorts hup _).mpr ⟨hv ▸ hr, fun hr' => ?_⟩
  rw [hk, hup.key_congr _ r hk hr' hr]
  exact hlt

variable (N o)

/-- The ray at the left end of an edge. -/
noncomputable def RawConstellation.edgeRay (hup : Φ.UniquePartners B)
    (e : Fin (Φ.leftPorts N o hup).length) :
    IndexedRay Φ (Φ.component B N o)[((Φ.leftPorts N o hup)[e]).1] :=
  Φ.portRay (Φ.leftPorts N o hup)[e]

variable {N o}

theorem RawConstellation.edgeRay_selected (hup : Φ.UniquePartners B)
    (e : Fin (Φ.leftPorts N o hup).length) : HasSelectedColour B (Φ.edgeRay N o hup e).value :=
  (Φ.leftPorts_isLeft hup e).1

theorem RawConstellation.edgeRay_lt (hup : Φ.UniquePartners B)
    (e : Fin (Φ.leftPorts N o hup).length) :
    KeyLt (Φ.edgeRay N o hup e).key
      (hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)).key :=
  (Φ.leftPorts_isLeft hup e).2 _

theorem RawConstellation.edgePartner_mem (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (e : Fin (Φ.leftPorts N o hup).length) :
    hup.occ (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e) ∈ Φ.component B N o :=
  Φ.mem_component_of_linked hN (List.getElem_mem _)
    ⟨_, _, hup.dual (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)⟩

variable (N o)

/-- The **graph** of the component's diagram: its stars, and an edge from each left
end to its partner. -/
noncomputable def RawConstellation.componentGraph (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) : FiniteMultigraph where
  vertexCount := (Φ.component B N o).length
  edgeCount := (Φ.leftPorts N o hup).length
  source e := ((Φ.leftPorts N o hup)[e]).1
  target e := Φ.componentVertex N o (Φ.edgePartner_mem hN hup e)

/-- The **homomorphism**: each vertex to its star, each edge to the link between a
left end's ray and its partner. -/
noncomputable def RawConstellation.componentMap (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) : GraphHomomorphism Φ B (Φ.componentGraph N o hN hup) where
  vertex v := (Φ.component B N o)[v.val]'v.isLt
  vertexDefined v := Φ.isSome_of_mem_component (List.getElem_mem v.isLt)
  edge e :=
    { source := (Φ.component B N o)[((Φ.leftPorts N o hup)[e.val]'e.isLt).1]
      target := hup.occ (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)
      left := Φ.edgeRay N o hup e
      right := hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)
      dual := hup.dual _ _ }
  preservesSource _ := rfl
  preservesTarget e := (Φ.componentVertex_label (Φ.edgePartner_mem hN hup e)).symm

/-- The **presentation** of the component's diagram. -/
noncomputable def RawConstellation.componentPresentation (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) : DiagramPresentation Φ B :=
  ⟨Φ.componentGraph N o hN hup, Φ.componentMap N o hN hup⟩

variable {N o}

/-- The key of a port of the diagram: its vertex's star and its position. -/
noncomputable def RawConstellation.portKey (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (p : RayPort (Φ.componentPresentation N o hN hup).graph) : Nat × Nat :=
  ((Φ.component B N o)[p.vertex.val]'p.vertex.isLt, p.position)

theorem RawConstellation.leftPort_key (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (e : Fin (Φ.leftPorts N o hup).length) :
    Φ.portKey hN hup ((Φ.componentPresentation N o hN hup).leftPort e) =
      (Φ.edgeRay N o hup e).key := rfl

theorem RawConstellation.rightPort_key (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (e : Fin (Φ.leftPorts N o hup).length) :
    Φ.portKey hN hup ((Φ.componentPresentation N o hN hup).rightPort e) =
      (hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)).key :=
  Prod.ext (Φ.componentVertex_label (Φ.edgePartner_mem hN hup e)) rfl

/-- **Ports with one key are one port.** -/
theorem RawConstellation.port_eq_of_key (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    {p q : RayPort (Φ.componentPresentation N o hN hup).graph}
    (h : Φ.portKey hN hup p = Φ.portKey hN hup q) : p = q := by
  obtain ⟨v, k⟩ := p
  obtain ⟨w, l⟩ := q
  have hvw : v = w := Φ.component_vertex_inj (congrArg Prod.fst h)
  have hkl : k = l := congrArg Prod.snd h
  subst hvw hkl
  rfl

/-- **Ports whose rays have one key are one port.** -/
theorem RawConstellation.port_eq_of_portRay_key {p q : Φ.ComponentPort B N o}
    (h : (Φ.portRay p).key = (Φ.portRay q).key) : p = q := by
  obtain ⟨v, k⟩ := p
  obtain ⟨w, l⟩ := q
  have hvw : v = w := Φ.component_vertex_inj (congrArg Prod.fst h)
  subst hvw
  have hkl : k = l := Fin.ext (congrArg Prod.snd h)
  rw [hkl]

/-- **Edges with left ends of one key are one edge.** -/
theorem RawConstellation.edge_eq_of_key (hup : Φ.UniquePartners B)
    {e f : Fin (Φ.leftPorts N o hup).length}
    (h : (Φ.edgeRay N o hup e).key = (Φ.edgeRay N o hup f).key) : e = f :=
  Fin.ext ((List.Nodup.getElem_inj (Φ.leftPorts_nodup hup)).mp
    (Φ.port_eq_of_portRay_key h))

/-- **Every link inside the component is an edge**, oriented one way or the other:
the two rays are partners, and the one with the smaller key is a left end. -/
theorem RawConstellation.exists_edge_of_dual (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    {j k : Nat} (hj : j ∈ Φ.component B N o) (r : IndexedRay Φ j) (s : IndexedRay Φ k)
    (hd : Dual B r.value s.value) :
    ∃ e : Fin (Φ.leftPorts N o hup).length,
      ((Φ.edgeRay N o hup e).key = r.key ∧
        (hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)).key = s.key) ∨
      ((Φ.edgeRay N o hup e).key = s.key ∧
        (hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)).key = r.key) := by
  have hr : HasSelectedColour B r.value := hd.1
  have hs : HasSelectedColour B s.value := hd.2.1
  have hk : k ∈ Φ.component B N o := Φ.mem_component_of_linked hN hj ⟨r, s, hd⟩
  have hsr : s.key = (hup.ray r hr).key := hup.key_eq r hr s hd
  have hrs : r.key = (hup.ray s hs).key := hup.key_eq s hs r hd.symm
  have hne : r.key ≠ s.key := hsr ▸ hup.key_ne r hr
  rcases KeyLt.total hne with hlt | hlt
  · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp
      (Φ.portOf_mem_leftPorts hup hj r hr (hsr ▸ hlt))
    refine ⟨⟨i, hi⟩, .inl ⟨?_, ?_⟩⟩
    · change (Φ.portRay (Φ.leftPorts N o hup)[i]).key = r.key
      rw [hie]
      exact Φ.portRay_portOf_key hj r
    · have he : (Φ.edgeRay N o hup ⟨i, hi⟩).key = r.key := by
        change (Φ.portRay (Φ.leftPorts N o hup)[i]).key = r.key
        rw [hie]
        exact Φ.portRay_portOf_key hj r
      rw [hup.key_congr _ r he _ hr, hsr]
  · obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp
      (Φ.portOf_mem_leftPorts hup hk s hs (hrs ▸ hlt))
    have he : (Φ.edgeRay N o hup ⟨i, hi⟩).key = s.key := by
      change (Φ.portRay (Φ.leftPorts N o hup)[i]).key = s.key
      rw [hie]
      exact Φ.portRay_portOf_key hk s
    refine ⟨⟨i, hi⟩, .inr ⟨he, ?_⟩⟩
    rw [hup.key_congr _ s he _ hs, hrs]

/-- The vertex of an edge's left end is the vertex of its star. -/
theorem RawConstellation.source_eq (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    {j : Nat} (hj : j ∈ Φ.component B N o) (e : Fin (Φ.leftPorts N o hup).length)
    (h : (Φ.edgeRay N o hup e).key.1 = j) :
    (Φ.componentGraph N o hN hup).source e = Φ.componentVertex N o hj :=
  Φ.component_vertex_inj (h.trans (Φ.componentVertex_label hj).symm)

/-- The vertex of an edge's right end is the vertex of its star. -/
theorem RawConstellation.target_eq (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    {j : Nat} (hj : j ∈ Φ.component B N o) (e : Fin (Φ.leftPorts N o hup).length)
    (h : (hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)).key.1 = j) :
    (Φ.componentGraph N o hN hup).target e = Φ.componentVertex N o hj :=
  Φ.component_vertex_inj ((Φ.componentVertex_label (Φ.edgePartner_mem hN hup e)).trans
    (h.trans (Φ.componentVertex_label hj).symm))

/-- Every star of the component is reached from `o` by a walk in its graph: each
link is an edge. -/
private theorem componentGraph_walk (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (ho : (Φ o).isSome) :
    ∀ j, Φ.LinkReach B o j → ∀ hj : j ∈ Φ.component B N o,
      FiniteMultigraph.Walk (Φ.componentGraph N o hN hup)
        (Φ.componentVertex N o (Φ.self_mem_component (B := B) hN ho))
        (Φ.componentVertex N o hj) := by
  intro j hreach
  induction hreach with
  | refl => exact fun _ => .refl _
  | @tail j' k hreach' hl ih =>
      intro hk
      obtain ⟨r, s, hd⟩ := hl
      have hj' : j' ∈ Φ.component B N o :=
        Φ.mem_component.mpr ⟨hN j' r.isSome, r.isSome, hreach'⟩
      obtain ⟨e, he | he⟩ := Φ.exists_edge_of_dual hN hup hj' r s hd
      · exact (ih hj').trans (FiniteMultigraph.Walk.step (g := Φ.componentGraph N o hN hup) e
          (.inl ⟨(Φ.source_eq hN hup hj' e (congrArg Prod.fst he.1)).symm,
            (Φ.target_eq hN hup hk e (congrArg Prod.fst he.2)).symm⟩) (.refl _))
      · exact (ih hj').trans (FiniteMultigraph.Walk.step (g := Φ.componentGraph N o hN hup) e
          (.inr ⟨(Φ.target_eq hN hup hj' e (congrArg Prod.fst he.2)).symm,
            (Φ.source_eq hN hup hk e (congrArg Prod.fst he.1)).symm⟩) (.refl _))

/-- **The component's graph is connected**: every star of the component is reached
from `o` through links, and each link is an edge. -/
theorem RawConstellation.componentGraph_connected (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (ho : (Φ o).isSome) :
    (Φ.componentGraph N o hN hup).Connected := by
  have hoK := Φ.self_mem_component (B := B) hN ho
  refine ⟨List.length_pos_of_mem hoK, fun u v => ?_⟩
  have walkTo : ∀ w : Fin (Φ.component B N o).length,
      FiniteMultigraph.Walk (Φ.componentGraph N o hN hup) (Φ.componentVertex N o hoK) w := by
    intro w
    have hw := componentGraph_walk hN hup ho _ (Φ.mem_component.mp (List.getElem_mem w.isLt)).2.2
      (List.getElem_mem w.isLt)
    have hcv : Φ.componentVertex N o (List.getElem_mem w.isLt) = w := Φ.componentVertex_getElem w
    exact hcv ▸ hw
  exact (walkTo u).symm.trans (walkTo v)

/-- **The ray links are simple**: no edge joins a port to itself, since a ray's key
is smaller than its partner's, and no two edges join the same two ports. -/
theorem RawConstellation.componentPresentation_simple (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) : SimpleRayLinks (Φ.componentPresentation N o hN hup) := by
  refine ⟨fun e h => ?_, fun e f hef h => ?_⟩
  · have hk : (Φ.edgeRay N o hup e).key =
        (hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)).key :=
      (Φ.leftPort_key hN hup e).symm.trans
        ((congrArg (Φ.portKey hN hup) h).trans (Φ.rightPort_key hN hup e))
    have h' := Φ.edgeRay_lt hup e
    rw [← hk] at h'
    exact KeyLt.irrefl _ h'
  · rcases h with ⟨hl, -⟩ | ⟨hl, hr⟩
    · exact hef (Φ.edge_eq_of_key hup ((Φ.leftPort_key hN hup e).symm.trans
        ((congrArg (Φ.portKey hN hup) hl).trans (Φ.leftPort_key hN hup f))))
    · have hk₁ : (Φ.edgeRay N o hup e).key =
          (hup.ray (Φ.edgeRay N o hup f) (Φ.edgeRay_selected hup f)).key :=
        (Φ.leftPort_key hN hup e).symm.trans
          ((congrArg (Φ.portKey hN hup) hl).trans (Φ.rightPort_key hN hup f))
      have hk₂ : (hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)).key =
          (Φ.edgeRay N o hup f).key :=
        (Φ.rightPort_key hN hup e).symm.trans
          ((congrArg (Φ.portKey hN hup) hr).trans (Φ.leftPort_key hN hup f))
      have h₁ := Φ.edgeRay_lt hup e
      have h₂ := Φ.edgeRay_lt hup f
      rw [hk₂] at h₁
      rw [← hk₁] at h₂
      exact KeyLt.irrefl _ (h₁.trans h₂)

variable (N o)

/-- The **diagram of the component** of `o`. -/
noncomputable def RawConstellation.componentDiagram (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (ho : (Φ o).isSome) : PresentedDiagram Φ B where
  presentation := Φ.componentPresentation N o hN hup
  connected := Φ.componentGraph_connected hN hup ho
  rayLinksSimple := Φ.componentPresentation_simple hN hup

variable {N o}

/-- An edge's partner end has the key of its left end's partner's partner, which is
its left end's. -/
private theorem partner_partner_key (hup : Φ.UniquePartners B)
    (e : Fin (Φ.leftPorts N o hup).length) {i : Nat} (q : IndexedRay Φ i)
    (hq : HasSelectedColour B q.value)
    (h : q.key = (hup.ray (Φ.edgeRay N o hup e) (Φ.edgeRay_selected hup e)).key) :
    (hup.ray q hq).key = (Φ.edgeRay N o hup e).key := by
  rw [hup.key_congr q _ h hq ((hup.dual _ _).2.1), hup.key_partner_partner]

/-- **The diagram is ray-injective**: each ray has one partner, so a port is the end
of at most one edge. -/
theorem RawConstellation.componentDiagram_rayInjective (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (ho : (Φ o).isSome) :
    DiagramRayInjective (presentedDiagramOver (Φ.componentDiagram N o hN hup ho)) := by
  intro p e f he hf
  have kl : ∀ g, (Φ.componentPresentation N o hN hup).leftPort g = p →
      (Φ.edgeRay N o hup g).key = Φ.portKey hN hup p := fun g h => by
    rw [← h]
    rfl
  have kr : ∀ g, (Φ.componentPresentation N o hN hup).rightPort g = p →
      (hup.ray (Φ.edgeRay N o hup g) (Φ.edgeRay_selected hup g)).key = Φ.portKey hN hup p :=
    fun g h => by
      rw [← h]
      exact (Φ.rightPort_key hN hup g).symm
  rcases he with he | he <;> rcases hf with hf | hf
  · exact Φ.edge_eq_of_key hup ((kl e he).trans (kl f hf).symm)
  · have h₁ := Φ.edgeRay_lt hup e
    have h₂ := Φ.edgeRay_lt hup f
    have hq := partner_partner_key hup f _ (Φ.edgeRay_selected hup e)
      ((kl e he).trans (kr f hf).symm)
    rw [hq] at h₁
    rw [kr f hf, ← kl e he] at h₂
    exact (KeyLt.irrefl _ (h₁.trans h₂)).elim
  · have h₁ := Φ.edgeRay_lt hup e
    have h₂ := Φ.edgeRay_lt hup f
    have hq := partner_partner_key hup e _ (Φ.edgeRay_selected hup f)
      ((kl f hf).trans (kr e he).symm)
    rw [hq] at h₂
    rw [kr e he, ← kl f hf] at h₁
    exact (KeyLt.irrefl _ (h₂.trans h₁)).elim
  · have hq := partner_partner_key hup e _ ((hup.dual _ _).2.1)
      ((kr f hf).trans (kr e he).symm)
    rw [hup.key_partner_partner] at hq
    exact Φ.edge_eq_of_key hup hq.symm

/-- **The diagram is correct**: the solution that only identifies variables solves
every link's equation (#199). -/
theorem RawConstellation.componentDiagram_correct (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) (ho : (Φ o).isSome) :
    (presentedDiagramOver (Φ.componentDiagram N o hN hup ho)).correct2022 :=
  ⟨_, (presentedDiagramOver (Φ.componentDiagram N o hN hup ho)).renamingSolution_solves hlink⟩

/-- **The diagram is saturated**: every ray of the component with a colour in `B` is
at an edge, so a free port's ray has no colour in `B` and is dual to nothing
(#185's criterion). -/
theorem RawConstellation.componentDiagram_saturated (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (ho : (Φ o).isSome) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver
      (Φ.componentDiagram N o hN hup ho)), Φ.componentDiagram_rayInjective hN hup ho⟩ :
        RayInjectiveDiagram (quotientOfRaw Φ) B) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro ⟨v, k⟩ hinc ⟨out, d, hd, hk⟩
  apply hinc
  have hvK : (Φ.component B N o)[v.val]'v.isLt ∈ Φ.component B N o := List.getElem_mem v.isLt
  have incident : ∀ {j : Nat} (x : IndexedRay Φ j), HasSelectedColour B x.value →
      j = (Φ.component B N o)[v.val]'v.isLt → x.index.val = k →
      PortIncident (presentedDiagramOver (Φ.componentDiagram N o hN hup ho)) ⟨v, k⟩ := by
    intro j x hx hj hxk
    subst hj
    obtain ⟨e, he | he⟩ := Φ.exists_edge_of_dual hN hup hvK x _ (hup.dual x hx)
    · exact ⟨e, .inl (Φ.port_eq_of_key hN hup
        ((Φ.leftPort_key hN hup e).trans (he.1.trans (Prod.ext rfl hxk))))⟩
    · exact ⟨e, .inr (Φ.port_eq_of_key hN hup
        ((Φ.rightPort_key hN hup e).trans (he.2.trans (Prod.ext rfl hxk))))⟩
  cases out with
  | true => exact incident d.left d.dual.1 hd hk
  | false => exact incident d.right d.dual.2.1 hd hk

end Diagram

/-! ## Normalisation -/

section Normalisation

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- **Every diagram for `B` is correct**: each diagram presented over `Φ` has a
solution of its equations. Renaming links give it
(`RawConstellation.RenamingLinked.diagramsCorrect`), and so do links that instantiate only
stars all of whose rays are linked, as a cut star's are
(`RawConstellation.AbsorbedLinked.diagramsCorrect`, in `PartialExecutionAbsorption`).
Normalisation needs no more of the links than this
(`RawConstellation.UniquePartners.normalising_of_diagramsCorrect`). -/
def RawConstellation.DiagramsCorrect (Φ : RawConstellation σ) (B : Bool → Nat → Prop) :
    Prop :=
  ∀ δ : PresentedDiagram Φ B, (presentedDiagramOver δ).correct2022

/-- **Renaming links make every diagram correct**, by the solution that only identifies
variables (#199): thesis §62.14, that an exact constellation's saturated diagrams are
correct, for every diagram. -/
theorem RawConstellation.RenamingLinked.diagramsCorrect (hlink : Φ.RenamingLinked B) :
    Φ.DiagramsCorrect B :=
  fun δ => ⟨_, (presentedDiagramOver δ).renamingSolution_solves hlink⟩

/-- **Unique partners and correct diagrams give normalisation** (H2): with bounded
support, every star lies in a correct saturated class for `B`, the class of its
component's diagram (`RawConstellation.componentDiagram`), which has a vertex at
it. -/
theorem RawConstellation.UniquePartners.normalising_of_diagramsCorrect {N : Nat}
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B) :
    Φ.Normalising B := by
  intro o
  have hoK := Φ.self_mem_component (B := B) hN o.property
  exact ⟨⟨⟨sourceDiagramOf (presentedDiagramOver (Φ.componentDiagram N o.val hN hup o.property)),
      Φ.componentDiagram_rayInjective hN hup o.property⟩,
      Φ.componentDiagram_saturated hN hup o.property,
      hcorr _⟩,
    presentedDiagramOver (Φ.componentDiagram N o.val hN hup o.property), rfl,
    Φ.componentVertex N o.val hoK, Φ.componentVertex_label hoK⟩

/-- **Unique partners and renaming links give normalisation** (H2), through correct
diagrams. -/
theorem RawConstellation.UniquePartners.normalising {N : Nat} (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) : Φ.Normalising B :=
  hup.normalising_of_diagramsCorrect hN hlink.diagramsCorrect

end Normalisation

end TranscendentalSyntax.SourceStellar
