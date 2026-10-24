import TranscendentalSyntax.CyclicCovers
import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.PartialExecutionTreeComponents

/-!
# A cycle of the dependency graph gives infinitely many classes

#231 (`CyclicCovers`) unfolds a cycle of a correct saturated diagram into infinitely many
classes. This module finds that diagram from the dependency graph `D[Φ; B]`, under #202's
conditions: bounded support (`RawConstellation.SupportBelow`), unique partners
(`RawConstellation.UniquePartners`) and renaming links (`RawConstellation.RenamingLinked`,
#199). Equal links (#209's `RawConstellation.EqualLinked`, which cut-free tests and vehicles
have) give renaming links. Of the renaming links, each result needs only that every diagram
is correct (`RawConstellation.DiagramsCorrect`, #236): the forms `…_of_diagramsCorrect`,
which a test with cuts beside its vehicle meets (`ProofStructureTestUnionCuts`).

- **Closed walks in a graph** (`FiniteMultigraph.NonBacktracking`, with
  `FiniteMultigraph.dartTail` and `FiniteMultigraph.dartHead`): a walk through traversals
  of edges, each leaving where the previous one arrived, none traversing back the edge
  just traversed. A closed one has an edge on a cycle, loops and parallel edges counting
  (`FiniteMultigraph.NonBacktracking.exists_onCycle`). The proof is by induction on the
  length: cut the walk where it next uses its first edge. Such a walk splits at any point
  (`FiniteMultigraph.NonBacktracking.split`), and one that does not use an edge avoids it
  (`FiniteMultigraph.NonBacktracking.avoidingWalk`).
- **From `D[Φ; B]` to a component's diagram.** A traversal of a link from a star of a
  component is a traversal of an edge of the component's diagram (#202's
  `RawConstellation.componentDiagram`), by the same two rays
  (`RawConstellation.exists_componentDart`). A walk of `D[Φ; B]` that does not go back is
  then one of the diagram (`RawConstellation.exists_componentWalk`): two consecutive
  traversals of one edge in opposite directions would traverse one link back. So a closed
  one gives an edge on a cycle in its component's diagram
  (`RawConstellation.exists_onCycle_of_closedWalk`).
- **Infinitely many classes.** The component's diagram is correct, saturated and
  ray-injective (#202), so #231's covers apply. A closed walk that does not go back gives
  infinitely many correct saturated classes
  (`RawConstellation.not_finiteClasses_of_closedWalk`), and so does a dependency graph that
  is not acyclic (`RawConstellation.not_finiteClasses_of_not_acyclic`) or a component that
  is not a tree (`RawConstellation.not_finiteClasses_of_not_treeComponent`). If a ray of
  the walk's component has no colour in `B`, it is at a free port (#209), and the entries
  are infinitely many too (`RawConstellation.not_finiteEntries_of_closedWalk`,
  `not_orthogonalFin_of_closedWalk`).
- **The equivalence.** Conversely, when `D[Φ; B]` is acyclic every component is a tree, so
  every class is a component's (#207), and the classes are finitely many
  (`RawConstellation.finiteClasses_of_dependencyAcyclic`,
  `RawConstellation.finiteEntries_of_dependencyAcyclic`). So, under the three conditions,
  `Φ` has finitely many correct saturated classes for `B` exactly when `D[Φ; B]` is acyclic
  (`RawConstellation.finiteClasses_iff_dependencyAcyclic`,
  `RawConstellation.dependencyAcyclic_of_finiteClasses`), and `⊥^fin` counting classes is
  acyclicity of the union's dependency graph (`orthogonalFinClasses_iff_dependencyAcyclic`).
  One class gives acyclicity too (`RawConstellation.SingleClass.finiteClasses`,
  `RawConstellation.dependencyAcyclic_of_singleClass`,
  `dependencyAcyclic_of_orthogonalOneClasses`).

Scope: ES2022 Cor 4.32's first point, `D[Φ]` acyclic exactly when `|Ex_A(Φ)| < ∞` (thesis
Cor 68.21), counting classes as thesis §69.4 does, and the step of Thm 4.31's (⇐) half
(thesis Thm 68.19) from the execution's size to an acyclic dependency graph, both under the
three conditions. General stellar mathematics on the ray-injective reconstruction, the
entries under `hMGU`.
- **The direction from acyclicity** is ES2022 Lemma 3.11's conclusion (thesis §62.13's),
  finitely many correct saturated classes, but proved only under bounded support, unique
  partners and correct diagrams
  (`RawConstellation.finiteClasses_of_dependencyAcyclic_of_diagramsCorrect`). Unique
  partners excludes ES2022's own Example 3.10(3), `[X, −c(X)] + [+c(f(Y))] + [+c(g(Y))]`,
  which is acyclic and non-deterministic: its ray `−c(X)` has two partners. §62.13's
  general statement, for every finite acyclic constellation, is not formalised.
- **Not here:** Lemma 4.28, which relates `D[Φ]` to the correctness hypergraph `S^ϕ`
  (`ProofStructure.dependencyAcyclic_iff_forest`, in `CorrectionGraphs`), and the three
  conditions for a test beside its vehicle for `{±c, ±t}`, which `ProofStructureTestUnion`
  proves for well-formed cut-free structures (`ProofStructure.test_vehicle_supportBelow`,
  `ProofStructure.test_vehicle_uniquePartners`, `ProofStructure.test_vehicle_equalLinked`)
  and `DependencyCyclesExamples` (`Calibration`) checks for Figure 29.
- **Entries.** Counting entries as a set, a cycle whose component has no free ray gives the
  one entry `[]` (`CyclicCoversExamples.loop_singleEntry`, `Calibration`), so for sets the
  converse needs a free ray.

The proofs, through a component's diagram, are new implementation mathematics.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Closed walks that do not go back -/

namespace FiniteMultigraph

variable {g : FiniteMultigraph}

/-- The vertex a traversal of an edge leaves: its source, or its target when the edge
is traversed backwards. -/
def dartTail (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) : Fin g.vertexCount :=
  if d.2 then g.target d.1 else g.source d.1

/-- The vertex a traversal of an edge reaches. -/
def dartHead (g : FiniteMultigraph) (d : Fin g.edgeCount × Bool) : Fin g.vertexCount :=
  if d.2 then g.source d.1 else g.target d.1

/-- A traversal goes from one end of its edge to the other. -/
theorem dart_ends (d : Fin g.edgeCount × Bool) :
    (g.dartTail d = g.source d.1 ∧ g.dartHead d = g.target d.1) ∨
      (g.dartTail d = g.target d.1 ∧ g.dartHead d = g.source d.1) := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Traversing an edge back leaves where the traversal arrived. -/
theorem dartTail_reverse (e : Fin g.edgeCount) (b : Bool) :
    g.dartTail (e, !b) = g.dartHead (e, b) := by
  cases b <;> rfl

/-- **A walk that does not go back**, from `u` to `v`, through the traversals `ds`: each
traversal leaves where the previous one arrived, and none traverses back the edge just
traversed. -/
def NonBacktracking (g : FiniteMultigraph) (u v : Fin g.vertexCount) :
    List (Fin g.edgeCount × Bool) → Prop
  | [] => False
  | [d] => g.dartTail d = u ∧ g.dartHead d = v
  | d :: d' :: ds => g.dartTail d = u ∧ g.dartTail d' = g.dartHead d ∧ d' ≠ (d.1, !d.2) ∧
      NonBacktracking g (g.dartHead d) v (d' :: ds)

/-- It leaves `u` by its first traversal. -/
theorem NonBacktracking.start {u v : Fin g.vertexCount} {d : Fin g.edgeCount × Bool}
    {ds : List (Fin g.edgeCount × Bool)} (h : g.NonBacktracking u v (d :: ds)) :
    g.dartTail d = u := by
  cases ds with
  | nil => exact h.1
  | cons _ _ => exact h.1

/-- **A walk that does not go back splits** into two such walks, at any point. -/
theorem NonBacktracking.split {v : Fin g.vertexCount} :
    ∀ {u : Fin g.vertexCount} {ds₁ ds₂ : List (Fin g.edgeCount × Bool)}, ds₁ ≠ [] → ds₂ ≠ [] →
      g.NonBacktracking u v (ds₁ ++ ds₂) →
        ∃ w, g.NonBacktracking u w ds₁ ∧ g.NonBacktracking w v ds₂
  | _, [], _, h₁, _, _ => (h₁ rfl).elim
  | _, [d], ds₂, _, h₂, h => by
      cases ds₂ with
      | nil => exact (h₂ rfl).elim
      | cons d₂ ds₂ => exact ⟨g.dartHead d, ⟨h.1, rfl⟩, h.2.2.2⟩
  | _, d :: d₁ :: ds₁, ds₂, _, h₂, h => by
      obtain ⟨w, hw₁, hw₂⟩ :=
        NonBacktracking.split (ds₁ := d₁ :: ds₁) (List.cons_ne_nil _ _) h₂ h.2.2.2
      exact ⟨w, ⟨h.1, h.2.1, h.2.2.1, hw₁⟩, hw₂⟩

/-- **A walk that does not use `e₀` avoids it.** -/
theorem NonBacktracking.avoidingWalk {e₀ : Fin g.edgeCount} :
    ∀ {u v : Fin g.vertexCount} {ds : List (Fin g.edgeCount × Bool)},
      g.NonBacktracking u v ds → (∀ d ∈ ds, d.1 ≠ e₀) → g.AvoidingWalk e₀ u v
  | _, _, [], h, _ => h.elim
  | _, _, [d], h, hds => by
      rw [← h.1, ← h.2]
      exact .step d.1 (hds d (List.mem_singleton_self d)) (dart_ends d) (.refl _)
  | _, _, d :: d' :: ds, h, hds => by
      rw [← h.1]
      exact .step d.1 (hds d (List.mem_cons_self ..)) (dart_ends d)
        (NonBacktracking.avoidingWalk h.2.2.2 fun x hx => hds x (List.mem_cons_of_mem _ hx))

/-- The first element of a list with a property, and what comes before and after it. -/
private theorem exists_first {α : Type} (p : α → Prop) :
    ∀ l : List α, (∀ x ∈ l, ¬ p x) ∨
      ∃ pre x post, l = pre ++ x :: post ∧ (∀ y ∈ pre, ¬ p y) ∧ p x
  | [] => .inl fun _ hx => absurd hx List.not_mem_nil
  | a :: l => by
      by_cases ha : p a
      · exact .inr ⟨[], a, l, rfl, fun _ hy => absurd hy List.not_mem_nil, ha⟩
      · rcases exists_first p l with hl | ⟨pre, x, post, hsplit, hpre, hx⟩
        · refine .inl fun x hx => ?_
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ha
          · exact hl x hx
        · refine .inr ⟨a :: pre, x, post, by rw [hsplit]; rfl, fun y hy => ?_, hx⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact ha
          · exact hpre y hy

/-- **A closed walk that does not go back has an edge on a cycle**, by induction on its
length. Take its first traversal, of an edge `e`. If `e` is a loop, it lies on a cycle.
If the rest of the walk does not use `e`, the rest goes round from one end of `e` to the
other. Otherwise cut the walk where it next uses `e`: in the same direction, the part
before is a shorter closed walk; in the other direction, the part between the two uses
is one, nonempty since the walk does not go back. -/
private theorem exists_onCycle_of_length :
    ∀ (n : Nat) {u : Fin g.vertexCount} {ds : List (Fin g.edgeCount × Bool)},
      ds.length ≤ n → g.NonBacktracking u u ds → ∃ e, g.OnCycle e
  | 0, _, [], _, h => h.elim
  | n + 1, u, [], _, h => h.elim
  | n + 1, u, d :: rest, hlen, h => by
      by_cases hloop : g.source d.1 = g.target d.1
      · refine ⟨d.1, ?_⟩
        unfold OnCycle
        rw [hloop]
        exact .refl _
      · have hdir : ∀ b : Bool, g.dartTail (d.1, b) ≠ g.dartHead (d.1, b) := by
          intro b hb
          cases b
          · exact hloop hb
          · exact hloop hb.symm
        cases rest with
        | nil => exact (hdir d.2 (h.1.trans h.2.symm)).elim
        | cons d' rest' =>
            obtain ⟨h₁, h₂, h₃, h₄⟩ := h
            rcases exists_first (fun x : Fin g.edgeCount × Bool => x.1 = d.1) (d' :: rest') with
              havoid | ⟨pre, x, post, hsplit, hpre, hx⟩
            · refine ⟨d.1, ?_⟩
              have hw := h₄.avoidingWalk havoid
              rw [← h₁] at hw
              rcases dart_ends d with ⟨ht, hh⟩ | ⟨ht, hh⟩
              · rw [ht, hh] at hw
                exact hw.symm
              · rw [ht, hh] at hw
                exact hw
            · have hxe : x = (d.1, x.2) := Prod.ext hx rfl
              have hnot : ∀ {b c : Bool}, ¬ b = c → b = !c := by
                intro b c hbc
                cases b <;> cases c
                · exact absurd rfl hbc
                · rfl
                · rfl
                · exact absurd rfl hbc
              cases pre with
              | nil =>
                  have hx' : x = d' := (List.cons.inj hsplit).1.symm
                  have hd' : d' = (d.1, x.2) := hx'.symm.trans hxe
                  exfalso
                  apply h₃
                  rw [hd']
                  congr 1
                  by_cases hb : x.2 = d.2
                  · exfalso
                    apply hdir d.2
                    have h₂' := h₂
                    rw [hd', hb] at h₂'
                    exact h₂'
                  · exact hnot hb
              | cons p pre' =>
                  have hl : (d :: d' :: rest').length ≤ n + 1 := hlen
                  rw [hsplit] at hl
                  simp only [List.length_cons, List.length_append] at hl
                  rw [hsplit] at h₄
                  obtain ⟨w, hw₁, hw₂⟩ := h₄.split (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
                  have hwx : g.dartTail x = w := hw₂.start
                  have hp : p = d' := (List.cons.inj hsplit).1.symm
                  by_cases hb : x.2 = d.2
                  · have hwu : w = u := by
                      rw [← hwx, ← h₁, hxe, hb]
                    rw [hwu] at hw₁
                    have hcl : g.NonBacktracking u u (d :: p :: pre') :=
                      ⟨h₁, hp ▸ h₂, hp ▸ h₃, hw₁⟩
                    exact exists_onCycle_of_length n (by
                      simp only [List.length_cons]
                      omega) hcl
                  · have hwh : w = g.dartHead d := by
                      rw [← hwx, hxe, hnot hb, dartTail_reverse]
                    rw [hwh] at hw₁
                    exact exists_onCycle_of_length n (by
                      simp only [List.length_cons]
                      omega) hw₁

/-- **A closed walk that does not go back has an edge on a cycle**: loops and parallel
edges count as cycles. -/
theorem NonBacktracking.exists_onCycle {u : Fin g.vertexCount}
    {ds : List (Fin g.edgeCount × Bool)} (h : g.NonBacktracking u u ds) : ∃ e, g.OnCycle e :=
  exists_onCycle_of_length ds.length (Nat.le_refl _) h

end FiniteMultigraph

/-! ## From the dependency graph to a component's diagram -/

section Bridge

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N o : Nat}

/-- **A traversal leaves a present star.** -/
theorem DependencyDart.tail_isSome (t : DependencyDart Φ B) : (Φ t.tail).isSome := by
  rw [t.tail_eq]
  exact t.tailRay.2.isSome

/-- **A traversal from a star of a component arrives in the component**: its two rays
are linked. -/
theorem RawConstellation.head_mem_component (hN : Φ.SupportBelow N) (t : DependencyDart Φ B)
    (ht : t.tail ∈ Φ.component B N o) : t.head ∈ Φ.component B N o := by
  have hj : t.tailRay.1 ∈ Φ.component B N o := t.tail_eq ▸ ht
  rw [t.head_eq]
  exact Φ.mem_component_of_linked hN hj ⟨t.tailRay.2, t.headRay.2, t.rays_dual⟩

/-- One star, one vertex: the vertex of a star does not depend on the proof that it is
in the component. -/
theorem RawConstellation.componentVertex_congr {j j' : Nat} (h : j = j')
    (hj : j ∈ Φ.component B N o) (hj' : j' ∈ Φ.component B N o) :
    Φ.componentVertex N o hj = Φ.componentVertex N o hj' := by
  subst h
  rfl

/-- The key of the ray by which a traversal of an edge of the component's diagram
leaves: the edge's left end, or its partner when the edge is traversed backwards. -/
noncomputable def RawConstellation.componentDartTailKey (hup : Φ.UniquePartners B)
    (d : Fin (Φ.leftPorts N o hup).length × Bool) : Nat × Nat :=
  if d.2 then (hup.ray (Φ.edgeRay N o hup d.1) (Φ.edgeRay_selected hup d.1)).key
  else (Φ.edgeRay N o hup d.1).key

/-- The key of the ray by which it arrives. -/
noncomputable def RawConstellation.componentDartHeadKey (hup : Φ.UniquePartners B)
    (d : Fin (Φ.leftPorts N o hup).length × Bool) : Nat × Nat :=
  if d.2 then (Φ.edgeRay N o hup d.1).key
  else (hup.ray (Φ.edgeRay N o hup d.1) (Φ.edgeRay_selected hup d.1)).key

theorem RawConstellation.componentDartTailKey_reverse (hup : Φ.UniquePartners B)
    (d : Fin (Φ.leftPorts N o hup).length × Bool) :
    Φ.componentDartTailKey hup (d.1, !d.2) = Φ.componentDartHeadKey hup d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

theorem RawConstellation.componentDartHeadKey_reverse (hup : Φ.UniquePartners B)
    (d : Fin (Φ.leftPorts N o hup).length × Bool) :
    Φ.componentDartHeadKey hup (d.1, !d.2) = Φ.componentDartTailKey hup d := by
  obtain ⟨e, b⟩ := d
  cases b <;> rfl

/-- A traversal leaves the vertex of the star of its tail key. -/
theorem RawConstellation.componentDart_tail (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    {j : Nat} (hj : j ∈ Φ.component B N o) (d : Fin (Φ.leftPorts N o hup).length × Bool)
    (h : (Φ.componentDartTailKey hup d).1 = j) :
    (Φ.componentGraph N o hN hup).dartTail d = Φ.componentVertex N o hj := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact Φ.source_eq hN hup hj e h
  · exact Φ.target_eq hN hup hj e h

/-- A traversal reaches the vertex of the star of its head key. -/
theorem RawConstellation.componentDart_head (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    {j : Nat} (hj : j ∈ Φ.component B N o) (d : Fin (Φ.leftPorts N o hup).length × Bool)
    (h : (Φ.componentDartHeadKey hup d).1 = j) :
    (Φ.componentGraph N o hN hup).dartHead d = Φ.componentVertex N o hj := by
  obtain ⟨e, b⟩ := d
  cases b
  · exact Φ.target_eq hN hup hj e h
  · exact Φ.source_eq hN hup hj e h

/-- **A traversal of a link of `D[Φ; B]` from a star of the component is a traversal of
an edge of the component's diagram**, by the same two rays: the link's rays are
partners, and the one with the smaller key is a left end (#202's
`RawConstellation.exists_edge_of_dual`). -/
theorem RawConstellation.exists_componentDart (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (t : DependencyDart Φ B) (ht : t.tail ∈ Φ.component B N o) :
    ∃ d : Fin (Φ.leftPorts N o hup).length × Bool,
      Φ.componentDartTailKey hup d = (t.tail, t.tailPosition) ∧
        Φ.componentDartHeadKey hup d = (t.head, t.headPosition) := by
  have hj : t.tailRay.1 ∈ Φ.component B N o := t.tail_eq ▸ ht
  obtain ⟨e, he | he⟩ := Φ.exists_edge_of_dual hN hup hj t.tailRay.2 t.headRay.2 t.rays_dual
  · exact ⟨(e, false), he.1.trans t.tailRay_key, he.2.trans t.headRay_key⟩
  · exact ⟨(e, true), he.2.trans t.tailRay_key, he.1.trans t.headRay_key⟩

/-- **A walk of `D[Φ; B]` that does not go back, from a star of the component, is a
walk of the component's diagram that does not go back**: each traversal is one of an
edge, and two consecutive traversals of one edge in opposite directions would traverse
one link back. -/
theorem RawConstellation.exists_componentWalk (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) {t l : DependencyDart Φ B} (hw : DependencyWalk t l) :
    ∀ (ht : t.tail ∈ Φ.component B N o) (hl : l.head ∈ Φ.component B N o),
      ∃ (d : Fin (Φ.leftPorts N o hup).length × Bool)
        (ds : List (Fin (Φ.leftPorts N o hup).length × Bool)),
        Φ.componentDartTailKey hup d = (t.tail, t.tailPosition) ∧
          Φ.componentDartHeadKey hup d = (t.head, t.headPosition) ∧
          (Φ.componentGraph N o hN hup).NonBacktracking (Φ.componentVertex N o ht)
            (Φ.componentVertex N o hl) (d :: ds) := by
  induction hw with
  | single t =>
      intro ht hl
      obtain ⟨d, hdt, hdh⟩ := Φ.exists_componentDart hN hup t ht
      exact ⟨d, [], hdt, hdh, Φ.componentDart_tail hN hup ht d (congrArg Prod.fst hdt),
        Φ.componentDart_head hN hup hl d (congrArg Prod.fst hdh)⟩
  | @cons t u l chain forward _ ih =>
      intro ht hl
      have hth : t.head ∈ Φ.component B N o := Φ.head_mem_component hN t ht
      have hu : u.tail ∈ Φ.component B N o := chain ▸ hth
      obtain ⟨du, ds, hut, huh, hwalk⟩ := ih hu hl
      obtain ⟨dt, htt, hth'⟩ := Φ.exists_componentDart hN hup t ht
      have hhead : (Φ.componentGraph N o hN hup).dartHead dt = Φ.componentVertex N o hu :=
        (Φ.componentDart_head hN hup hth dt (congrArg Prod.fst hth')).trans
          (Φ.componentVertex_congr chain.symm hth hu)
      refine ⟨dt, du :: ds, htt, hth', Φ.componentDart_tail hN hup ht dt (congrArg Prod.fst htt),
        hwalk.start.trans hhead.symm, fun hrev => forward ?_, hhead ▸ hwalk⟩
      have k₁ : (u.tail, u.tailPosition) = (t.head, t.headPosition) :=
        hut.symm.trans ((congrArg (Φ.componentDartTailKey hup) hrev).trans
          ((Φ.componentDartTailKey_reverse hup dt).trans hth'))
      have k₂ : (u.head, u.headPosition) = (t.tail, t.tailPosition) :=
        huh.symm.trans ((congrArg (Φ.componentDartHeadKey hup) hrev).trans
          ((Φ.componentDartHeadKey_reverse hup dt).trans htt))
      exact ⟨congrArg Prod.fst k₁, congrArg Prod.snd k₁, congrArg Prod.fst k₂,
        congrArg Prod.snd k₂⟩

/-- **A closed walk of `D[Φ; B]` that does not go back gives an edge on a cycle in the
diagram of its component.** -/
theorem RawConstellation.exists_onCycle_of_closedWalk (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) {t l : DependencyDart Φ B} (hw : DependencyWalk t l)
    (hcl : l.head = t.tail) : ∃ e, (Φ.componentGraph N t.tail hN hup).OnCycle e := by
  have ht : t.tail ∈ Φ.component B N t.tail := Φ.self_mem_component hN t.tail_isSome
  have hl : l.head ∈ Φ.component B N t.tail := hcl ▸ ht
  obtain ⟨d, ds, -, -, hwalk⟩ := Φ.exists_componentWalk hN hup hw ht hl
  rw [Φ.componentVertex_congr hcl hl ht] at hwalk
  exact hwalk.exists_onCycle

end Bridge

/-! ## Classes and entries -/

section Classes

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

/-- **A closed walk of `D[Φ; B]` that does not go back gives infinitely many correct
saturated classes**, under bounded support and unique partners, when every diagram is
correct (`RawConstellation.DiagramsCorrect`): the diagram of its component (#202) is
correct, saturated and ray-injective, and has an edge on a cycle, so its cyclic covers
(#231) are infinitely many classes. -/
theorem RawConstellation.not_finiteClasses_of_closedWalk_of_diagramsCorrect
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    {t l : DependencyDart Φ B} (hw : DependencyWalk t l) (hcl : l.head = t.tail) :
    ¬ Φ.FiniteClasses B := by
  obtain ⟨e, he⟩ := Φ.exists_onCycle_of_closedWalk hN hup hw hcl
  exact RawConstellation.not_finiteClasses_of_onCycle
    (presentedDiagramOver (Φ.componentDiagram N t.tail hN hup t.tail_isSome))
    (Φ.componentDiagram_rayInjective hN hup t.tail_isSome)
    (Φ.componentDiagram_saturated hN hup t.tail_isSome) (hcorr _) e he

/-- **The same under renaming links**, which make every diagram correct. -/
theorem RawConstellation.not_finiteClasses_of_closedWalk (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) {t l : DependencyDart Φ B}
    (hw : DependencyWalk t l) (hcl : l.head = t.tail) : ¬ Φ.FiniteClasses B :=
  Φ.not_finiteClasses_of_closedWalk_of_diagramsCorrect hN hup hlink.diagramsCorrect hw hcl

/-- **With a free ray in its component, it gives infinitely many entries**, when every
diagram is correct: a ray of the component with no colour in `B` is at a free port of
the component's diagram (#209's `RawConstellation.componentDiagram_freePort_iff`), so the
covers' entries have ever more rays. -/
theorem RawConstellation.not_finiteEntries_of_closedWalk_of_diagramsCorrect
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    {t l : DependencyDart Φ B} (hw : DependencyWalk t l) (hcl : l.head = t.tail)
    (hfree : ∃ j, j ∈ Φ.component B N t.tail ∧
      ∃ r : IndexedRay Φ j, ¬ HasSelectedColour B r.value) :
    ¬ FiniteEntries (rayInjectiveExecutionEntries hMGU Φ B) := by
  obtain ⟨j, hj, r, hr⟩ := hfree
  obtain ⟨e, he⟩ := Φ.exists_onCycle_of_closedWalk hN hup hw hcl
  refine not_finiteEntries_of_onCycle hMGU
    (presentedDiagramOver (Φ.componentDiagram N t.tail hN hup t.tail_isSome))
    (Φ.componentDiagram_rayInjective hN hup t.tail_isSome)
    (Φ.componentDiagram_saturated hN hup t.tail_isSome) (hcorr _) e he
    ⟨⟨Φ.componentVertex N t.tail hj, r.index.val⟩, ?_⟩
  exact (Φ.componentDiagram_freePort_iff hN hup t.tail_isSome
    ⟨Φ.componentVertex N t.tail hj, r.index.val⟩
    ⟨r.count, r.star, (congrArg Φ (Φ.componentVertex_label hj)).trans r.found, r.index⟩
    rfl).mpr hr

/-- **The same under renaming links.** -/
theorem RawConstellation.not_finiteEntries_of_closedWalk
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    {t l : DependencyDart Φ B} (hw : DependencyWalk t l) (hcl : l.head = t.tail)
    (hfree : ∃ j, j ∈ Φ.component B N t.tail ∧
      ∃ r : IndexedRay Φ j, ¬ HasSelectedColour B r.value) :
    ¬ FiniteEntries (rayInjectiveExecutionEntries hMGU Φ B) :=
  Φ.not_finiteEntries_of_closedWalk_of_diagramsCorrect hMGU hN hup hlink.diagramsCorrect hw hcl
    hfree

/-- **A cycle of `D[Φ; B]` gives infinitely many correct saturated classes**, when every
diagram is correct: a dependency graph that is not acyclic has a closed walk that does not
go back. -/
theorem RawConstellation.not_finiteClasses_of_not_acyclic_of_diagramsCorrect
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (h : ¬ DependencyAcyclic Φ B) : ¬ Φ.FiniteClasses B := by
  obtain ⟨t, ht⟩ := Classical.not_forall.mp h
  obtain ⟨l, hl⟩ := Classical.not_forall.mp ht
  obtain ⟨hw, hcl⟩ := not_imp.mp hl
  exact Φ.not_finiteClasses_of_closedWalk_of_diagramsCorrect hN hup hcorr hw
    (Classical.not_not.mp hcl)

/-- **The same under renaming links.** -/
theorem RawConstellation.not_finiteClasses_of_not_acyclic (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) (h : ¬ DependencyAcyclic Φ B) :
    ¬ Φ.FiniteClasses B :=
  Φ.not_finiteClasses_of_not_acyclic_of_diagramsCorrect hN hup hlink.diagramsCorrect h

/-- **An acyclic dependency graph gives finitely many classes**, under bounded support and
unique partners, when every diagram is correct: every component is then a tree, so every
class is the class of a component (`RawConstellation.exists_eq_componentClassOf`), and the
components are those of the stars below `N`. This is ES2022 Lemma 3.11's conclusion
(thesis §62.13's) under these conditions only: unique partners excludes ES2022's own
Example 3.10(3), which is acyclic and non-deterministic. -/
theorem RawConstellation.finiteClasses_of_dependencyAcyclic_of_diagramsCorrect
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (h : DependencyAcyclic Φ B) : Φ.FiniteClasses B := by
  classical
  refine ⟨(List.range N).filterMap fun i => if hi : (Φ i).isSome then
      some (Φ.componentClassOf hN hup hcorr ⟨i, hi⟩) else none, fun d => ?_⟩
  obtain ⟨o, rfl⟩ :=
    Φ.exists_eq_componentClassOf hN hup hcorr (fun o => h.treeComponent N o.val) d
  rw [List.mem_filterMap]
  exact ⟨o.val, List.mem_range.mpr (hN o.val o.property), by simp [o.property]⟩

/-- **The same under renaming links** (#207's `RawConstellation.exists_eq_componentClass`). -/
theorem RawConstellation.finiteClasses_of_dependencyAcyclic (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) (h : DependencyAcyclic Φ B) :
    Φ.FiniteClasses B :=
  Φ.finiteClasses_of_dependencyAcyclic_of_diagramsCorrect hN hup hlink.diagramsCorrect h

/-- **ES2022 Cor 4.32's first point, from the dependency graph, counting classes**, when
every diagram is correct: under bounded support and unique partners, `Φ` has finitely many
correct saturated classes for `B` exactly when `D[Φ; B]` is acyclic. -/
theorem RawConstellation.finiteClasses_iff_dependencyAcyclic_of_diagramsCorrect
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B) :
    Φ.FiniteClasses B ↔ DependencyAcyclic Φ B :=
  ⟨fun hf => Classical.byContradiction fun h =>
      Φ.not_finiteClasses_of_not_acyclic_of_diagramsCorrect hN hup hcorr h hf,
    Φ.finiteClasses_of_dependencyAcyclic_of_diagramsCorrect hN hup hcorr⟩

/-- **ES2022 Cor 4.32's first point, from the dependency graph, counting classes**: under
bounded support, unique partners and renaming links, `Φ` has finitely many correct
saturated classes for `B` exactly when `D[Φ; B]` is acyclic. -/
theorem RawConstellation.finiteClasses_iff_dependencyAcyclic (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) :
    Φ.FiniteClasses B ↔ DependencyAcyclic Φ B :=
  Φ.finiteClasses_iff_dependencyAcyclic_of_diagramsCorrect hN hup hlink.diagramsCorrect

/-- **Finitely many classes give an acyclic dependency graph**, when every diagram is
correct. -/
theorem RawConstellation.dependencyAcyclic_of_finiteClasses_of_diagramsCorrect
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (h : Φ.FiniteClasses B) : DependencyAcyclic Φ B :=
  (Φ.finiteClasses_iff_dependencyAcyclic_of_diagramsCorrect hN hup hcorr).mp h

/-- **Finitely many classes give an acyclic dependency graph**, under the same
conditions. -/
theorem RawConstellation.dependencyAcyclic_of_finiteClasses (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) (h : Φ.FiniteClasses B) :
    DependencyAcyclic Φ B :=
  (Φ.finiteClasses_iff_dependencyAcyclic hN hup hlink).mp h

/-- **A component that is not a tree gives infinitely many classes.** -/
theorem RawConstellation.not_finiteClasses_of_not_treeComponent (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) {o : Nat}
    (h : ¬ Φ.TreeComponent B N o) : ¬ Φ.FiniteClasses B :=
  fun hf => h ((Φ.dependencyAcyclic_of_finiteClasses hN hup hlink hf).treeComponent N o)

/-- **One class is finitely many.** -/
theorem RawConstellation.SingleClass.finiteClasses (h : Φ.SingleClass B) : Φ.FiniteClasses B :=
  let ⟨d, hd⟩ := h
  ⟨[d], fun d' => by
    rw [hd d']
    exact List.mem_singleton_self d⟩

/-- **A single class gives an acyclic dependency graph**, when every diagram is correct. -/
theorem RawConstellation.dependencyAcyclic_of_singleClass_of_diagramsCorrect
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hcorr : Φ.DiagramsCorrect B)
    (h : Φ.SingleClass B) : DependencyAcyclic Φ B :=
  Φ.dependencyAcyclic_of_finiteClasses_of_diagramsCorrect hN hup hcorr h.finiteClasses

/-- **A single class gives an acyclic dependency graph**, under the same conditions: the
side of ES2022 Thm 4.31's (⇐) half that the execution's size decides. -/
theorem RawConstellation.dependencyAcyclic_of_singleClass (hN : Φ.SupportBelow N)
    (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B) (h : Φ.SingleClass B) :
    DependencyAcyclic Φ B :=
  Φ.dependencyAcyclic_of_finiteClasses hN hup hlink h.finiteClasses

/-- **An acyclic dependency graph gives finitely many entries**, counted as a set. -/
theorem RawConstellation.finiteEntries_of_dependencyAcyclic
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B) (hlink : Φ.RenamingLinked B)
    (h : DependencyAcyclic Φ B) : FiniteEntries (rayInjectiveExecutionEntries hMGU Φ B) :=
  finiteEntries_of_finiteClasses hMGU (Φ.finiteClasses_of_dependencyAcyclic hN hup hlink h)

/-- **`⊥^fin` counting classes is acyclicity of the union's dependency graph**, under
bounded support, unique partners and renaming links for the union. -/
theorem orthogonalFinClasses_iff_dependencyAcyclic {Φ₁ Φ₂ : RawConstellation σ}
    (hN : (Φ₁.disjointUnion Φ₂).SupportBelow N) (hup : (Φ₁.disjointUnion Φ₂).UniquePartners B)
    (hlink : (Φ₁.disjointUnion Φ₂).RenamingLinked B) :
    OrthogonalFinClasses B Φ₁ Φ₂ ↔ DependencyAcyclic (Φ₁.disjointUnion Φ₂) B :=
  RawConstellation.finiteClasses_iff_dependencyAcyclic hN hup hlink

/-- **`⊥^1` counting classes gives an acyclic union**, under the same conditions for the
union. -/
theorem dependencyAcyclic_of_orthogonalOneClasses {Φ₁ Φ₂ : RawConstellation σ}
    (hN : (Φ₁.disjointUnion Φ₂).SupportBelow N) (hup : (Φ₁.disjointUnion Φ₂).UniquePartners B)
    (hlink : (Φ₁.disjointUnion Φ₂).RenamingLinked B) (h : OrthogonalOneClasses B Φ₁ Φ₂) :
    DependencyAcyclic (Φ₁.disjointUnion Φ₂) B :=
  RawConstellation.dependencyAcyclic_of_singleClass hN hup hlink h

/-- **`⊥^fin` on sets of entries fails across a closed walk of the union's dependency
graph whose component has a free ray.** -/
theorem not_orthogonalFin_of_closedWalk
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Φ₁ Φ₂ : RawConstellation σ} (hN : (Φ₁.disjointUnion Φ₂).SupportBelow N)
    (hup : (Φ₁.disjointUnion Φ₂).UniquePartners B)
    (hlink : (Φ₁.disjointUnion Φ₂).RenamingLinked B)
    {t l : DependencyDart (Φ₁.disjointUnion Φ₂) B} (hw : DependencyWalk t l)
    (hcl : l.head = t.tail)
    (hfree : ∃ j, j ∈ (Φ₁.disjointUnion Φ₂).component B N t.tail ∧
      ∃ r : IndexedRay (Φ₁.disjointUnion Φ₂) j, ¬ HasSelectedColour B r.value) :
    ¬ OrthogonalFin hMGU B Φ₁ Φ₂ :=
  RawConstellation.not_finiteEntries_of_closedWalk hMGU hN hup hlink hw hcl hfree

end Classes

end TranscendentalSyntax.SourceStellar
