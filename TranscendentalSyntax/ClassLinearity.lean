import TranscendentalSyntax.CorrectionGraphsCuts
import TranscendentalSyntax.LinearLocated

/-!
# Class linearity: a class is its star's tree component

**Lemma CL.** Let `Φ` have bounded support, at most one partner for `B` and finitely many correct
saturated classes for `B`, and let `d` be a class with a vertex at the star `o`. Then the component
of `o` is a tree, `d`'s stars are exactly that component's, `d` is the only class with a vertex at
`o`, and `d`'s diagram uses each star once. So every star lies in at most one class, as one vertex
of it. Under unique partners, `d`'s diagram is moreover isomorphic to the component's: one vertex
per star, one edge per link.

**The headlines**, in the namespace `TranscendentalSyntax.SourceStellar.RawConstellation`, over any
signature `σ` and selection `B`, each with its exact hypotheses:
- `RawConstellation.classLinearity_atMostOnePartner`, Lemma CL as agent N states it. Hypotheses:
  bounded support (`hN : Φ.SupportBelow N`), at most one partner for `B`
  (`hone : Φ.AtMostOnePartner B`) and finitely many classes (`hfin : Φ.FiniteClasses B`), for a
  class `d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B` with a vertex at `o`
  (`ho : d.HasVertexAt o`). Conclusions: `Φ.TreeComponent B N o`; for every `j`,
  `d.HasVertexAt j ↔ j ∈ Φ.component B N o`; every class with a vertex at `o` is `d`; and the
  vertex labelling of `d`'s representative over `Φ`, `d.onRaw.presentation.map.vertex`, is
  injective.
- `RawConstellation.classLinearity`: the same with unique partners (`hup : Φ.UniquePartners B`) in
  place of at most one partner, and a fifth conclusion: `(Φ o).isSome`, and a
  `DiagramOverIsomorphism` from `d.onRaw` to the component's diagram
  (`Φ.componentDiagram N o hN hup ho'`, #202).
- `RawConstellation.unique_class_at`: under `hN`, `hone` and `hfin`, two classes with a vertex at
  one star are equal.
- `RawConstellation.treeComponent_of_class`: under unique partners and finitely many classes
  (`hup`, `hfin`; no bound on the support), a class with a vertex at `o` gives
  `Φ.TreeComponent B N o`, for every `N`.
- `RawConstellation.exists_onCycle_of_not_treeComponent`, the cyclic half: under unique partners
  (`hup`) alone, a presented diagram `δ` over `Φ` none of whose free ports is linkable (`hsat`),
  with a vertex at `o` (`hv₀`), whose component is not a tree (`h : ¬ Φ.TreeComponent B N o`), has
  an edge on a cycle. No correctness, no ray-injectivity, no bound on the support and no
  finiteness are used.

**These are not theorems about stellar resolution in general.** Each holds under the hypotheses it
states, and they restrict the constellation:
- **Bounded support**: every star is at an index below `N`, so there are finitely many (thesis
  §62.9's finiteness).
- **At most one partner** for `B`: a ray is dual for `B` to at most one ray, as one star
  occurrence and one position. This is thesis §62.9's determinism and ES2022 Def 3.9's monovalence
  read on ray occurrences, a stronger restriction than those definitions. It excludes ES2022's own
  Example 3.10(3), `[X, −c(X)] + [+c(f(Y))] + [+c(g(Y))]`, whose ray `−c(X)` has two partners.
  **Unique partners** asks moreover that every ray with a colour in `B` have a partner.
- **Finitely many classes** for `B`. The uniqueness needs it: #207's loop `[+b(X), −b(X)]` has
  bounded support and unique partners, and its star lies in two different classes
  (`TreeComponentsExamples.loop_two_classes`, in `Calibration`), of infinitely many
  (`CyclicCoversExamples.loop_not_finiteClasses`).

**What the library already had.** The tree half: under bounded support and unique partners, a
ray-injective saturated diagram with a vertex at a star whose component is a tree is isomorphic to
the component's diagram (`RawConstellation.TreeComponent.iso`, a covering argument, #207), and over
a tree component a ray-injective diagram uses each star once
(`RawConstellation.TreeComponent.vertex_injective`). The step from a cycle: a correct saturated
ray-injective diagram with an edge on a cycle gives infinitely many classes
(`RawConstellation.not_finiteClasses_of_onCycle`, #231). And tree components from finitely many
classes, but only when every diagram is correct: under renaming links
(`RawConstellation.not_finiteClasses_of_not_treeComponent`, #238), or for diagrams all correct
(`RawConstellation.dependencyAcyclic_of_finiteClasses_of_diagramsCorrect`, #243).

**What is new here: the cyclic half** (`exists_onCycle_of_not_treeComponent`), by lifting walks:
- a closed non-backtracking walk of the component (from `¬ TreeComponent`) is cut down to a
  cyclically reduced one (`ClassLinearity.LWalk.exists_cyclic`: a last traversal that traverses the
  first one back is removed with it, until none does);
- each traversal lifts to the diagram at every vertex over its first star
  (`ClassLinearity.exists_lift`: the edge that saturation puts at the ray, #185's criterion through
  `RawConstellation.UniquePartners.exists_edge_at`, whose other end is at the ray's one partner),
  and a non-backtracking walk lifts to one (`ClassLinearity.exists_lift_walk`);
- lifting the cyclically reduced walk again and again from a vertex over its first star gives a map
  of the finitely many vertices over that star to themselves; a value repeats (the pigeonhole
  principle, `fin_le_of_injective`), and the lifts between the two occurrences form a closed
  non-backtracking walk of `δ`, which has an edge on a cycle
  (`FiniteMultigraph.NonBacktracking.exists_onCycle`).

With `not_finiteClasses_of_onCycle` this gives `treeComponent_of_class`, and with the tree half,
`classLinearity`.

**From unique partners to at most one partner.** The colour erasure of the unlinked rays
(`RawConstellation.eraseUnlinked`) has unique partners and the same links and classes
(`RawConstellation.linkCorrespondence_eraseUnlinked`,
`RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked`,
`RayInjectiveCorrectSaturatedDiagram.acrossBijection`). Its components and tree components are the
same (`ClassLinearity.linkPattern_component_eq`, `ClassLinearity.linkPattern_treeComponent_iff`),
and moving a class across keeps its vertex labels (`ClassLinearity.hasVertexAt_across_iff`). Under
at most one partner the isomorphism with the component's diagram is not stated: that diagram is
built under unique partners (#202).

**Source contract.** The library's execution: its correct saturated classes for `B`
(`RayInjectiveCorrectSaturatedDiagram`), on the ray-injective domain (ES2020 Def 18, thesis §49.16),
counted as classes, as thesis §52.3 and §69.4 count them, a class being a diagram up to diagram
isomorphism. General stellar mathematics: no MGU hypothesis (`hMGU`), no MLL, and nothing specific
to the localised stellar model (`Experiments`) or to its regime R00.

**What is not claimed.**
- ES2022 Def 2.16's simple links. Def 2.16 admits diagrams in which one ray carries several links;
  the library's execution restricts it to ray-injective diagrams
  (`docs/module-ownership-blueprint.md`, §2's execution rows and §3), and nothing is said of the
  others.
- Anything about entries: the results count classes.
- That the hypotheses hold for a given constellation: no instance is proved here. The use in the
  localised stellar model's regime R00, for agent N's Theorem N2, comes in a later PR of #58's
  promotion.
- A result of the sources: Lemma CL is new implementation mathematics from #58's research.

**The public surface.** The five headlines above. The proof machinery is public in this module's
own namespace, `TranscendentalSyntax.SourceStellar.ClassLinearity`, which keeps its generic names
out of `SourceStellar`: `LWalk` (a walk of `D[Φ; B]` with its length), `LWalk.of_dependencyWalk`,
`LWalk.snoc_inv`, `LWalk.exists_cyclic`, `LWalk.unrestrict`, `DependencyDart.reverses_symm`,
`DependencyDart.not_reverses_self`, `dTailPos`, `dHeadPos`, `Lifts`, `dartHead_reverse`,
`dTailPos_reverse`, `dHeadPos_reverse`, `lift_forward`, `exists_lift`, `nonBacktracking_append`,
`exists_lift_walk`, `iter`, `iter_add`, `linkPattern_restrict`, `linkPattern_component_eq`,
`linkPattern_treeComponent_iff`, `hasVertexAt_across` and `hasVertexAt_across_iff`.

**Two lemmas generalise `CorrectionGraphs`' to any signature.** `CorrectionGraphs` proves
`SourceStellar.DependencyDart.not_reverses_self` and `SourceStellar.DependencyDart.Reverses.symm`
for the MLL signature `signature` only (`{Φ : RawConstellation signature}`). This module's
`ClassLinearity.DependencyDart.not_reverses_self` and `ClassLinearity.DependencyDart.reverses_symm`
state the same for any signature `σ`. Both names are kept, as the promotion's rename map has them
(#58, review 33); a later consolidation is to move the generic forms to their owning module, with
compatibility wrappers. One name overlaps along the namespace chain: inside `ClassLinearity` the
unqualified `DependencyDart.not_reverses_self` means this module's lemma, since the innermost
namespace shadows the outer ones; outside, it means `CorrectionGraphs`'.

**One lemma here is canonical for the localised stellar model.** `ClassLinearity.hasVertexAt_across`
states what `LocalisedStellar.hasVertexAt_across` (`Experiments.LocalisedStellar.ForestContraction`)
states, there with the class implicit. Review 33 asks for one canonical form, and the main library
is its only possible home, since `Experiments` may import the main library but not the reverse. The
model's lemma is therefore an alias: it is proved by this one, and kept, with its name and
statement, for that module's two uses.

**Its place.** Public theory (role P) in the main library: a theorem about the library's execution
that #58's results cite.

**The records.** Agent N stated Lemma CL (#58, issuecomment-7223562759). Agent L3 proved it in Lean
(issuecomment-7227273746) and applied it, for Theorem N2, in the union `U_a` only
(issuecomment-7228250117). Review 32 decided to promote it; agent PP's package plan
(issuecomment-7236523004) and review 33 (issuecomment-7236752909) set its names, its hypotheses and
its contract.

**Changes from the research proofs.** All 29 declarations of the probe `Probe/ClassLinearity.lean`
of branch `research/c3-r00-obstructions` at 3af604e, with their statements unchanged, and their
proofs unchanged but for the names and one inlined step (below). The probe's namespace
`SourceStellar.R00Obstructions` becomes
`SourceStellar.ClassLinearity` for the proof machinery and `SourceStellar.RawConstellation` for the
five headlines, whose proofs keep their text through `open ClassLinearity`. The lemmas on link
patterns and on moving classes across, which the probe placed beside the last two headlines, come
before the headlines here, so that each namespace is opened once. In the docstrings, the probe's
"main's" gives way to the library's names, its "(H3)", the localised stellar model's label for at
most one partner, is dropped, `DependencyDart.not_reverses_self`'s and `reverses_symm`'s note the
generalisation above, and `hasVertexAt_across`'s notes its alias.

**Imports.** The module imports the owners of the generic material it uses: `LinearLocated`, for
the colour erasure of the unlinked rays (it imports `DependencyCycles` and `ExecutionRecolouring`),
and `CorrectionGraphsCuts`, for patterns of links. The probe imported `DependencyCycles`,
`ExecutionLinkPaths`, from which it used nothing, and `ProofStructureAddressColour`, an MLL
construction. From the last it used one generic lemma, declared there:
`RawConstellation.LinkCorrespondence.finiteClasses`. In `classLinearity_atMostOnePartner` that
lemma's five-line argument is inlined instead: finitely many classes go across, along the bijection
of classes (`RayInjectiveCorrectSaturatedDiagram.acrossBijection`, #205), as `LinearLocated` and
`ExecutionLinkPaths` inline it. That is the one proof step that changed; the statement did not.
-/

namespace TranscendentalSyntax.SourceStellar

/-! The proof machinery, in the module's own namespace. -/

namespace ClassLinearity

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-! ## Walks with their length -/

section Walks

/-- **A non-backtracking walk of `D[Φ; B]` with `n` steps after its first traversal**:
`DependencyWalk`, with its length. -/
inductive LWalk : Nat → DependencyDart Φ B → DependencyDart Φ B → Prop
  | single (t : DependencyDart Φ B) : LWalk 0 t t
  | cons {n : Nat} {t u l : DependencyDart Φ B} (chain : u.tail = t.head) (forward : ¬ t.Reverses u)
      (rest : LWalk n u l) : LWalk (n + 1) t l

theorem LWalk.of_dependencyWalk {t l : DependencyDart Φ B} (h : DependencyWalk t l) :
    ∃ n, LWalk n t l := by
  induction h with
  | single t => exact ⟨0, .single t⟩
  | cons chain forward _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .cons chain forward hn⟩

/-- **The last step of a walk**, split off. -/
theorem LWalk.snoc_inv : ∀ {n : Nat} {t l : DependencyDart Φ B}, LWalk (n + 1) t l →
    ∃ k, LWalk n t k ∧ l.tail = k.head ∧ ¬ k.Reverses l
  | 0, t, l, h => by
      cases h with
      | cons chain forward rest =>
          cases rest with
          | single => exact ⟨t, .single t, chain, forward⟩
  | n + 1, t, l, h => by
      cases h with
      | cons chain forward rest =>
          obtain ⟨k, hk, hc, hf⟩ := LWalk.snoc_inv rest
          exact ⟨k, .cons chain forward hk, hc, hf⟩

/-- **Traversing back is symmetric.**

For any signature: it generalises `CorrectionGraphs`' `SourceStellar.DependencyDart.Reverses.symm`,
which is for the MLL signature `signature` only. -/
theorem DependencyDart.reverses_symm {t u : DependencyDart Φ B} (h : t.Reverses u) :
    u.Reverses t :=
  ⟨h.2.2.1.symm, h.2.2.2.symm, h.1.symm, h.2.1.symm⟩

/-- **No traversal traverses itself back**: its two rays would be one ray, dual to itself.

For any signature: it generalises `CorrectionGraphs`'
`SourceStellar.DependencyDart.not_reverses_self`, which is for the MLL signature `signature` only.
Inside `ClassLinearity` the unqualified name means this lemma, the innermost namespace shadowing the
outer ones. -/
theorem DependencyDart.not_reverses_self (t : DependencyDart Φ B) : ¬ t.Reverses t := fun h => by
  have hk : t.tailRay.2.key = t.headRay.2.key := by
    rw [t.tailRay_key, t.headRay_key, h.1, h.2.1]
  have hd := t.rays_dual
  rw [IndexedRay.value_eq_of_key _ _ hk] at hd
  exact not_dual_self B _ hd

/-- **A closed walk gives a cyclically reduced closed walk**: one whose last traversal does not
traverse its first one back. -/
theorem LWalk.exists_cyclic : ∀ (N n : Nat), n ≤ N → ∀ {t l : DependencyDart Φ B}, LWalk n t l →
    l.head = t.tail → ∃ (n' : Nat) (t' l' : DependencyDart Φ B), LWalk n' t' l' ∧
      l'.head = t'.tail ∧ ¬ l'.Reverses t'
  | N, n, hn, t, l, h, hcl => by
      by_cases hr : l.Reverses t
      · cases h with
        | single => exact absurd hr (DependencyDart.not_reverses_self _)
        | @cons m _ u _ chain forward rest =>
            cases m with
            | zero =>
                cases rest with
                | single => exact absurd (DependencyDart.reverses_symm hr) forward
            | succ m =>
                obtain ⟨k, hk, hc, -⟩ := LWalk.snoc_inv rest
                cases N with
                | zero => omega
                | succ N =>
                    exact LWalk.exists_cyclic N m (by omega) hk
                      (by rw [← hc, ← hr.2.2.1, chain])
      · exact ⟨n, t, l, h, hcl, hr⟩

/-- A walk of the restriction, as a walk of `Φ`, through the same stars by the same rays. -/
theorem LWalk.unrestrict {K : List Nat} {n : Nat} {t l : DependencyDart (Φ.restrict K) B}
    (h : LWalk n t l) : LWalk n t.unrestrict l.unrestrict := by
  induction h with
  | single => exact .single _
  | @cons n t u l chain forward _ ih =>
      exact LWalk.cons (t := t.unrestrict) (u := u.unrestrict) chain forward ih

end Walks

/-! ## Lifting walks to a saturated diagram -/

section Lifts

variable (δ : PresentedDiagram Φ B)

/-- The position of the ray a traversal of a diagram's edge leaves by. -/
def dTailPos (d : Fin δ.presentation.graph.edgeCount × Bool) : Nat :=
  if d.2 then (δ.presentation.map.edge d.1).right.index.val
  else (δ.presentation.map.edge d.1).left.index.val

/-- The position of the ray it arrives by. -/
def dHeadPos (d : Fin δ.presentation.graph.edgeCount × Bool) : Nat :=
  if d.2 then (δ.presentation.map.edge d.1).left.index.val
  else (δ.presentation.map.edge d.1).right.index.val

/-- **A traversal of a diagram's edge lies over a traversal of `D[Φ; B]`**: the same stars, by
the same rays. -/
def Lifts (d : Fin δ.presentation.graph.edgeCount × Bool) (t : DependencyDart Φ B) : Prop :=
  δ.presentation.map.vertex (δ.presentation.graph.dartTail d) = t.tail ∧ dTailPos δ d = t.tailPosition ∧
    δ.presentation.map.vertex (δ.presentation.graph.dartHead d) = t.head ∧
      dHeadPos δ d = t.headPosition

variable {δ}

theorem dartHead_reverse (e : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    δ.presentation.graph.dartHead (e, !b) = δ.presentation.graph.dartTail (e, b) := by
  cases b <;> rfl

theorem dTailPos_reverse (e : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    dTailPos δ (e, !b) = dHeadPos δ (e, b) := by
  cases b <;> rfl

theorem dHeadPos_reverse (e : Fin δ.presentation.graph.edgeCount) (b : Bool) :
    dHeadPos δ (e, !b) = dTailPos δ (e, b) := by
  cases b <;> rfl

/-- **The lifts of a walk do not go back where the walk does not.** -/
theorem lift_forward {d d' : Fin δ.presentation.graph.edgeCount × Bool}
    {t u : DependencyDart Φ B} (hd : Lifts δ d t) (hd' : Lifts δ d' u) (hf : ¬ t.Reverses u) :
    d' ≠ (d.1, !d.2) := by
  intro e
  subst e
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hd'
  rw [FiniteMultigraph.dartTail_reverse, dTailPos_reverse, dartHead_reverse,
    dHeadPos_reverse] at *
  exact hf ⟨h₁.symm.trans hd.2.2.1, h₂.symm.trans hd.2.2.2, h₃.symm.trans hd.1,
    h₄.symm.trans hd.2.1⟩

/-- **Every traversal lifts at every vertex over its first star**: saturation puts an edge at its
ray (#185's criterion), and the edge's other end is at the ray's one partner. -/
theorem exists_lift (hup : Φ.UniquePartners B)
    (hsat : ∀ p, ¬ PortIncident (presentedDiagramOver δ) p →
      ¬ (presentedDiagramOver δ).Linkable p)
    {t : DependencyDart Φ B} {v : Fin δ.presentation.graph.vertexCount}
    (hv : δ.presentation.map.vertex v = t.tail) :
    ∃ d, δ.presentation.graph.dartTail d = v ∧ Lifts δ d t := by
  have hr := t.rays_dual
  have hv' : δ.presentation.map.vertex v = t.tailRay.1 := hv.trans t.tail_eq
  -- the partner of the ray `t` leaves by is the ray it arrives by
  have hhead : t.headRay.2.key = (hup.ray t.tailRay.2 hr.1).key :=
    hup.key_eq t.tailRay.2 hr.1 t.headRay.2 hr
  obtain ⟨e, he | he⟩ := hup.exists_edge_at δ hsat v hv' t.tailRay.2 hr.1
  · -- the edge leaves `v` by its left ray
    have hsrc : δ.presentation.graph.source e = v := congrArg RayPort.vertex he
    have hpos : (δ.presentation.map.edge e).left.index.val = t.tailRay.2.index.val :=
      congrArg RayPort.position he
    have hkey : (δ.presentation.map.edge e).left.key = t.tailRay.2.key := by
      show ((δ.presentation.map.edge e).source, (δ.presentation.map.edge e).left.index.val) =
        (t.tailRay.1, t.tailRay.2.index.val)
      rw [hpos, δ.presentation.map.preservesSource e, hsrc, hv']
    have hdual : Dual B t.tailRay.2.value (δ.presentation.map.edge e).right.value := by
      rw [← IndexedRay.value_eq_of_key _ _ hkey]
      exact (δ.presentation.map.edge e).dual
    have hk : (δ.presentation.map.edge e).right.key = t.headRay.2.key :=
      (hup.key_eq t.tailRay.2 hr.1 _ hdual).trans hhead.symm
    rw [t.headRay_key] at hk
    refine ⟨(e, false), hsrc, ?_, ?_, ?_, ?_⟩
    · show δ.presentation.map.vertex (δ.presentation.graph.source e) = t.tail
      rw [hsrc, hv]
    · show (δ.presentation.map.edge e).left.index.val = t.tailPosition
      rw [hpos, t.tailPosition_eq]
    · show δ.presentation.map.vertex (δ.presentation.graph.target e) = t.head
      rw [← δ.presentation.map.preservesTarget e]
      exact congrArg Prod.fst hk
    · exact congrArg Prod.snd hk
  · -- the edge leaves `v` by its right ray
    have htgt : δ.presentation.graph.target e = v := congrArg RayPort.vertex he
    have hpos : (δ.presentation.map.edge e).right.index.val = t.tailRay.2.index.val :=
      congrArg RayPort.position he
    have hkey : (δ.presentation.map.edge e).right.key = t.tailRay.2.key := by
      show ((δ.presentation.map.edge e).target, (δ.presentation.map.edge e).right.index.val) =
        (t.tailRay.1, t.tailRay.2.index.val)
      rw [hpos, δ.presentation.map.preservesTarget e, htgt, hv']
    have hdual : Dual B t.tailRay.2.value (δ.presentation.map.edge e).left.value := by
      rw [← IndexedRay.value_eq_of_key _ _ hkey]
      exact (δ.presentation.map.edge e).dual.symm
    have hk : (δ.presentation.map.edge e).left.key = t.headRay.2.key :=
      (hup.key_eq t.tailRay.2 hr.1 _ hdual).trans hhead.symm
    rw [t.headRay_key] at hk
    refine ⟨(e, true), htgt, ?_, ?_, ?_, ?_⟩
    · show δ.presentation.map.vertex (δ.presentation.graph.target e) = t.tail
      rw [htgt, hv]
    · show (δ.presentation.map.edge e).right.index.val = t.tailPosition
      rw [hpos, t.tailPosition_eq]
    · show δ.presentation.map.vertex (δ.presentation.graph.source e) = t.head
      rw [← δ.presentation.map.preservesSource e]
      exact congrArg Prod.fst hk
    · exact congrArg Prod.snd hk

/-- **Walks that do not go back compose**, when the second does not traverse back the last edge
of the first. -/
theorem nonBacktracking_append {g : FiniteMultigraph} :
    ∀ {u v w : Fin g.vertexCount} {ds₁ ds₂ : List (Fin g.edgeCount × Bool)}
      {a b : Fin g.edgeCount × Bool},
      g.NonBacktracking u v ds₁ → g.NonBacktracking v w ds₂ → ds₁.getLast? = some a →
        ds₂.head? = some b → b ≠ (a.1, !a.2) → g.NonBacktracking u w (ds₁ ++ ds₂)
  | _, _, _, [], _, _, _, h, _, _, _, _ => h.elim
  | _, _, _, [d], [], _, _, _, h₂, _, _, _ => h₂.elim
  | _, _, _, [d], b' :: ds₂, a, b, h₁, h₂, ha, hb, hne => by
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.some.injEq] at hb
      subst ha hb
      exact ⟨h₁.1, h₁.2 ▸ h₂.start, hne, h₁.2 ▸ h₂⟩
  | _, _, _, d :: d' :: ds₁, ds₂, a, b, h₁, h₂, ha, hb, hne => by
      have ha' : (d' :: ds₁).getLast? = some a := by
        rw [List.getLast?_cons_cons] at ha
        exact ha
      exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, nonBacktracking_append h₁.2.2.2 h₂ ha' hb hne⟩

/-- **A walk that does not go back lifts at every vertex over its first star**, to a walk of the
diagram that does not go back. -/
theorem exists_lift_walk (hup : Φ.UniquePartners B)
    (hsat : ∀ p, ¬ PortIncident (presentedDiagramOver δ) p →
      ¬ (presentedDiagramOver δ).Linkable p) :
    ∀ {n : Nat} {t l : DependencyDart Φ B}, LWalk n t l →
      ∀ {v : Fin δ.presentation.graph.vertexCount}, δ.presentation.map.vertex v = t.tail →
        ∃ (ds : List (Fin δ.presentation.graph.edgeCount × Bool))
          (w : Fin δ.presentation.graph.vertexCount) (a b : Fin δ.presentation.graph.edgeCount × Bool),
          δ.presentation.graph.NonBacktracking v w ds ∧ ds.head? = some a ∧ ds.getLast? = some b ∧
            Lifts δ a t ∧ Lifts δ b l ∧ δ.presentation.map.vertex w = l.head
  | _, _, _, .single t, v, hv => by
      obtain ⟨d, hd, hl⟩ := exists_lift hup hsat hv
      exact ⟨[d], δ.presentation.graph.dartHead d, d, d, ⟨hd, rfl⟩, rfl, rfl, hl, hl, hl.2.2.1⟩
  | _, _, _, .cons (u := u) chain forward rest, v, hv => by
      obtain ⟨d, hd, hl⟩ := exists_lift hup hsat hv
      obtain ⟨ds, w, a, b, hw, ha, hb, hla, hlb, hwl⟩ :=
        exists_lift_walk hup hsat rest (v := δ.presentation.graph.dartHead d)
          (hl.2.2.1.trans chain.symm)
      refine ⟨d :: ds, w, d, b, ?_, rfl, ?_, hl, hlb, hwl⟩
      · exact nonBacktracking_append (ds₁ := [d]) ⟨hd, rfl⟩ hw rfl ha
          (lift_forward hl hla forward)
      · cases ds with
        | nil => exact absurd ha (by simp)
        | cons x xs => rw [List.getLast?_cons_cons]; exact hb

end Lifts

/-! ## Iterating a map -/

section Iteration

/-- `F` applied `n` times. -/
def iter {α : Type} (F : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter F n (F x)

theorem iter_add {α : Type} (F : α → α) : ∀ (m n : Nat) (x : α),
    iter F (m + n) x = iter F m (iter F n x)
  | m, 0, _ => rfl
  | m, n + 1, x => by
      show iter F (m + n) (F x) = iter F m (iter F n (F x))
      exact iter_add F m n (F x)

end Iteration

/-! ## Link patterns, and classes moved across

For Lemma CL under at most one partner: the components, the tree components and the stars of a
class are the same across a pattern of links (`RawConstellation.LinkPattern`) and across a
link-for-link correspondence (`RawConstellation.LinkCorrespondence`). -/

section Across

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop} {N o : Nat}

/-- **A pattern of links restricts**: the same stars at the same indices. -/
theorem linkPattern_restrict (h : R.LinkPattern R' S S') (K : List Nat) :
    (R.restrict K).LinkPattern (R'.restrict K) S S' where
  shape i := by
    unfold RawConstellation.restrict
    by_cases hi : i ∈ K
    · simp only [hi, ite_true]
      exact h.shape i
    · simp [hi]
  dual_iff r s r' s' hr hs :=
    h.dual_iff r.unrestrict s.unrestrict r'.unrestrict s'.unrestrict hr hs

/-- **The components are the same** across a pattern of links. -/
theorem linkPattern_component_eq (h : R.LinkPattern R' S S') (N o : Nat) :
    R.component S N o = R'.component S' N o := by
  unfold RawConstellation.component
  refine List.filter_congr fun j _ => ?_
  have hs : (R j).isSome = (R' j).isSome := by
    have := h.shape j
    cases hR : R j <;> cases hR' : R' j <;> simp_all
  simp only [hs, decide_eq_decide]
  exact and_congr Iff.rfl ⟨fun hr => hr.of_linkPattern h, fun hr => hr.of_linkPattern h.symm⟩

/-- **Tree components are the same** across a pattern of links. -/
theorem linkPattern_treeComponent_iff (h : R.LinkPattern R' S S') :
    R.TreeComponent S N o ↔ R'.TreeComponent S' N o := by
  unfold RawConstellation.TreeComponent
  rw [linkPattern_component_eq h]
  exact DependencyAcyclic.linkPattern_iff (linkPattern_restrict h _)

/-- **A class has a vertex at a star exactly when its image across does**: moving a diagram
across keeps its vertex labels.

The canonical form: the localised stellar model's `LocalisedStellar.hasVertexAt_across`
(`Experiments`) is an alias of this lemma. -/
theorem hasVertexAt_across (h : R.LinkCorrespondence R' S S')
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S) {j : Nat} :
    d.HasVertexAt j → (d.across h).HasVertexAt j := fun hd => by
  obtain ⟨v, hv⟩ := hd.of_class (presentedDiagramOver d.onRaw) d.onRaw_class
  exact ⟨presentedDiagramOver (d.onRaw.across h), rfl, v, hv⟩

theorem hasVertexAt_across_iff
    (h : R.LinkCorrespondence R' S S') (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) S)
    {j : Nat} : (d.across h).HasVertexAt j ↔ d.HasVertexAt j :=
  ⟨fun hd => by
    have := hasVertexAt_across h.symm (d.across h) hd
    rwa [RayInjectiveCorrectSaturatedDiagram.across_across] at this,
   hasVertexAt_across h d⟩

end Across

end ClassLinearity

/-! The headlines, in the namespace of `RawConstellation`. -/

namespace RawConstellation

open ClassLinearity

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

/-! ## The cyclic half of CL -/

section Cyclic

variable {N o : Nat}

/-- **The cyclic half of CL**: a saturated diagram with a vertex at `o`, whose component is not a
tree, has an edge on a cycle. -/
theorem exists_onCycle_of_not_treeComponent (hup : Φ.UniquePartners B)
    (δ : PresentedDiagram Φ B)
    (hsat : ∀ p, ¬ PortIncident (presentedDiagramOver δ) p →
      ¬ (presentedDiagramOver δ).Linkable p)
    {v₀ : Fin δ.presentation.graph.vertexCount} (hv₀ : δ.presentation.map.vertex v₀ = o)
    (h : ¬ Φ.TreeComponent B N o) : ∃ e, δ.presentation.graph.OnCycle e := by
  classical
  -- a closed walk of the component, cyclically reduced
  have h' : ∃ t l : DependencyDart (Φ.restrict (Φ.component B N o)) B,
      DependencyWalk t l ∧ l.head = t.tail :=
    Classical.byContradiction fun hc => h fun t l hw hcl => hc ⟨t, l, hw, hcl⟩
  obtain ⟨t₀, l₀, hw₀, hcl₀⟩ := h'
  obtain ⟨n₀, hn₀⟩ := LWalk.of_dependencyWalk hw₀
  obtain ⟨n, t, l, hw, hcl, hred⟩ := LWalk.exists_cyclic n₀ n₀ (Nat.le_refl _) hn₀ hcl₀
  -- its first star is in the component, so the diagram has a vertex over it
  have hmem : t.tail ∈ Φ.component B N o := by
    rw [t.tail_eq]
    exact t.tailRay.2.mem_of_restrict
  obtain ⟨v₁, hv₁⟩ := hup.exists_vertex δ hsat hv₀ (RawConstellation.mem_component.mp hmem).2.2
  -- the walk in `Φ`
  have hwΦ := hw.unrestrict
  have hclΦ : l.unrestrict.head = t.unrestrict.tail := hcl
  have hredΦ : ¬ l.unrestrict.Reverses t.unrestrict := hred
  -- the vertices over its first star, and the endpoint of the lift from each
  let V := {v : Fin δ.presentation.graph.vertexCount // δ.presentation.map.vertex v = t.tail}
  have hlift : ∀ x : V, ∃ (ds : List (Fin δ.presentation.graph.edgeCount × Bool))
      (w : Fin δ.presentation.graph.vertexCount) (a b : Fin δ.presentation.graph.edgeCount × Bool),
      δ.presentation.graph.NonBacktracking x.val w ds ∧ ds.head? = some a ∧
        ds.getLast? = some b ∧ Lifts δ a t.unrestrict ∧ Lifts δ b l.unrestrict ∧
          δ.presentation.map.vertex w = l.unrestrict.head := fun x =>
    exists_lift_walk hup hsat hwΦ x.property
  let F : V → V := fun x => ⟨Classical.choose (Classical.choose_spec (hlift x)), by
    obtain ⟨-, -, -, -, -, -, h⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlift x)))
    exact h.trans hclΦ⟩
  -- the lifts compose: a walk of the diagram from `x` to `F^(k+1) x`
  have hiter : ∀ (k : Nat) (x : V), ∃ (ds : List (Fin δ.presentation.graph.edgeCount × Bool))
      (a b : Fin δ.presentation.graph.edgeCount × Bool),
      δ.presentation.graph.NonBacktracking x.val (iter F (k + 1) x).val ds ∧ ds.head? = some a ∧
        ds.getLast? = some b ∧ Lifts δ a t.unrestrict ∧ Lifts δ b l.unrestrict := by
    intro k
    induction k with
    | zero =>
        intro x
        obtain ⟨a, b, h₁, h₂, h₃, h₄, h₅, -⟩ :=
          Classical.choose_spec (Classical.choose_spec (hlift x))
        exact ⟨_, a, b, h₁, h₂, h₃, h₄, h₅⟩
    | succ k ih =>
        intro x
        obtain ⟨a, b, h₁, h₂, h₃, h₄, h₅, -⟩ :=
          Classical.choose_spec (Classical.choose_spec (hlift x))
        obtain ⟨ds', a', b', h₁', h₂', h₃', h₄', h₅'⟩ := ih (F x)
        refine ⟨_ ++ ds', a, b', nonBacktracking_append h₁ h₁' h₃ h₂'
          (lift_forward h₅ h₄' hredΦ), ?_, ?_, h₄, h₅'⟩
        · cases hds : Classical.choose (hlift x) with
          | nil => rw [hds] at h₂; exact absurd h₂ (by simp)
          | cons y ys => rw [hds] at h₂; simpa using h₂
        · rw [List.getLast?_append, h₃']
          rfl
  -- a repetition among `x₀, F x₀, …`, by the pigeonhole principle
  let x₀ : V := ⟨v₁, hv₁⟩
  let G : Fin (δ.presentation.graph.vertexCount + 1) → Fin δ.presentation.graph.vertexCount :=
    fun k => (iter F k.val x₀).val
  have hG : ¬ Function.Injective G := fun hinj =>
    absurd (fin_le_of_injective G hinj) (Nat.not_succ_le_self _)
  have hrep : ∃ i j : Fin (δ.presentation.graph.vertexCount + 1), i.val < j.val ∧ G i = G j := by
    refine Classical.byContradiction fun hc => hG fun i j hij => ?_
    by_cases hlt : i.val < j.val
    · exact absurd ⟨i, j, hlt, hij⟩ hc
    · by_cases hgt : j.val < i.val
      · exact absurd ⟨j, i, hgt, hij.symm⟩ hc
      · exact Fin.ext (by omega)
  obtain ⟨i, j, hij, hGij⟩ := hrep
  obtain ⟨ds, -, -, hds, -⟩ := hiter (j.val - i.val - 1) (iter F i.val x₀)
  have hj : iter F (j.val - i.val - 1 + 1) (iter F i.val x₀) = iter F j.val x₀ := by
    rw [← iter_add]
    congr 1
    omega
  rw [hj] at hds
  have hcl' : (iter F j.val x₀).val = (iter F i.val x₀).val := hGij.symm
  rw [hcl'] at hds
  exact hds.exists_onCycle

/-- **Under finitely many classes, every class sits on a tree component**: otherwise its diagram
has an edge on a cycle (`exists_onCycle_of_not_treeComponent`), and its covers are infinitely many
classes (`RawConstellation.not_finiteClasses_of_onCycle`, #231). -/
theorem treeComponent_of_class (hup : Φ.UniquePartners B) (hfin : Φ.FiniteClasses B)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B) (ho : d.HasVertexAt o) :
    Φ.TreeComponent B N o :=
  Classical.byContradiction fun htree => by
    obtain ⟨v, hv⟩ := ho.of_class (presentedDiagramOver d.onRaw) d.onRaw_class
    have hsat' :=
      (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated
    obtain ⟨e, he⟩ := exists_onCycle_of_not_treeComponent hup d.onRaw hsat' hv htree
    exact RawConstellation.not_finiteClasses_of_onCycle _ d.onRaw_rayInjective d.onRaw_saturated
      d.onRaw_correct e he hfin

end Cyclic

/-! ## Lemma CL -/

section CL

variable {N o : Nat}

/-- **Lemma CL (class-linearity)**, under unique partners. Let `Φ` have bounded support, unique
partners for `B` and finitely many correct saturated classes, and let `d` be a class with a vertex
at `o`. Then:
1. the component of `o` is a tree;
2. `d`'s stars are exactly the stars of that component;
3. `d` is the only class with a vertex at `o`;
4. `d`'s diagram uses each star once;
5. it is isomorphic to the component's diagram (one vertex per star, one edge per link).
So every star lies in at most one class, as one vertex of it. -/
theorem classLinearity (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners B)
    (hfin : Φ.FiniteClasses B) (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B)
    (ho : d.HasVertexAt o) :
    Φ.TreeComponent B N o ∧
      (∀ j, d.HasVertexAt j ↔ j ∈ Φ.component B N o) ∧
      (∀ d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B, d'.HasVertexAt o → d' = d) ∧
      Function.Injective d.onRaw.presentation.map.vertex ∧
      ∃ ho' : (Φ o).isSome, Nonempty (DiagramOverIsomorphism (presentedDiagramOver d.onRaw)
        (presentedDiagramOver (Φ.componentDiagram N o hN hup ho'))) := by
  have htree : Φ.TreeComponent B N o := treeComponent_of_class hup hfin d ho
  obtain ⟨v, hv⟩ := ho.of_class (presentedDiagramOver d.onRaw) d.onRaw_class
  have hsat' :=
    (rayInjectiveSaturated_iff_not_linkable _ d.onRaw_rayInjective).mp d.onRaw_saturated
  have hK := Φ.mem_component_of_vertex hN d.onRaw hv
  have ho' : (Φ o).isSome := by
    have h := d.onRaw.presentation.map.vertexDefined v
    rw [show d.onRaw.presentation.map.vertex v = o from hv] at h
    exact h
  refine ⟨htree, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, fun d' hd' => ?_,
    htree.vertex_injective d.onRaw d.onRaw_rayInjective hK,
    ho', ⟨htree.iso hN hup ho' d.onRaw d.onRaw_rayInjective d.onRaw_saturated hv⟩⟩
  · obtain ⟨w, hw⟩ := hj.of_class (presentedDiagramOver d.onRaw) d.onRaw_class
    rw [← hw]
    exact hK w
  · obtain ⟨w, hw⟩ :=
      hup.exists_vertex d.onRaw hsat' hv (RawConstellation.mem_component.mp hj).2.2
    exact ⟨presentedDiagramOver d.onRaw, d.onRaw_class, w, hw⟩
  · obtain ⟨v', hv'⟩ := hd'.of_class (presentedDiagramOver d'.onRaw) d'.onRaw_class
    have e₁ := sourceDiagram_eq_of_iso
      (htree.iso hN hup ho' d.onRaw d.onRaw_rayInjective d.onRaw_saturated hv)
    have e₂ := sourceDiagram_eq_of_iso
      (htree.iso hN hup ho' d'.onRaw d'.onRaw_rayInjective d'.onRaw_saturated hv')
    exact Subtype.ext (Subtype.ext ((d'.onRaw_class.symm.trans e₂).trans
      (e₁.symm.trans d.onRaw_class)))

end CL

/-! ## Lemma CL under at most one partner

Agent N states CL under at most one partner. `Φ.eraseUnlinked B`, with the rays that have no
partner colour-erased, has unique partners and the same links and classes
(`RawConstellation.linkCorrespondence_eraseUnlinked`,
`RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked`,
`RayInjectiveCorrectSaturatedDiagram.acrossBijection`), so CL passes back to `Φ`. -/

section AtMostOne

variable {N o : Nat}

/-- **Lemma CL**, as agent N states it, under at most one partner. Let `Φ` have bounded support, at
most one partner for `B` and finitely many correct saturated classes, and let `d` be a class with a
vertex at `o`. Then the component of `o` in `D[Φ; B]` is a tree, `d`'s stars are exactly its stars,
`d` is the only class with a vertex at `o`, and `d`'s diagram uses each star once. -/
theorem classLinearity_atMostOnePartner (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hfin : Φ.FiniteClasses B) (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B)
    (ho : d.HasVertexAt o) :
    Φ.TreeComponent B N o ∧
      (∀ j, d.HasVertexAt j ↔ j ∈ Φ.component B N o) ∧
      (∀ d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B, d'.HasVertexAt o → d' = d) ∧
      Function.Injective d.onRaw.presentation.map.vertex := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  have hp := hc.linkPattern
  -- finitely many classes go across: the classes correspond one to one (#205)
  have hfinE : (Φ.eraseUnlinked B).FiniteClasses B := by
    obtain ⟨L, hL⟩ := hfin
    let b := RayInjectiveCorrectSaturatedDiagram.acrossBijection hc
    refine ⟨L.map b.forward, fun e => ?_⟩
    rw [← b.rightInv e]
    exact List.mem_map_of_mem (hL _)
  obtain ⟨htreeE, hstarsE, huniqE, -⟩ :=
    classLinearity hN.eraseUnlinked hone.uniquePartners_eraseUnlinked hfinE
      (d.across hc) (hasVertexAt_across hc d ho)
  have htree : Φ.TreeComponent B N o := (linkPattern_treeComponent_iff hp).mpr htreeE
  obtain ⟨v, hv⟩ := ho.of_class (presentedDiagramOver d.onRaw) d.onRaw_class
  refine ⟨htree, fun j => ?_, fun d' hd' => ?_,
    htree.vertex_injective d.onRaw d.onRaw_rayInjective (Φ.mem_component_of_vertex hN d.onRaw hv)⟩
  · rw [← hasVertexAt_across_iff hc d, hstarsE, linkPattern_component_eq hp]
  · have e := huniqE _ (hasVertexAt_across hc d' hd')
    have e' := congrArg (RayInjectiveCorrectSaturatedDiagram.across hc.symm) e
    rwa [RayInjectiveCorrectSaturatedDiagram.across_across,
      RayInjectiveCorrectSaturatedDiagram.across_across] at e'

/-- **Every star lies in at most one class** (under the hypotheses of CL). -/
theorem unique_class_at (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hfin : Φ.FiniteClasses B) {d d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) B}
    {j : Nat} (hd : d.HasVertexAt j) (hd' : d'.HasVertexAt j) : d' = d :=
  (classLinearity_atMostOnePartner (N := N) hN hone hfin d hd).2.2.1 d' hd'

end AtMostOne

end RawConstellation

end TranscendentalSyntax.SourceStellar
