import Experiments.LocalisedStellar.TestNormalForms

/-!
# The localised stellar model: one-class trees

The constellations with at most one partner per ray, no cycle, every star reaching every star, and
exactly one class, for the site colours, in the localised stellar model ((V0) in #58, C3). This is
the shape of the union of a member and a test of one formula, and of the unions in the research
branch's proofs about the composition of sequents' members. Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves.** A *one-class tree* (`OneClassTree X`) has at most one partner per ray, is
acyclic, has every star reaching every star, and has exactly one correct saturated class, all for
`selectStable`. The four are conditions on `X`, to be proved of each union.
- *A member and a test of one formula make one* (`member_test_oneClassTree`): at most one partner
  and the one class are in their orthogonality, and the tree is `member_test_tree`.
- *It does not see the presentation* (`OneClassTree.of_presentationEquiv`).
- *Its support is bounded* (`OneClassTree.supportBelow`), with no bound assumed.
- *Its links are jointly solved* (`OneClassTree.solvable`): one substitution per star solves every
  link, by the main library's
  `RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass`.

Behind the last three are facts about constellations over any signature, for any colours:
- reach is carried by an equivalence of presentations (`linkReach_of_presentationEquiv`), and so is
  connectivity (`connected_of_presentationEquiv`);
- one class, at most one partner per ray and connectivity bound the support
  (`supportBelow_of_singleClass`): the class's diagram has finitely many vertices, and every star is
  reached from the star of one of them, so it is the star of one of them, by saturation.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, and the
  dependency graph, its acyclicity and its reach.
The other items enter only in `member_test_oneClassTree`, through `member_test_tree` and the
orthogonality of items 4 and 5 [H3, H4]; elsewhere the site colours are only the selection
`selectStable`.

**Changes from the research proofs.** The statements are those of the probes, under the same names,
but for `member_test_oneClassTree`, which is new. In proofs, the support is bounded by `List.max?`
of the vertices' stars, where the probes use a lemma on a fold of `max`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. No most general unifiers (`hMGU`) are used.

**Not here.** What one-class trees give for execution: contraction, its preservation and reflection,
and freezing, which are in `LocalisedStellar.ForestExecution`, `LocalisedStellar.Freezing` and
`LocalisedStellar.FrozenContraction`. Statements of the research probes `Probe/AssocCore.lean` (its
one-class trees) and, for the general facts, `Probe/TreeExecutionReflection.lean` and
`Probe/TreeExecutionContraction.lean` (branch `research/c3-v0-formula-associativity`, unchanged; #58
issuecomment-7127816790 and issuecomment-7129047558, where such trees are used).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Reach and support, over any signature and colours -/

section General

variable {σ : Signature} {Φ Φ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Reach is carried by an equivalence of presentations**: a link is carried with its rays
renamed. -/
theorem linkReach_of_presentationEquiv (e : Φ.PresentationEquiv Φ') {i j : Nat}
    (hi : (Φ i).isSome) (hj : (Φ j).isSome) (h : Φ.LinkReach S i j) :
    Φ'.LinkReach S (e.occurrence.forward ⟨i, hi⟩).val (e.occurrence.forward ⟨j, hj⟩).val := by
  induction h with
  | refl => exact .refl
  | @tail j k _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      have hj' : (Φ j).isSome := r.isSome
      refine (ih hj').tail ?_
      have er : r.occurrence = ⟨j, hj'⟩ := rfl
      have es : s.occurrence = ⟨k, hj⟩ := rfl
      refine ⟨(er ▸ e.ray r : IndexedRay Φ' (e.occurrence.forward r.occurrence).val).castOcc
        (by rw [er]), (e.ray s).castOcc (by rw [es]), ?_⟩
      rw [IndexedRay.castOcc_value, IndexedRay.castOcc_value, e.ray_value, e.ray_value]
      exact dual_rename S _ _ _ _ hd

/-- **Connectivity is carried by an equivalence of presentations.** -/
theorem connected_of_presentationEquiv (e : Φ.PresentationEquiv Φ')
    (h : ∀ o o' : Φ.Occurrence, Φ.LinkReach S o.val o'.val) :
    ∀ o o' : Φ'.Occurrence, Φ'.LinkReach S o.val o'.val := by
  intro o o'
  have := linkReach_of_presentationEquiv e (e.occurrence.backward o).property
    (e.occurrence.backward o').property (h (e.occurrence.backward o) (e.occurrence.backward o'))
  rwa [e.occurrence.rightInv, e.occurrence.rightInv] at this

/-- **One class, at most one partner and connectivity bound the support**: every star is reached
from a vertex of the class's diagram, so it is at a vertex of it (saturation), and the diagram has
finitely many vertices. -/
theorem supportBelow_of_singleClass (hone : Φ.AtMostOnePartner S) (hsc : Φ.SingleClass S)
    (hconn : ∀ o o' : Φ.Occurrence, Φ.LinkReach S o.val o'.val) : ∃ N, Φ.SupportBelow N := by
  obtain ⟨D, -⟩ := hsc
  obtain ⟨θ, hθ⟩ := D.onRaw_correct
  have hsat := (rayInjectiveSaturated_iff_not_linkable _ D.onRaw_rayInjective).mp D.onRaw_saturated
  let v₀ : Fin D.onRaw.presentation.graph.vertexCount := ⟨0, D.onRaw.connected.1⟩
  refine ⟨((List.finRange D.onRaw.presentation.graph.vertexCount).map
    D.onRaw.presentation.map.vertex).max?.getD 0 + 1, fun j hj => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, D.onRaw.presentation.map.vertex v = j :=
    PresentedDiagram.exists_vertex_of_reach hone D.onRaw hθ hsat rfl
      (hconn ⟨_, D.onRaw.presentation.map.vertexDefined v₀⟩ ⟨j, hj⟩)
  rw [← hv]
  exact Nat.lt_succ_of_le (List.le_max?_getD_of_mem (List.mem_map_of_mem (List.mem_finRange v)))

end General

/-! ## One-class trees -/

section Trees

/-- **A one-class tree**: at most one partner per ray, acyclic, every star reaching every star, and
exactly one class, all for the site colours. -/
structure OneClassTree (X : RawConstellation signature) : Prop where
  partner : X.AtMostOnePartner selectStable
  acyclic : DependencyAcyclic X selectStable
  connected : ∀ o o' : X.Occurrence, X.LinkReach selectStable o.val o'.val
  single : X.SingleClass selectStable

variable {X X' : RawConstellation signature}

/-- **One-class trees do not see the presentation.** -/
theorem OneClassTree.of_presentationEquiv (e : X.PresentationEquiv X') (h : OneClassTree X) :
    OneClassTree X' := by
  have hp : X.AtMostOnePartner selectStable := h.partner
  exact ⟨RawConstellation.AtMostOnePartner.of_presentationEquiv e hp,
    (DependencyAcyclic.presentationEquiv_iff e).mp h.acyclic,
    connected_of_presentationEquiv e h.connected, h.single.of_presentationEquiv e⟩

/-- **A one-class tree has bounded support.** -/
theorem OneClassTree.supportBelow (h : OneClassTree X) : ∃ N, X.SupportBelow N :=
  supportBelow_of_singleClass h.partner h.single h.connected

/-- **A one-class tree has a solution of its links**, one substitution per star. -/
theorem OneClassTree.solvable (h : OneClassTree X) :
    ∃ κ : Nat → Nat → Term signature, X.LinksSolvedBySubstitutions selectStable κ := by
  obtain ⟨N, hN⟩ := h.supportBelow
  have hp : X.AtMostOnePartner selectStable := h.partner
  exact RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass hN hp
    h.acyclic h.single h.connected

/-- **A member and a test of one formula make a one-class tree**: at most one partner and one class
by their orthogonality, acyclic and connected by `member_test_tree`. -/
theorem member_test_oneClassTree {C : Formula} {w : SequentVertex}
    {M T : RawConstellation signature} (hT : tests C w T) (hM : interp C w M) :
    OneClassTree (M.disjointUnion T) :=
  ⟨(hT.2 M hM).1.1.2.1, (member_test_tree C w hT hM).1, (member_test_tree C w hT hM).2,
    (hT.2 M hM).2⟩

end Trees

end TranscendentalSyntax.MLL.LocalisedStellar
