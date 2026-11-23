import TranscendentalSyntax.SplittingTensor
import TranscendentalSyntax.EtaStructureCorrectness

/-!
# MLL correctness is MIX-free derivability, independently of the semantics

The MLL counterpart of #325 and #327 in #58's C3 programme: the structure of every cut-free
derivation that uses no MIX passes the library's Danos–Regnier criterion for MLL, and conversely
every typed `CorrectMLL` linking is a MIX-free derivation's. A reconstruction (#58's
evidence label 6): the derivations are #321's minimal cut-free calculus (`Derivation`: axiom, ⅋,
⊗, MIX, adjacent exchange), restricted to those with no MIX rule (`Derivation.MixFree`); the
structures are #315's (`structureOf Γ L`); and correctness is `ProofStructure.CorrectMLL`, every
switching graph of ES2022 Def 4.23 (each par link reduced to the edge to its chosen premise) a
tree, which `ProofStructure.correctMLL_iff` reads as well formed, a live position, and every
switching graph a forest and connected.

**The proof is independent of the semantics.** It is graph theory on named vertices and on the
library's switching graphs: no constellation, execution, behaviour, orthogonality or basis is
used. Acyclicity is #325's (`Derivation.correctMIX`); this module adds connectivity.

**Connectivity on named vertices** (`Derivation.joined_links`): for a MIX-free derivation, at
every placement of its conclusions and for every switching `ϕ`, its links and the switched syntax
forest join any two vertices of the placement (`PlacedVertex`), by induction on the derivation:
- **ax**: its one edge joins its two addresses, the only vertices;
- **⅋**: every vertex other than the conclusion's address `w` is a vertex of the premise, joined to
  the premise `ϕ` keeps, and the switched edge joins that premise to `w`;
- **⊗**: every vertex other than `w` is a vertex of one premise, joined to its root, and the two
  premise edges join both roots to `w`;
- **exchange**: the same edges and vertices, permuted;
- **MIX** does not occur. It is where connectivity fails: its two parts share no edge
  (`DerivationConnectednessExamples`).
No apartness of the placement is needed for this.

**The bridge** (`ProofLikeStructure.switching_connected_of_joined`,
`ProofLikeStructure.correctMLL_of_joined`). For a linking `L` of the leaves of `⊢ Γ` joining dual
atoms, each switching graph of `structureOf Γ L` comes from some `ϕ` through #314's
`switchingOf`; every named edge names an edge of it between live positions
(`ProofLikeStructure.exists_edge_of_named`, the step of #323's `acyclic_of_correctMIX`), every live
position names a vertex of `⊢ Γ`, and the names (#216) are injective on live positions; so a named
path between the names of two live positions lifts, edge by edge, to a path between them. With
#325's acyclicity and a live position at the root of the first formula, the structure is
`CorrectMLL`.

**MLL sequentialisation** (`exists_mixFree_derivation_of_correctMLL`), from #327's
sequentialisation for all of MLL+MIX (`exists_derivation_of_correctMIX`) and an edge count, so with
no second induction on the structure. For every derivation, placement and switching, the links and
the switched syntax forest have one edge fewer than the conclusions have vertices, less one for
each MIX rule (`Derivation.edges_length`, `Derivation.mixCount`): ax has one edge on two vertices,
⅋ adds one vertex and one edge, ⊗ one vertex and two edges, MIX nothing. A `CorrectMLL` switching
graph is a tree, with one edge fewer than vertices, and its edges are the named ones; so any
derivation with that linking, up to orientation and order, has no MIX
(`Derivation.mixFree_of_correctMLL`).

**Proved.**
- `Derivation.correctMLL`: for every `d : Derivation Γ` with `d.MixFree`,
  `(structureOf Γ d.linking).CorrectMLL`.
- `Derivation.correctMLL_of_linkEquiv`: the same for every linking of the leaves joining dual atoms
  that equals a MIX-free derivation's up to the orientation and the order of its pairs (#323's
  `LinkEquiv`).
- `exists_mixFree_derivation_of_correctMLL` and `correctMLL_iff_mixFree_derivable`: for a
  nonempty `⊢ Γ` and a linking `L` of its leaves joining dual atoms, `structureOf Γ L` is
  `CorrectMLL` exactly when `L` is a MIX-free derivation's linking up to orientation and order.
  No basis.
- The hypothesis is needed: MIX of two axioms is `CorrectMIX` and not `CorrectMLL`
  (`DerivationConnectednessExamples.mixAxioms_not_correctMLL`).
- Counts beside the edge count, which the edge count of the polarised cut uses
  (`PolarisedCutComposite`'s `mixFree_of_cut`, #58's C3 (V0) cut experiment): a MIX-free
  derivation counts no MIX rule (`Derivation.mixCount_of_mixFree`, the converse of
  `Derivation.mixFree_of_mixCount`); a formula and its dual have the same size
  (`Formula.size_dual`); a list of pairs has two ends per pair (`length_linkEnds`); and the
  switched edges of a root placement are its formulas' (`sum_switchedEdges_rootPlacement`).
- `Derivation.etaExpansion`: the η-expanded derivation of `⊢ C, C^⊥`, for every formula `C`: an
  axiom at each atom and, at each connective, the tensor of the premises' expansions, then the par
  on the other side, exchanges bringing the active formulas first. It is MIX-free
  (`Derivation.etaExpansion_mixFree`), so its structure is `CorrectMLL`
  (`DerivationConnectednessExamples.etaExpansion_correctMLL`).

**Not claimed.** ES2022 Thms 4.25 and 4.26 (certifiability, Def 4.24), which ES2022 cites from
Fleury–Retoré and Danos–Regnier and the library does not prove; that `structureOf Γ d.linking` is
Figure 24's translation of `d`; every well-typed `CorrectMLL` proof structure being some
`structureOf Γ L` (the theorems are for #315's axiom-only structures); cut.
-/

namespace TranscendentalSyntax.MLL

open ProofLikeStructure

namespace Derivation

/-- **A derivation without MIX**: no `mix` rule occurs in it. -/
def MixFree : {Γ : List Formula} → Derivation Γ → Prop
  | _, .ax _ => True
  | _, .par d => d.MixFree
  | _, .tensor d e => d.MixFree ∧ e.MixFree
  | _, .mix _ _ => False
  | _, .exch _ d => d.MixFree

/-- **Every derivation has a conclusion.** -/
theorem ne_nil : ∀ {Γ : List Formula}, Derivation Γ → Γ ≠ []
  | _, .ax _ => by simp
  | _, .par _ => by simp
  | _, .tensor _ _ => by simp
  | _, .mix d _ => by simp [ne_nil d]
  | _, .exch _ _ => by simp

end Derivation

/-! ## Vertices of a placement -/

/-- **The root of an entry is a vertex of the placement.** -/
theorem PlacedVertex.root {C : Formula} {w : SequentVertex} {Θ : Placement} :
    PlacedVertex ((C, w) :: Θ) w C :=
  ⟨(C, w), List.mem_cons_self, [], by simp, by cases C <;> rfl⟩

/-- **A vertex of a compound entry is its root or a vertex of its children.** -/
theorem PlacedVertex.root_or_children {A B C : Formula} {w : SequentVertex} {Θ : Placement}
    (hC : C = .par A B ∨ C = .tensor A B) {x : SequentVertex} {D : Formula}
    (hv : PlacedVertex ((C, w) :: Θ) x D) :
    x = w ∨ PlacedVertex ((A, MLL.child w .left) :: (B, MLL.child w .right) :: Θ) x D := by
  obtain ⟨c, hc, π, e, hπ⟩ := hv
  rcases List.mem_cons.mp hc with rfl | hc
  · match π, hπ with
    | [], _ => exact .inl (by rw [e]; simp)
    | .left :: π, hπ =>
        refine .inr ⟨(A, MLL.child w .left), List.mem_cons_self, π, by rw [e]; simp [MLL.child], ?_⟩
        rcases hC with rfl | rfl <;> exact hπ
    | .right :: π, hπ =>
        refine .inr ⟨(B, MLL.child w .right), List.mem_cons_of_mem _ List.mem_cons_self, π,
          by rw [e]; simp [MLL.child], ?_⟩
        rcases hC with rfl | rfl <;> exact hπ
  · exact .inr ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc), π, e, hπ⟩

/-- **The vertices of an axiom's placement are its two addresses.** -/
theorem PlacedVertex.of_ax {i : Nat} {u v x : SequentVertex} {D : Formula}
    (h : PlacedVertex [(.atom i, u), (.negAtom i, v)] x D) : x = u ∨ x = v := by
  obtain ⟨c, hc, π, e, hπ⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · cases π with
    | nil => exact .inl (by rw [e]; simp)
    | cons b π => simp [Formula.at?] at hπ
  · cases π with
    | nil => exact .inr (by rw [e]; simp)
    | cons b π => simp [Formula.at?] at hπ

/-! ## Connectivity on named vertices -/

/-- **Two named vertices joined by edges of `E`**, each traversed either way. -/
abbrev Joined (E : Links) : SequentVertex → SequentVertex → Prop :=
  Conn fun x y => (x, y) ∈ E

theorem Joined.mono {E E' : Links} (hs : ∀ f ∈ E, f ∈ E') {x y : SequentVertex}
    (h : Joined E x y) : Joined E' x y :=
  Conn.mono (fun a b hab => hs (a, b) hab) h

theorem mem_placedEdges_of_sub {ϕ : Switching} {Θ Θ' : Placement}
    (hs : ∀ c ∈ Θ, ∀ f ∈ treeEdges ϕ c.1 c.2, f ∈ placedEdges ϕ Θ')
    {f : SequentVertex × SequentVertex} (hf : f ∈ placedEdges ϕ Θ) : f ∈ placedEdges ϕ Θ' := by
  obtain ⟨c, hc, hf⟩ := mem_placedEdges.mp hf
  exact hs c hc f hf

/-- **A compound entry's switched edges include its children's.** -/
theorem children_sub_placedEdges {ϕ : Switching} {A B C : Formula} {w : SequentVertex}
    {Θ Θ' : Placement} (hC : C = .par A B ∨ C = .tensor A B) (hΘ : ∀ c ∈ Θ', c ∈ Θ) :
    ∀ c ∈ (A, MLL.child w .left) :: (B, MLL.child w .right) :: Θ', ∀ f ∈ treeEdges ϕ c.1 c.2,
      f ∈ placedEdges ϕ ((C, w) :: Θ) := by
  intro c hc f hf
  refine mem_placedEdges.mpr ?_
  simp only [List.mem_cons] at hc
  rcases hc with rfl | rfl | hc
  · exact ⟨(C, w), List.mem_cons_self,
      treeEdges_children_subset ϕ hC (List.mem_append_left _ hf)⟩
  · exact ⟨(C, w), List.mem_cons_self,
      treeEdges_children_subset ϕ hC (List.mem_append_right _ hf)⟩
  · exact ⟨c, List.mem_cons_of_mem _ (hΘ c hc), hf⟩

namespace Derivation

/-- **Without MIX, a derivation's links and the switched syntax forest join any two vertices of
the placement**, for every placement of its conclusions and every switching. By induction on the
derivation: the axiom's edge joins its two addresses; ⅋ joins its conclusion to the premise the
switching keeps; ⊗ joins its conclusion to both premises; exchange permutes the placement. -/
theorem joined_links : ∀ {Γ : List Formula} (d : Derivation Γ), d.MixFree → ∀ (Θ : Placement),
    Θ.map Prod.fst = Γ → ∀ (ϕ : Switching) {x y : SequentVertex} {C D : Formula},
      PlacedVertex Θ x C → PlacedVertex Θ y D → Joined (d.links Θ ++ placedEdges ϕ Θ) x y
  | _, .ax i, _, Θ, hΘ, ϕ, x, y, C, D, hx, hy => by
      match Θ, hΘ, hx, hy with
      | [(a, u), (b, v)], hΘ, hx, hy =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        have huv : Joined (Derivation.links (.ax i) [(.atom i, u), (.negAtom i, v)] ++
            placedEdges ϕ [(.atom i, u), (.negAtom i, v)]) u v :=
          Conn.single (by simp [Derivation.links])
        rcases hx.of_ax with rfl | rfl <;> rcases hy.of_ax with rfl | rfl
        · exact .refl _
        · exact huv
        · exact huv.symm
        · exact .refl _
  | _, .par (A := A) (B := B) (Γ := Δ) d, hm, Θ, hΘ, ϕ, x, y, C, D, hx, hy => by
      match Θ, hΘ, hx, hy with
      | (E, w) :: Θ, hΘ, hx, hy =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have hΘ' : ((A, MLL.child w .left) :: (B, MLL.child w .right) :: Θ).map Prod.fst =
            A :: B :: Δ := by
          simp [hΘ]
        have hsub : ∀ f ∈ d.links ((A, MLL.child w .left) :: (B, MLL.child w .right) :: Θ) ++
            placedEdges ϕ ((A, MLL.child w .left) :: (B, MLL.child w .right) :: Θ),
            f ∈ (Derivation.par d).links ((.par A B, w) :: Θ) ++
              placedEdges ϕ ((.par A B, w) :: Θ) := fun f hf => by
          rcases List.mem_append.mp hf with hf | hf
          · exact List.mem_append_left _ hf
          · exact List.mem_append_right _
              (mem_placedEdges_of_sub (children_sub_placedEdges (.inl rfl) fun _ h => h) hf)
        have hkept : PlacedVertex ((A, MLL.child w .left) :: (B, MLL.child w .right) :: Θ)
            (MLL.child w (kept ϕ w)) (if ϕ w then B else A) := by
          unfold kept
          cases ϕ w
          · exact PlacedVertex.root
          · exact PlacedVertex.root.mono fun c hc => List.mem_cons_of_mem _ hc
        have hedge : Joined ((Derivation.par d).links ((.par A B, w) :: Θ) ++
            placedEdges ϕ ((.par A B, w) :: Θ)) w (MLL.child w (kept ϕ w)) :=
          Conn.single (List.mem_append_right _ (by simp [placedEdges, treeEdges]))
        have toRoot : ∀ {z : SequentVertex} {F : Formula}, PlacedVertex ((.par A B, w) :: Θ) z F →
            Joined ((Derivation.par d).links ((.par A B, w) :: Θ) ++
              placedEdges ϕ ((.par A B, w) :: Θ)) z w := fun {z F} hz => by
          rcases hz.root_or_children (.inl rfl) with rfl | hz
          · exact .refl _
          · exact ((joined_links d hm _ hΘ' ϕ hz hkept).mono hsub).trans hedge.symm
        exact (toRoot hx).trans (toRoot hy).symm
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d₁ d₂, hm, Θ, hΘ, ϕ, x, y, C, D, hx, hy => by
      match Θ, hΘ, hx, hy with
      | (E, w) :: Θ, hΘ, hx, hy =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have hΘ₁ : ((A, MLL.child w .left) :: Θ.take Γ.length).map Prod.fst = A :: Γ := by
          simp only [List.map_cons, map_fst_take hΘ]
        have hΘ₂ : ((B, MLL.child w .right) :: Θ.drop Γ.length).map Prod.fst = B :: Δ := by
          simp only [List.map_cons, map_fst_drop hΘ]
        have hsub₁ : ∀ f ∈ d₁.links ((A, MLL.child w .left) :: Θ.take Γ.length) ++
            placedEdges ϕ ((A, MLL.child w .left) :: Θ.take Γ.length),
            f ∈ (Derivation.tensor d₁ d₂).links ((.tensor A B, w) :: Θ) ++
              placedEdges ϕ ((.tensor A B, w) :: Θ) := fun f hf => by
          rcases List.mem_append.mp hf with hf | hf
          · exact List.mem_append_left _ (List.mem_append_left _ hf)
          · refine List.mem_append_right _ (mem_placedEdges_of_sub ?_ hf)
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact children_sub_placedEdges (Θ' := []) (.inr rfl) (by simp) _
                List.mem_cons_self
            · exact children_sub_placedEdges (.inr rfl) (fun _ h => List.mem_of_mem_take h) _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
        have hsub₂ : ∀ f ∈ d₂.links ((B, MLL.child w .right) :: Θ.drop Γ.length) ++
            placedEdges ϕ ((B, MLL.child w .right) :: Θ.drop Γ.length),
            f ∈ (Derivation.tensor d₁ d₂).links ((.tensor A B, w) :: Θ) ++
              placedEdges ϕ ((.tensor A B, w) :: Θ) := fun f hf => by
          rcases List.mem_append.mp hf with hf | hf
          · exact List.mem_append_left _ (List.mem_append_right _ hf)
          · refine List.mem_append_right _ (mem_placedEdges_of_sub ?_ hf)
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact children_sub_placedEdges (Θ' := []) (.inr rfl) (by simp) _
                (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact children_sub_placedEdges (.inr rfl) (fun _ h => List.mem_of_mem_drop h) _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
        have hedge : ∀ b, Joined ((Derivation.tensor d₁ d₂).links ((.tensor A B, w) :: Θ) ++
            placedEdges ϕ ((.tensor A B, w) :: Θ)) w (MLL.child w b) := fun b =>
          Conn.single (List.mem_append_right _ (by cases b <;> simp [placedEdges, treeEdges]))
        have toRoot : ∀ {z : SequentVertex} {F : Formula},
            PlacedVertex ((.tensor A B, w) :: Θ) z F →
            Joined ((Derivation.tensor d₁ d₂).links ((.tensor A B, w) :: Θ) ++
              placedEdges ϕ ((.tensor A B, w) :: Θ)) z w := fun {z F} hz => by
          rcases hz.root_or_children (.inr rfl) with rfl | ⟨c, hc, π, e, hπ⟩
          · exact .refl _
          simp only [List.mem_cons] at hc
          have hcases : PlacedVertex ((A, MLL.child w .left) :: Θ.take Γ.length) z F ∨
              PlacedVertex ((B, MLL.child w .right) :: Θ.drop Γ.length) z F := by
            rcases hc with rfl | rfl | hc
            · exact .inl ⟨_, List.mem_cons_self, π, e, hπ⟩
            · exact .inr ⟨_, List.mem_cons_self, π, e, hπ⟩
            · rw [← List.take_append_drop Γ.length Θ] at hc
              rcases List.mem_append.mp hc with hc | hc
              · exact .inl ⟨c, List.mem_cons_of_mem _ hc, π, e, hπ⟩
              · exact .inr ⟨c, List.mem_cons_of_mem _ hc, π, e, hπ⟩
          rcases hcases with hz | hz
          · exact ((joined_links d₁ hm.1 _ hΘ₁ ϕ hz PlacedVertex.root).mono hsub₁).trans
              (hedge .left).symm
          · exact ((joined_links d₂ hm.2 _ hΘ₂ ϕ hz PlacedVertex.root).mono hsub₂).trans
              (hedge .right).symm
        exact (toRoot hx).trans (toRoot hy).symm
  | _, .mix _ _, hm, _, _, _, _, _, _, _, _, _ => hm.elim
  | _, .exch Γ d, hm, Θ, hΘ, ϕ, x, y, C, D, hx, hy => by
      have hp := swapAt_perm Γ.length Θ
      have ih := joined_links d hm (swapAt Γ.length Θ) (by rw [map_swapAt, hΘ, swapAt_append]) ϕ
        (hx.perm hp.symm) (hy.perm hp.symm)
      refine ih.mono fun f hf => ?_
      show f ∈ d.links _ ++ _
      rcases List.mem_append.mp hf with hf | hf
      · exact List.mem_append_left _ hf
      · exact List.mem_append_right _
          (mem_placedEdges_of_sub (fun c hc f hf => mem_placedEdges.mpr
            ⟨c, hp.mem_iff.mp hc, hf⟩) hf)

end Derivation

/-! ## Lifting named connectivity to the switching graphs -/

namespace ProofLikeStructure

variable {Γ : List Formula} {L : Links}

/-- **Each named edge names an edge of the switching graph** of the structure's choices for `ϕ`,
between live positions: an axiom for a pair of `L`, and a link's edge for an edge of the switched
syntax forest. The step of #323's `acyclic_of_correctMIX`, as a lemma. -/
theorem exists_edge_of_named (hL : IsLinking Γ L) (hd : JoinsDual Γ L) (ϕ : Switching) :
    ∀ f ∈ L ++ placedEdges ϕ (rootPlacement Γ 0),
      ∃ a ∈ ((structureOf Γ L).switching ((structureOf Γ L).switchingOf ϕ)).edges,
        a.1 ∈ (structureOf Γ L).live ∧ a.2 ∈ (structureOf Γ L).live ∧
          (structureOf Γ L).nameOf a.1 = f.1 ∧ (structureOf Γ L).nameOf a.2 = f.2 := by
  have hwf := wellFormed hL
  have hty := wellTyped hL rfl hd
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · have hax : axiomOf Γ f ∈ (structureOf Γ L).axioms := List.mem_map_of_mem hf
    have hlive := ((ProofStructure.wellFormed_iff _).mp hwf).2.1 _ hax
    have hat : ∀ v, v = (axiomOf Γ f).1 ∨ v = (axiomOf Γ f).2 →
        (structureOf Γ L).IsAtom v = true := fun v hv => by
      unfold ProofStructure.IsAtom
      rw [List.any_eq_true]
      exact ⟨axiomOf Γ f, hax, by rcases hv with rfl | rfl <;> simp⟩
    obtain ⟨h₁, h₂⟩ := mem_leafVertices hL hf
    refine ⟨axiomOf Γ f, ?_, hlive.1, hlive.2, nameOf_leaf hL h₁ (hat _ (.inl rfl)),
      nameOf_leaf hL h₂ (hat _ (.inr rfl))⟩
    rw [ProofStructure.switching_edges]
    exact List.mem_append_left _ hax
  · obtain ⟨c, hc, hf⟩ := mem_placedEdges.mp hf
    exact ProofStructure.exists_edge_of_treeEdges hwf cuts_eq hty (conclusions_label rfl) ϕ c.1 c.2
      (isVertex_of_mem_rootPlacement hc) f hf

/-- **The bridge for connectivity**: if, for every switching, the pairs of a linking `L` of `⊢ Γ`
joining dual atoms and the switched syntax forest join any two vertices of `⊢ Γ`, then every
switching graph of `structureOf Γ L` is connected. A named path is lifted edge by edge through
the names (#216), which are injective on live positions. -/
theorem switching_connected_of_joined (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    (h : ∀ (ϕ : Switching) {x y : SequentVertex} {C D : Formula},
      PlacedVertex (rootPlacement Γ 0) x C → PlacedVertex (rootPlacement Γ 0) y D →
        Joined (L ++ placedEdges ϕ (rootPlacement Γ 0)) x y)
    {c : List Bool} (hc : c.length = (structureOf Γ L).pars.length) :
    ((structureOf Γ L).switching c).connected = true := by
  have hwf := wellFormed hL
  have hty := wellTyped hL rfl hd
  have hΓ : (structureOf Γ L).conclusions.map (seqLabel Γ) = Γ := conclusions_label rfl
  obtain ⟨ϕ, rfl⟩ := ProofStructure.exists_switchingOf hwf cuts_eq hty hc
  rw [SwitchingGraph.connected_eq_true_iff (ProofStructure.switching_edgesScoped hwf _)]
  intro u hu v hv
  have hu' : u ∈ (structureOf Γ L).live := hu
  have hv' : v ∈ (structureOf Γ L).live := hv
  have hpv : ∀ {a}, a ∈ (structureOf Γ L).live →
      PlacedVertex (rootPlacement Γ 0) ((structureOf Γ L).nameOf a) (seqLabel Γ a) := fun ha =>
    placedVertex_of_isVertex (ProofStructure.nameOf_isVertex hwf cuts_eq hty hΓ ha)
  have lift : ∀ {x y}, Joined (L ++ placedEdges ϕ (rootPlacement Γ 0)) x y →
      ∀ a ∈ (structureOf Γ L).live, (structureOf Γ L).nameOf a = x →
        ∃ b ∈ (structureOf Γ L).live, (structureOf Γ L).nameOf b = y ∧
          ((structureOf Γ L).switching ((structureOf Γ L).switchingOf ϕ)).Reach a b := by
    intro x y hxy
    induction hxy with
    | refl x => exact fun a ha hax => ⟨a, ha, hax, .refl a⟩
    | fwd e _ ih =>
        intro a ha hax
        obtain ⟨g, hg, hg₁, hg₂, hn₁, hn₂⟩ := exists_edge_of_named hL hd ϕ _ e
        have e₁ := ProofStructure.nameOf_inj hwf cuts_eq hty hg₁ ha (hn₁.trans hax.symm)
        obtain ⟨b, hb, hbn, hr⟩ := ih g.2 hg₂ hn₂
        exact ⟨b, hb, hbn, (e₁ ▸ SwitchingGraph.Reach.of_mem hg).trans hr⟩
    | bwd e _ ih =>
        intro a ha hax
        obtain ⟨g, hg, hg₁, hg₂, hn₁, hn₂⟩ := exists_edge_of_named hL hd ϕ _ e
        have e₂ := ProofStructure.nameOf_inj hwf cuts_eq hty hg₂ ha (hn₂.trans hax.symm)
        obtain ⟨b, hb, hbn, hr⟩ := ih g.1 hg₁ hn₁
        exact ⟨b, hb, hbn, (e₂ ▸ (SwitchingGraph.Reach.of_mem hg).symm).trans hr⟩
  obtain ⟨b, hb, hbn, hr⟩ := lift (h ϕ (hpv hu') (hpv hv')) u hu' rfl
  rwa [ProofStructure.nameOf_inj hwf cuts_eq hty hb hv' hbn] at hr

/-- **The bridge for MLL**: a `CorrectMIX` structure of a linking whose named graphs join any two
vertices, for every switching, is `CorrectMLL`, when `⊢ Γ` is nonempty. -/
theorem correctMLL_of_joined (hL : IsLinking Γ L) (hd : JoinsDual Γ L) (hne : Γ ≠ [])
    (hmix : (structureOf Γ L).CorrectMIX = true)
    (h : ∀ (ϕ : Switching) {x y : SequentVertex} {C D : Formula},
      PlacedVertex (rootPlacement Γ 0) x C → PlacedVertex (rootPlacement Γ 0) y D →
        Joined (L ++ placedEdges ϕ (rootPlacement Γ 0)) x y) :
    (structureOf Γ L).CorrectMLL = true := by
  have hwf := wellFormed hL
  have hty := wellTyped hL rfl hd
  have hΓ : (structureOf Γ L).conclusions.map (seqLabel Γ) = Γ := conclusions_label rfl
  refine ProofStructure.correctMLL_iff.mpr ⟨hwf, ?_, fun c hc => ⟨?_, ?_⟩⟩
  · obtain ⟨A, Γ', rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨v, hv, -⟩ := ProofStructure.exists_name?_of_isVertex hwf hty hΓ
      (w := (0, [])) (A := A) ⟨A, rfl, by cases A <;> rfl⟩
    exact List.ne_nil_of_mem hv
  · exact (SwitchingGraph.forest_eq_true_iff).mpr ⟨ProofStructure.switching_edgesScoped hwf c,
      (ProofStructure.correctMIX_iff.mp hmix).2 c hc⟩
  · exact switching_connected_of_joined hL hd h hc

end ProofLikeStructure

/-- **The pairs of a list, found in a reorientation of it.** -/
theorem Reorient.mem_of_left {X X' : Links} (h : Reorient X X')
    {f : SequentVertex × SequentVertex} (hf : f ∈ X) : f ∈ X' ∨ (f.2, f.1) ∈ X' := by
  induction h with
  | nil => cases hf
  | cons hfe _ ih =>
      rcases List.mem_cons.mp hf with rfl | hf
      · rcases hfe with rfl | rfl
        · exact .inl List.mem_cons_self
        · exact .inr List.mem_cons_self
      · rcases ih hf with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr (List.mem_cons_of_mem _ h)

namespace Derivation

variable {Γ : List Formula} (d : Derivation Γ)

/-- **The structure of every MIX-free cut-free derivation is `CorrectMLL`**, proved on the syntax
alone: every switching graph is a tree. -/
theorem correctMLL (hm : d.MixFree) : (structureOf Γ d.linking).CorrectMLL = true :=
  correctMLL_of_joined d.isLinking d.joinsDual d.ne_nil d.correctMIX fun ϕ _ _ _ _ hx hy =>
    joined_links d hm _ (map_fst_rootPlacement Γ 0) ϕ hx hy

/-- **A linking equal to a MIX-free derivation's up to the orientation and the order of its
pairs is `CorrectMLL`**, on the syntax alone. -/
theorem correctMLL_of_linkEquiv (hm : d.MixFree) {L : Links} (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) (hdL : LinkEquiv d.linking L) : (structureOf Γ L).CorrectMLL = true := by
  obtain ⟨L₀, hr, hp⟩ := hdL
  refine correctMLL_of_joined hL hd d.ne_nil (d.correctMIX_of_linkEquiv hL hd ⟨L₀, hr, hp⟩)
    fun ϕ _ _ _ _ hx hy => ?_
  refine (joined_links d hm _ (map_fst_rootPlacement Γ 0) ϕ hx hy).mono_either fun a b hab => ?_
  rcases List.mem_append.mp hab with hab | hab
  · rcases hr.mem_of_left hab with h | h
    · exact .inl (List.mem_append_left _ (hp.mem_iff.mp h))
    · exact .inr (List.mem_append_left _ (hp.mem_iff.mp h))
  · exact .inl (List.mem_append_right _ hab)

end Derivation

/-! ## Counting edges: a MIX costs one edge -/

/-- **The edges of a formula's switched syntax tree**: two per ⊗, one per ⅋. -/
def Formula.switchedEdges : Formula → Nat
  | .atom _ => 0
  | .negAtom _ => 0
  | .tensor A B => A.switchedEdges + B.switchedEdges + 2
  | .par A B => A.switchedEdges + B.switchedEdges + 1

theorem treeEdges_length (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex),
    (treeEdges ϕ C w).length = C.switchedEdges
  | .atom _, _ | .negAtom _, _ => rfl
  | .tensor A B, w | .par A B, w => by
      simp only [treeEdges, List.length_cons, List.length_append, treeEdges_length ϕ A,
        treeEdges_length ϕ B, Formula.switchedEdges]

/-- **The switched syntax forest of a placement has as many edges as its formulas' trees.** -/
theorem placedEdges_length (ϕ : Switching) : ∀ Θ : Placement,
    (placedEdges ϕ Θ).length = (Θ.map fun c => c.1.switchedEdges).sum
  | [] => rfl
  | c :: Θ => by
      simp only [placedEdges, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        treeEdges_length] at *
      rw [← placedEdges_length ϕ Θ]
      rfl

theorem sum_switchedEdges_append (Θ Θ' : Placement) :
    ((Θ ++ Θ').map fun c => c.1.switchedEdges).sum =
      (Θ.map fun c => c.1.switchedEdges).sum + (Θ'.map fun c => c.1.switchedEdges).sum := by
  rw [List.map_append, List.sum_append]

theorem total_append : ∀ Γ Δ : List Formula, total (Γ ++ Δ) = total Γ + total Δ
  | [], _ => by simp [total]
  | A :: Γ, Δ => by simp only [List.cons_append, total, total_append Γ Δ]; omega

theorem Formula.size_dual : ∀ A : Formula, A.dual.size = A.size
  | .atom _ | .negAtom _ => rfl
  | .tensor a b | .par a b => by
      simp only [Formula.dual, Formula.size, Formula.size_dual a, Formula.size_dual b]

theorem length_linkEnds : ∀ L : Links, (linkEnds L).length = 2 * L.length
  | [] => rfl
  | e :: L => by
      have := length_linkEnds L
      simp only [linkEnds, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at this ⊢
      omega

theorem sum_switchedEdges_rootPlacement (Γ : List Formula) (k : Nat) :
    ((rootPlacement Γ k).map fun c => c.1.switchedEdges).sum =
      (Γ.map Formula.switchedEdges).sum := by
  have h : (rootPlacement Γ k).map (fun c => c.1.switchedEdges) =
      ((rootPlacement Γ k).map Prod.fst).map Formula.switchedEdges := by
    rw [List.map_map]
    rfl
  rw [h, map_fst_rootPlacement]

namespace Derivation

/-- **The number of MIX rules in a derivation.** -/
def mixCount : {Γ : List Formula} → Derivation Γ → Nat
  | _, .ax _ => 0
  | _, .par d => d.mixCount
  | _, .tensor d e => d.mixCount + e.mixCount
  | _, .mix d e => d.mixCount + e.mixCount + 1
  | _, .exch _ d => d.mixCount

theorem mixFree_of_mixCount : ∀ {Γ : List Formula} (d : Derivation Γ), d.mixCount = 0 → d.MixFree
  | _, .ax _, _ => trivial
  | _, .par d, h => mixFree_of_mixCount d h
  | _, .tensor d e, h => by
      simp only [mixCount] at h
      exact ⟨mixFree_of_mixCount d (by omega), mixFree_of_mixCount e (by omega)⟩
  | _, .mix _ _, h => by simp [mixCount] at h
  | _, .exch _ d, h => mixFree_of_mixCount d h

theorem mixCount_of_mixFree : ∀ {Γ : List Formula} (d : Derivation Γ), d.MixFree → d.mixCount = 0
  | _, .ax _, _ => rfl
  | _, .par d, h => mixCount_of_mixFree d h
  | _, .tensor d e, h => by
      simp only [Derivation.mixCount, mixCount_of_mixFree d h.1, mixCount_of_mixFree e h.2]
  | _, .mix _ _, h => h.elim
  | _, .exch _ d, h => mixCount_of_mixFree d h

/-- **Edges, vertices and MIX rules**: at every placement of its conclusions and for every
switching, a derivation's links and the switched syntax forest have one edge fewer than the
conclusions have vertices, less one edge for each MIX rule. By induction on the derivation. -/
theorem edges_length : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → ∀ ϕ : Switching,
      (d.links Θ).length + (placedEdges ϕ Θ).length + d.mixCount + 1 = total Γ
  | _, .ax i, Θ, hΘ, ϕ => by
      match Θ, hΘ with
      | [(a, u), (b, v)], hΘ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        rfl
  | _, .par (A := A) (B := B) (Γ := Δ) d, Θ, hΘ, ϕ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have ih := edges_length d ((A, MLL.child w .left) :: (B, MLL.child w .right) :: Θ)
          (by simp [hΘ]) ϕ
        simp only [placedEdges_length, List.map_cons, List.sum_cons, total,
          Formula.switchedEdges, Formula.size] at ih ⊢
        show (d.links _).length + _ + d.mixCount + 1 = _
        omega
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d₁ d₂, Θ, hΘ, ϕ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have ih₁ := edges_length d₁ ((A, MLL.child w .left) :: Θ.take Γ.length)
          (by simp only [List.map_cons, map_fst_take hΘ]) ϕ
        have ih₂ := edges_length d₂ ((B, MLL.child w .right) :: Θ.drop Γ.length)
          (by simp only [List.map_cons, map_fst_drop hΘ]) ϕ
        have hs := sum_switchedEdges_append (Θ.take Γ.length) (Θ.drop Γ.length)
        rw [List.take_append_drop] at hs
        have ht := total_append Γ Δ
        simp only [placedEdges_length, List.map_cons, List.sum_cons, total,
          Formula.switchedEdges, Formula.size] at ih₁ ih₂ ⊢
        show (d₁.links _ ++ d₂.links _).length + _ + (d₁.mixCount + d₂.mixCount) + 1 = _
        rw [List.length_append]
        omega
  | _, .mix (Γ := Γ) (Δ := Δ) d₁ d₂, Θ, hΘ, ϕ => by
      have ih₁ := edges_length d₁ _ (map_fst_take hΘ) ϕ
      have ih₂ := edges_length d₂ _ (map_fst_drop hΘ) ϕ
      have hs := sum_switchedEdges_append (Θ.take Γ.length) (Θ.drop Γ.length)
      rw [List.take_append_drop] at hs
      have ht := total_append Γ Δ
      simp only [placedEdges_length] at ih₁ ih₂ ⊢
      show (d₁.links _ ++ d₂.links _).length + _ + (d₁.mixCount + d₂.mixCount + 1) + 1 = _
      rw [List.length_append]
      omega
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, Θ, hΘ, ϕ => by
      have hp := swapAt_perm Γ.length Θ
      have ih := edges_length d (swapAt Γ.length Θ) (by rw [map_swapAt, hΘ, swapAt_append]) ϕ
      have hl : (placedEdges ϕ (swapAt Γ.length Θ)).length = (placedEdges ϕ Θ).length :=
        (hp.flatMap_right _).length_eq
      have ht : total (Γ ++ A :: B :: Δ) = total (Γ ++ B :: A :: Δ) := by
        simp only [total_append, total]; omega
      show (d.links _).length + _ + d.mixCount + 1 = _
      omega

end Derivation

/-! ## MLL sequentialisation -/

theorem Reorient.length_eq {X X' : Links} (h : Reorient X X') : X.length = X'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **A `CorrectMLL` linking's derivations have no MIX.** If a list of pairs `L` on `⊢ Γ` has a
`CorrectMLL` structure, every derivation whose linking equals `L` up to the orientation
and the order of its pairs is MIX-free: a switching graph that is a tree has one edge fewer than
vertices, and each MIX rule would remove one edge (`Derivation.edges_length`). -/
theorem Derivation.mixFree_of_correctMLL {Γ : List Formula} {L : Links}
    (hc : (structureOf Γ L).CorrectMLL = true) (d : Derivation Γ) (hdL : LinkEquiv d.linking L) :
    d.MixFree := by
  refine d.mixFree_of_mixCount ?_
  obtain ⟨L₀, hr, hp⟩ := hdL
  let ϕ : Switching := fun _ => false
  have hcount := d.edges_length (rootPlacement Γ 0) (map_fst_rootPlacement Γ 0) ϕ
  have hlenL : d.linking.length = L.length := hr.length_eq.trans hp.length_eq
  unfold ProofStructure.CorrectMLL at hc
  rw [Bool.and_eq_true, List.all_eq_true] at hc
  have htree := hc.2 _ (ProofStructure.mem_allChoices.mpr
    (ProofStructure.switchingOf_length (p := structureOf Γ L) ϕ))
  unfold SwitchingGraph.tree at htree
  simp only [Bool.and_eq_true, beq_iff_eq] at htree
  have hE := htree.2
  have e₁ := length_placedEdges_root ϕ Γ 0 0
  simp only [ProofStructure.switching, List.length_append, List.length_map, List.length_zip,
    ProofStructure.switchingOf_length, Nat.min_self, length_flatMap_two, List.length_nil,
    List.length_range', structureOf] at hE e₁
  unfold Derivation.linking at hlenL
  omega

/-- **Sequentialisation for MLL, on the syntax alone.** For a nonempty `⊢ Γ` and a linking `L` of
its leaves joining dual atoms whose structure is `CorrectMLL`, some MIX-free derivation of `⊢ Γ`
has the linking `L`, up to the orientation and the order of its pairs. #327's sequentialisation
gives a derivation, and the edge count makes it MIX-free. -/
theorem exists_mixFree_derivation_of_correctMLL {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) (hc : (structureOf Γ L).CorrectMLL = true) :
    ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L := by
  obtain ⟨d, hdL⟩ := exists_derivation_of_correctMIX hne hL hd
    (ProofStructure.correctMIX_of_correctMLL hc)
  exact ⟨d, d.mixFree_of_correctMLL hc hdL, hdL⟩

/-- **The typed MLL-correct linkings are exactly those of MIX-free derivations**, on the syntax
alone: a linking of dual atoms of a nonempty `⊢ Γ` is `CorrectMLL` exactly when it is the linking
of a MIX-free cut-free derivation of `⊢ Γ`, up to orientation and order. No basis. -/
theorem correctMLL_iff_mixFree_derivable {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    (structureOf Γ L).CorrectMLL = true ↔ ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L :=
  ⟨exists_mixFree_derivation_of_correctMLL hne hL hd,
    fun ⟨d, hm, hdL⟩ => d.correctMLL_of_linkEquiv hm hL hd hdL⟩

/-! ## The η-expanded derivation -/

namespace Derivation

/-- **The η-expanded derivation of `⊢ C, C^⊥`**: an axiom at an atom; at `⊗`, the tensor of the
two expansions, then the par of the duals; at `⅋`, the tensor of the exchanged expansions, then
the par. Exchanges bring the active formulas first. -/
def etaExpansion : (C : Formula) → Derivation [C, C.dual]
  | .atom i => .ax i
  | .negAtom i => .exch [] (.ax i)
  | .tensor a b =>
      .exch [] (.par (.exch [a.dual] (.exch [] (.tensor (etaExpansion a) (etaExpansion b)))))
  | .par a b =>
      .par (.exch [a] (.exch [] (.tensor (.exch [] (etaExpansion a)) (.exch [] (etaExpansion b)))))

/-- **The η-expanded derivation has no MIX.** -/
theorem etaExpansion_mixFree : ∀ C : Formula, (etaExpansion C).MixFree
  | .atom _ => trivial
  | .negAtom _ => trivial
  | .tensor a b => ⟨etaExpansion_mixFree a, etaExpansion_mixFree b⟩
  | .par a b => ⟨etaExpansion_mixFree a, etaExpansion_mixFree b⟩

end Derivation

end TranscendentalSyntax.MLL
