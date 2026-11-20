import TranscendentalSyntax.StructureRepresentation
import TranscendentalSyntax.DerivationConnectedness
import TranscendentalSyntax.CorrectionGraphsCuts

/-!
# The switching graphs of an eligible structure are its named graphs

The bridge that #329's review (section 2) and #328's review (section 2) asked for in #58's C3
programme: a direct correspondence, through #216's names, between the switching graphs of a
library `ProofStructure` and named graphs on the vertices of its sequent, so that `CorrectMLL`
(connectedness as well as acyclicity) transfers from an eligible structure to #315's
`structureOf Γ (p.linkingOf label)`. What is proved is about the library's `ProofStructure`,
`CorrectMLL`, `CorrectMIX` and `structureOf`, syntactically: no constellation, execution,
behaviour, orthogonality, stable vehicle or basis is used, and #319's located-test
characterisation is not used.

**Eligible**, as in `StructureRepresentation`: `p` well formed (the library's reading of ES2022
Def 4.1), cut-free, and well typed by `label` with `p.conclusions.map label = Γ`; positions any
`Fin n`, numbered in any order, links in any order.

**The correspondence**, for every switching `ϕ` of `⊢ Γ`'s par vertices and the structure's
choices `p.switchingOf ϕ` (#314; every choice of premises arises so, `exists_switchingOf`):
- **vertices** (`ProofStructure.live_names`): the names are a bijection from the live positions
  onto the vertices of `⊢ Γ` (#216's `nameOf_inj`, `nameOf_isVertex`, `exists_name?_of_isVertex`);
- **edges, with multiplicity** (`ProofStructure.namePair_edges_perm`): the list of the names of the
  switching graph's edges is a permutation of the named graph `p.axiomLinking ++ placedEdges ϕ
  (rootPlacement Γ 0)`: the axioms' names, in their own orientation, and the switched syntax forest
  of `⊢ Γ` (#323). Each edge names a named edge (`ProofStructure.namePair_mem_named`); the switching
  graph has no repeated edge (`ProofStructure.switching_edges_nodup`, from Def 4.1's counts); and
  the two lists have the same length (`ProofStructure.length_named`), since the tensor and par
  links correspond to the ⊗ and ⅋ vertices (#314's `structurePieces_perm`).

**Connectivity and acyclicity both ways.** A switching graph is connected exactly when its named
graph joins any two vertices of `⊢ Γ` (`ProofStructure.connected_iff_spans`, `Spans`), and has no
cycle exactly when its named graph is a multigraph forest (`ProofStructure.not_hasCycle_iff`,
#325's `MultiForest`). So `p.CorrectMLL` is `Γ ≠ []` and, for every `ϕ`, a spanning multigraph
forest (`ProofStructure.correctMLL_iff_named`), and `p.CorrectMIX` is #325's `MultiAcyclic` of
`p.axiomLinking` at the root placement (`ProofStructure.correctMIX_iff_multiAcyclic`). Both
conditions are unchanged by reorienting the axioms' pairs; and the axioms' names of
`structureOf Γ L` are `L` (`ProofLikeStructure.axiomLinking_structureOf`).

**Proved.**
- `ProofStructure.correctMLL_eq`: for eligible `p`,
  `p.CorrectMLL = (structureOf Γ (p.linkingOf label)).CorrectMLL`.
- `ProofStructure.correctMIX_eq_of_names`: `p.CorrectMIX = (structureOf Γ (p.linkingOf
  label)).CorrectMIX`, the equality of #328's `correctMIX_eq` proved on the named graphs, without
  #319's located tests and without a stable vehicle.
- With #329: for nonempty `Γ`, `p` is `CorrectMLL` exactly when its linking is a MIX-free cut-free
  derivation's, up to the orientation and the order of its pairs
  (`ProofStructure.correctMLL_iff_mixFree_derivable`), and then every derivation with that linking
  is MIX-free (`ProofStructure.mixFree_of_correctMLL`). With #325 and #327:
  `ProofStructure.correctMIX_iff_derivable_of_names`, for all of cut-free MLL+MIX.

**Not claimed.** ES2022 Thms 4.25 and 4.26 (certifiability, Def 4.24), which ES2022 cites and the
library does not prove; that `structureOf Γ L` is Figure 24's translation; an isomorphism of
`ProofStructure`s between `p` and `structureOf Γ (p.linkingOf label)` (what is proved is the
correspondence of each switching graph with one named graph, for vertices and edges); structures
with cuts; the empty sequent in the derivability statements. Nothing here is about the located
semantics, which recognises MLL+MIX (`CorrectMIX`), not `CorrectMLL`: #329's review, section 3.
-/

namespace TranscendentalSyntax.MLL

open ProofLikeStructure

/-! ## Lists -/

theorem nodup_of_nodup_ends {α : Type} : ∀ {l : List (α × α)},
    (l.flatMap fun e => [e.1, e.2]).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | e :: l, h => by
      rw [List.flatMap_cons] at h
      obtain ⟨-, h₂, h₃⟩ := List.nodup_append.mp h
      refine List.nodup_cons.mpr ⟨fun he => ?_, nodup_of_nodup_ends h₂⟩
      exact h₃ e.1 (by simp) e.1 (List.mem_flatMap.mpr ⟨e, he, by simp⟩) rfl

theorem nodup_map_on {α β : Type} {l : List α} {f : α → β} (hl : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (hl.imp_of_mem fun ha hb hne e => hne (hf _ ha _ hb e))

theorem mem_zip_map_self_iff {α β : Type} {g : α → β} : ∀ {l : List α} {a : α} {b : β},
    (a, b) ∈ l.zip (l.map g) → a ∈ l ∧ b = g a
  | [], _, _, h => by simp at h
  | x :: l, a, b, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨List.mem_cons_self, rfl⟩
      · obtain ⟨h₁, h₂⟩ := mem_zip_map_self_iff h
        exact ⟨List.mem_cons_of_mem _ h₁, h₂⟩

theorem exists_index_of_mem_take_drop {α : Type} {l : List α} {j : Nat} {x : α}
    (h : x ∈ l.take j ++ l.drop (j + 1)) : ∃ (i : Nat) (hi : i < l.length), i ≠ j ∧ l[i] = x := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    have hi' : i < j ∧ i < l.length := by simp at hi; omega
    exact ⟨i, hi'.2, by omega, by rw [List.getElem_take]⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have hk' : j + 1 + k < l.length := by simp at hk; omega
    exact ⟨j + 1 + k, hk', by omega, by rw [List.getElem_drop]⟩

theorem le_sum_of_mem_nat {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h
        omega

theorem Reorient.symm {X X' : Links} (h : Reorient X X') : Reorient X' X := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
      rcases h with rfl | rfl
      · exact .cons (.inl rfl) ih
      · exact .cons (.inr rfl) ih

/-! ## Named graphs -/

/-- **The named graph spans `⊢ Γ`**: its edges join any two vertices of `⊢ Γ`. -/
def Spans (Γ : List Formula) (E : Links) : Prop :=
  ∀ (x y : SequentVertex) (C D : Formula), IsVertex Γ x C → IsVertex Γ y D → Joined E x y

theorem Spans.reorient {Γ : List Formula} {X X' P : Links} (hr : Reorient X X')
    (h : Spans Γ (X ++ P)) : Spans Γ (X' ++ P) := fun x y C D hx hy =>
  (h x y C D hx hy).mono_either fun a b hab => by
    rcases List.mem_append.mp hab with hab | hab
    · rcases hr.mem_of_left hab with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr (List.mem_append_left _ h)
    · exact .inl (List.mem_append_right _ hab)

theorem spans_iff_of_reorient {Γ : List Formula} {X X' P : Links} (hr : Reorient X X') :
    Spans Γ (X ++ P) ↔ Spans Γ (X' ++ P) :=
  ⟨Spans.reorient hr, Spans.reorient hr.symm⟩

theorem multiForest_iff_of_reorient {X X' P : Links} (hr : Reorient X X') :
    MultiForest (X ++ P) ↔ MultiForest (X' ++ P) :=
  ⟨fun h => h.reorient (hr.append (Reorient.refl _)),
    fun h => h.reorient (hr.symm.append (Reorient.refl _))⟩

/-! ## The switched syntax forest at a vertex -/

/-- **The switched edges below a subformula are among the formula's.** -/
theorem treeEdges_at_subset (ϕ : Switching) (i : Nat) : ∀ (π : List Branch) (B C : Formula)
    (σ : List Branch), B.at? π = some C →
      ∀ f ∈ treeEdges ϕ C (i, σ ++ π), f ∈ treeEdges ϕ B (i, σ)
  | [], B, C, σ, h, f, hf => by
      simp only [Formula.at?, Option.some.injEq] at h
      subst h
      simpa using hf
  | b :: π, B, C, σ, h, f, hf => by
      have hf' : f ∈ treeEdges ϕ C (i, (σ ++ [b]) ++ π) := by
        rwa [List.append_assoc, List.singleton_append]
      cases B with
      | atom _ => simp [Formula.at?] at h
      | negAtom _ => simp [Formula.at?] at h
      | tensor A₁ A₂ =>
          cases b with
          | left =>
              exact treeEdges_children_subset ϕ (A := A₁) (B := A₂) (.inr rfl)
                (List.mem_append_left _ (treeEdges_at_subset ϕ i π A₁ C _ h f hf'))
          | right =>
              exact treeEdges_children_subset ϕ (A := A₁) (B := A₂) (.inr rfl)
                (List.mem_append_right _ (treeEdges_at_subset ϕ i π A₂ C _ h f hf'))
      | par A₁ A₂ =>
          cases b with
          | left =>
              exact treeEdges_children_subset ϕ (A := A₁) (B := A₂) (.inl rfl)
                (List.mem_append_left _ (treeEdges_at_subset ϕ i π A₁ C _ h f hf'))
          | right =>
              exact treeEdges_children_subset ϕ (A := A₁) (B := A₂) (.inl rfl)
                (List.mem_append_right _ (treeEdges_at_subset ϕ i π A₂ C _ h f hf'))

/-- **The switched edges at a vertex of `⊢ Γ` are edges of its switched syntax forest.** -/
theorem mem_placedEdges_of_isVertex {Γ : List Formula} (ϕ : Switching) {w : SequentVertex}
    {C : Formula} (hw : IsVertex Γ w C) {f : SequentVertex × SequentVertex}
    (hf : f ∈ treeEdges ϕ C w) : f ∈ placedEdges ϕ (rootPlacement Γ 0) := by
  obtain ⟨B, hB, hat⟩ := hw
  refine mem_placedEdges.mpr ⟨(B, (0 + w.1, [])), mem_rootPlacement_of 0 w.1 hB, ?_⟩
  simp only [Nat.zero_add]
  exact treeEdges_at_subset ϕ w.1 w.2 B C [] hat f (by simpa using hf)

/-! ## Counting the switched syntax edges -/

/-- **The switched edges a piece of a test stands for**: two for a ⊗ vertex, one for a ⅋. -/
def TestPiece.weight : TestPiece → Nat
  | .tensor _ => 2
  | .par _ => 1
  | .concl _ => 0

theorem sum_weight_treePieces (i : Nat) : ∀ (A : Formula) (π : List Branch),
    ((treePieces i A π).map TestPiece.weight).sum = A.switchedEdges
  | .atom _, _ | .negAtom _, _ => rfl
  | .tensor a b, π | .par a b, π => by
      simp only [treePieces, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        sum_weight_treePieces i a, sum_weight_treePieces i b, TestPiece.weight,
        Formula.switchedEdges]
      omega

theorem sum_weight_zipIdx : ∀ (Γ : List Formula) (k : Nat),
    (((Γ.zipIdx k).flatMap fun ai => treePieces ai.2 ai.1 []).map TestPiece.weight).sum =
      (Γ.map Formula.switchedEdges).sum
  | [], _ => rfl
  | A :: Γ, k => by
      simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append,
        sum_weight_treePieces, sum_weight_zipIdx Γ (k + 1), List.map_cons, List.sum_cons]

theorem sum_map_const_nat {α : Type} (c : Nat) : ∀ l : List α, (l.map fun _ => c).sum = c * l.length
  | [] => by simp
  | _ :: l => by
      simp only [List.map_cons, List.sum_cons, sum_map_const_nat c l, List.length_cons]
      rw [Nat.mul_succ]
      omega

/-- **The switched syntax forest of `⊢ Γ` has the weight of its test's pieces.** -/
theorem sum_weight_sequentPieces (Γ : List Formula) :
    ((sequentPieces Γ).map TestPiece.weight).sum = (Γ.map Formula.switchedEdges).sum := by
  unfold sequentPieces
  rw [List.map_append, List.sum_append, sum_weight_zipIdx, List.map_map]
  have : (TestPiece.weight ∘ TestPiece.concl) = fun _ => 0 := rfl
  rw [this, sum_map_const_nat]
  omega

theorem length_placedEdges_rootPlacement (ϕ : Switching) (Γ : List Formula) :
    (placedEdges ϕ (rootPlacement Γ 0)).length = (Γ.map Formula.switchedEdges).sum := by
  rw [placedEdges_length]
  have h := congrArg (fun l => (l.map Formula.switchedEdges).sum) (map_fst_rootPlacement Γ 0)
  simp only [List.map_map] at h
  exact h

/-! ## Edges to edges, with multiplicity -/

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

/-- **The weight of a structure's pieces**: two for each tensor link, one for each par link. -/
theorem sum_weight_structurePieces :
    ((structurePieces p).map TestPiece.weight).sum = 2 * p.tensors.length + p.pars.length := by
  unfold structurePieces
  simp only [List.map_append, List.map_map, List.sum_append]
  have h₁ : (TestPiece.weight ∘ fun l : BinaryLink n => TestPiece.tensor (p.nameOf l.principal)) =
      fun _ => 2 := rfl
  have h₂ : (TestPiece.weight ∘ fun l : BinaryLink n => TestPiece.par (p.nameOf l.principal)) =
      fun _ => 1 := rfl
  have h₃ : (TestPiece.weight ∘ fun v : Fin n => TestPiece.concl (p.conclusions.idxOf v)) =
      fun _ => 0 := rfl
  rw [h₁, h₂, h₃, sum_map_const_nat, sum_map_const_nat, sum_map_const_nat]
  omega

theorem mem_live_of_mem_switching {c : List Bool} (hwf : p.WellFormed = true) {a : Edge n}
    (ha : a ∈ (p.switching c).edges) : a.1 ∈ p.live ∧ a.2 ∈ p.live := by
  have h := List.all_eq_true.mp (switching_edgesScoped hwf c) a ha
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact h

/-- **A switching graph of a cut-free well-formed structure has no repeated edge**: each axiom
end is introduced once, each premise kept once, and no axiom end concludes a tensor or par
link. -/
theorem switching_edges_nodup (hwf : p.WellFormed = true) (hcut : p.cuts = []) (c : List Bool) :
    (p.switching c).edges.Nodup := by
  rw [switching_edges_cuts, hcut, List.append_nil]
  refine List.nodup_append.mpr ⟨nodup_of_nodup_ends (nodup_ends hwf),
    List.Pairwise.of_map Prod.snd (fun _ _ h e => h (congrArg Prod.snd e))
      (nodup_kept_premises_cuts hwf c), ?_⟩
  intro a ha b hb hab
  subst hab
  have hprin : ∃ l ∈ p.tensors ++ p.pars, l.principal = a.1 := by
    unfold keptEdges at hb
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hb
    rcases hb with ⟨l, hl, rfl | rfl⟩ | ⟨⟨l, b⟩, hlb, rfl⟩
    · exact ⟨l, List.mem_append_left _ hl, rfl⟩
    · exact ⟨l, List.mem_append_left _ hl, rfl⟩
    · exact ⟨l, List.mem_append_right _ (List.of_mem_zip hlb).1, rfl⟩
  obtain ⟨l, hl, hla⟩ := hprin
  have hlive := (((wellFormed_iff p).mp hwf).2.1 a ha).1
  have hc := (counts_of_live hwf hlive).1
  rw [introCount_eq_sum] at hc
  have h₁ : 1 ≤ (p.axioms.map (endCount a.1)).sum :=
    Nat.le_trans (endCount_pos (.inl rfl)) (le_sum_of_mem_nat (List.mem_map_of_mem ha))
  have h₂ : 1 ≤ (p.tensors.map (principalCount a.1)).sum + (p.pars.map (principalCount a.1)).sum := by
    rcases List.mem_append.mp hl with hl | hl
    · have := le_sum_of_mem_nat (List.mem_map_of_mem (f := principalCount a.1) hl)
      rw [principalCount_of_eq hla] at this
      omega
    · have := le_sum_of_mem_nat (List.mem_map_of_mem (f := principalCount a.1) hl)
      rw [principalCount_of_eq hla] at this
      omega
  omega

variable (hwf : p.WellFormed = true) {label : Fin n → Formula} (hty : p.WellTyped label = true)
  (hcut : p.cuts = []) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)

include hwf hty hcut hΓ in
/-- **The live positions are named bijectively by the vertices of `⊢ Γ`** (#216): each live
position names a vertex of its label, two live positions with one name are one, and each vertex
names a live position of its formula. -/
theorem live_names :
    (∀ v ∈ p.live, IsVertex Γ (p.nameOf v) (label v)) ∧
      (∀ u ∈ p.live, ∀ v ∈ p.live, p.nameOf u = p.nameOf v → u = v) ∧
      (∀ x C, IsVertex Γ x C → ∃ v ∈ p.live, p.nameOf v = x ∧ label v = C) :=
  ⟨fun _ hv => nameOf_isVertex hwf hcut hty hΓ hv,
    fun _ hu _ hv h => nameOf_inj hwf hcut hty hu hv h,
    fun _ _ hx => let ⟨v, hv, hn, hl⟩ := exists_name?_of_isVertex hwf hty hΓ hx
      ⟨v, hv, nameOf_eq hn, hl⟩⟩

include hwf hty hcut hΓ in
/-- **Each edge of a switching graph names an edge of the named graph**: an axiom names its pair
of `axiomLinking`, a tensor link's premise edge the ⊗ vertex's edge to that premise, and a par
link's kept edge the ⅋ vertex's edge to the premise the switching keeps. -/
theorem namePair_mem_named (ϕ : Switching) {a : Edge n}
    (ha : a ∈ (p.switching (p.switchingOf ϕ)).edges) :
    p.namePair a ∈ p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0) := by
  have hty' := hty
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty'
  have key : ∀ l ∈ p.tensors ++ p.pars, ∀ b, p.namePair (l.principal, l.premise b) =
      (p.nameOf l.principal, child (p.nameOf l.principal) b) := fun l hl b => by
    unfold namePair
    rw [nameOf_premise hwf hcut hty hΓ hl b]
    rfl
  rw [switching_edges, hcut, List.append_nil] at ha
  rcases List.mem_append.mp ha with ha | ha
  · exact List.mem_append_left _ (List.mem_map_of_mem ha)
  refine List.mem_append_right _ ?_
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
    have hl' : l ∈ p.tensors ++ p.pars := List.mem_append_left _ hl
    have hv := nameOf_isVertex hwf hcut hty hΓ (((wellFormed_iff p).mp hwf).2.2.1 l hl').1
    rw [hty'.1.1.2 l hl] at hv
    refine mem_placedEdges_of_isVertex ϕ hv ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [show (l.principal, l.left) = (l.principal, l.premise .left) from rfl, key l hl']
      simp [treeEdges]
    · rw [show (l.principal, l.right) = (l.principal, l.premise .right) from rfl, key l hl']
      simp [treeEdges]
  · obtain ⟨⟨l, b⟩, hlb, rfl⟩ := List.mem_map.mp ha
    unfold switchingOf at hlb
    obtain ⟨hl, rfl⟩ := mem_zip_map_self_iff hlb
    have hl' : l ∈ p.tensors ++ p.pars := List.mem_append_right _ hl
    have hv := nameOf_isVertex hwf hcut hty hΓ (((wellFormed_iff p).mp hwf).2.2.1 l hl').1
    rw [hty'.1.2 l hl] at hv
    refine mem_placedEdges_of_isVertex ϕ hv ?_
    have hc : l.chosen (ϕ (p.nameOf l.principal)) = l.premise (kept ϕ (p.nameOf l.principal)) := by
      unfold kept BinaryLink.chosen
      cases ϕ (p.nameOf l.principal) <;> rfl
    show p.namePair (l.principal, l.chosen (ϕ (p.nameOf l.principal))) ∈ _
    rw [hc, key l hl']
    simp [treeEdges]

include hwf hty hcut hΓ in
/-- **The named graph has as many edges as each switching graph**: the axioms, two edges for
each tensor link and one for each par link, against the pairs of `axiomLinking`, two edges for
each ⊗ vertex and one for each ⅋ vertex of `⊢ Γ`; the links correspond to the vertices
(#314's `structurePieces_perm`). -/
theorem length_named (ϕ : Switching) :
    (p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0)).length =
      (p.switching (p.switchingOf ϕ)).edges.length := by
  have hw := List.Perm.sum_nat ((structurePieces_perm hwf hcut hty hΓ).map TestPiece.weight)
  rw [sum_weight_structurePieces, sum_weight_sequentPieces] at hw
  rw [List.length_append, length_placedEdges_rootPlacement, ← hw, switching_edges_cuts, hcut]
  simp only [axiomLinking, keptEdges, List.length_append, List.length_map, List.length_zip,
    switchingOf_length, Nat.min_self, ProofLikeStructure.length_flatMap_two, List.length_nil]
  omega

include hwf hty hcut hΓ in
/-- **Edges to edges, with multiplicity**: the names of the edges of the switching graph for
`switchingOf ϕ` are the named graph's edges, `axiomLinking` and the switched syntax forest of
`⊢ Γ` for `ϕ`, up to order. -/
theorem namePair_edges_perm (ϕ : Switching) :
    ((p.switching (p.switchingOf ϕ)).edges.map p.namePair).Perm
      (p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0)) :=
  perm_of_nodup_subset
    (nodup_map_on (switching_edges_nodup hwf hcut _) fun a ha b hb h => by
      have la := mem_live_of_mem_switching hwf ha
      have lb := mem_live_of_mem_switching hwf hb
      exact Prod.ext (nameOf_inj hwf hcut hty la.1 lb.1 (congrArg Prod.fst h))
        (nameOf_inj hwf hcut hty la.2 lb.2 (congrArg Prod.snd h)))
    (fun f hf => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
      exact namePair_mem_named hwf hty hcut hΓ ϕ ha)
    (Nat.le_of_eq (by rw [length_named hwf hty hcut hΓ, List.length_map]))

include hwf hty hcut hΓ in
/-- **Each named edge is the name of an edge** of the switching graph for `switchingOf ϕ`,
between live positions. -/
theorem exists_switching_edge_of_named (ϕ : Switching) {f : SequentVertex × SequentVertex}
    (hf : f ∈ p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0)) :
    ∃ a ∈ (p.switching (p.switchingOf ϕ)).edges,
      a.1 ∈ p.live ∧ a.2 ∈ p.live ∧ p.nameOf a.1 = f.1 ∧ p.nameOf a.2 = f.2 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((namePair_edges_perm hwf hty hcut hΓ ϕ).mem_iff.mpr hf)
  have la := mem_live_of_mem_switching hwf ha
  exact ⟨a, ha, la.1, la.2, rfl, rfl⟩

/-! ## Connectivity and acyclicity, both ways -/

include hwf hty hcut hΓ in
/-- **A switching graph is connected exactly when its named graph spans `⊢ Γ`.** -/
theorem connected_iff_spans (ϕ : Switching) :
    (p.switching (p.switchingOf ϕ)).connected = true ↔
      Spans Γ (p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0)) := by
  rw [SwitchingGraph.connected_eq_true_iff (switching_edgesScoped hwf _)]
  obtain ⟨hin, hinj, hsurj⟩ := live_names hwf hty hcut hΓ
  constructor
  · intro h x y C D hx hy
    obtain ⟨u, hu, rfl, -⟩ := hsurj x C hx
    obtain ⟨v, hv, rfl, -⟩ := hsurj y D hy
    have reach : ∀ {u v}, (p.switching (p.switchingOf ϕ)).Reach u v →
        Joined (p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0)) (p.nameOf u) (p.nameOf v) := by
      intro u v hr
      induction hr with
      | refl => exact .refl _
      | step d _ ih =>
          obtain ⟨i, b⟩ := d
          have he := namePair_mem_named hwf hty hcut hΓ ϕ (List.getElem_mem i.isLt)
          refine Conn.trans ?_ ih
          cases b
          · exact Conn.single he
          · exact Conn.single' he
    exact reach (h u hu v hv)
  · intro h u hu v hv
    have lift : ∀ {x y}, Joined (p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0)) x y →
        ∀ a ∈ p.live, p.nameOf a = x → ∃ b ∈ p.live, p.nameOf b = y ∧
          (p.switching (p.switchingOf ϕ)).Reach a b := by
      intro x y hxy
      induction hxy with
      | refl x => exact fun a ha hax => ⟨a, ha, hax, .refl a⟩
      | fwd e _ ih =>
          intro a ha hax
          obtain ⟨g, hg, hg₁, hg₂, hn₁, hn₂⟩ := exists_switching_edge_of_named hwf hty hcut hΓ ϕ e
          have e₁ := hinj _ hg₁ _ ha (hn₁.trans hax.symm)
          obtain ⟨b, hb, hbn, hr⟩ := ih g.2 hg₂ hn₂
          exact ⟨b, hb, hbn, (e₁ ▸ SwitchingGraph.Reach.of_mem hg).trans hr⟩
      | bwd e _ ih =>
          intro a ha hax
          obtain ⟨g, hg, hg₁, hg₂, hn₁, hn₂⟩ := exists_switching_edge_of_named hwf hty hcut hΓ ϕ e
          have e₂ := hinj _ hg₂ _ ha (hn₂.trans hax.symm)
          obtain ⟨b, hb, hbn, hr⟩ := ih g.1 hg₁ hn₁
          exact ⟨b, hb, hbn, (e₂ ▸ (SwitchingGraph.Reach.of_mem hg).symm).trans hr⟩
    obtain ⟨b, hb, hbn, hr⟩ := lift (h _ _ _ _ (hin u hu) (hin v hv)) u hu rfl
    rwa [hinj _ hb _ hv hbn] at hr

include hwf hty hcut hΓ in
/-- **A switching graph is acyclic exactly when its named graph is a multigraph forest.** -/
theorem not_hasCycle_iff (ϕ : Switching) :
    ¬ (p.switching (p.switchingOf ϕ)).HasCycle ↔
      MultiForest (p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0)) := by
  have hperm := namePair_edges_perm hwf hty hcut hΓ ϕ
  obtain ⟨-, hinj, -⟩ := live_names hwf hty hcut hΓ
  let g := p.switching (p.switchingOf ϕ)
  let M := g.edges.map p.namePair
  constructor
  · intro hno
    refine MultiForest.perm hperm ?_
    intro e he hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hj' : j < g.edges.length := by simpa using hj
    have hsplit := erase_getElem_perm M hj
    have lift : ∀ {x y}, Conn (fun x y => (x, y) ∈ M.erase M[j]) x y →
        ∀ u ∈ p.live, p.nameOf u = x → ∃ v ∈ p.live, p.nameOf v = y ∧ Conn (g.AvoidAdj j) u v := by
      intro x y hc
      induction hc with
      | refl x => exact fun u hu hux => ⟨u, hu, hux, .refl u⟩
      | @fwd x y z hxy _ ih =>
          intro u hu hux
          obtain ⟨i, hi, hij, hie⟩ := exists_index_of_mem_take_drop (hsplit.mem_iff.mp hxy)
          have hi' : i < g.edges.length := by simpa [M] using hi
          have hie' : p.namePair g.edges[i] = (x, y) := by simpa [M] using hie
          have lb := mem_live_of_mem_switching hwf (List.getElem_mem hi')
          have hu' := hinj _ lb.1 _ hu ((congrArg Prod.fst hie').trans hux.symm)
          obtain ⟨v, hv, hvz, hcv⟩ := ih _ lb.2 (congrArg Prod.snd hie')
          exact ⟨v, hv, hvz, .fwd ⟨i, hi', hij, by rw [← hu']⟩ hcv⟩
      | @bwd x y z hxy _ ih =>
          intro u hu hux
          obtain ⟨i, hi, hij, hie⟩ := exists_index_of_mem_take_drop (hsplit.mem_iff.mp hxy)
          have hi' : i < g.edges.length := by simpa [M] using hi
          have hie' : p.namePair g.edges[i] = (y, x) := by simpa [M] using hie
          have lb := mem_live_of_mem_switching hwf (List.getElem_mem hi')
          have hu' := hinj _ lb.2 _ hu ((congrArg Prod.snd hie').trans hux.symm)
          obtain ⟨v, hv, hvz, hcv⟩ := ih _ lb.1 (congrArg Prod.fst hie')
          exact ⟨v, hv, hvz, .bwd ⟨i, hi', hij, by rw [← hu']⟩ hcv⟩
    have hMj : M[j] = p.namePair g.edges[j] := List.getElem_map ..
    have lj := mem_live_of_mem_switching hwf (List.getElem_mem hj')
    obtain ⟨v, hv, hvn, hcv⟩ := lift hc _ lj.1 (by rw [hMj]; rfl)
    have : v = (g.edges[j]).2 := hinj _ hv _ lj.2 (by rw [hvn, hMj]; rfl)
    subst this
    exact hno (SwitchingGraph.hasCycle_of_avoid hj' hcv.symm)
  · intro hN hcyc
    have hM : MultiForest M := hN.perm hperm.symm
    obtain ⟨j, hj, hconn⟩ := hcyc.exists_avoid
    have hj' : j < M.length := by simpa [M] using hj
    have hsplit := erase_getElem_perm M hj'
    refine hM (M[j]) (List.getElem_mem hj') ?_
    have hc := hconn.map (r := p.nameOf)
      (E' := fun x y => (x, y) ∈ M.erase M[j]) fun x y hxy => by
        obtain ⟨i, hi, hij, hie⟩ := hxy
        left
        refine hsplit.mem_iff.mpr ?_
        have hi' : i < M.length := by simpa [M] using hi
        have := getElem_mem_take_append_drop M hi' hij
        rwa [List.getElem_map, hie] at this
    simpa [M, List.getElem_map, namePair] using hc

/-! ## Correctness on the named graphs -/

include hwf hty hcut hΓ in
/-- **`CorrectMIX` on the named graphs**: an eligible structure is `CorrectMIX` exactly when its
axioms' names and the switched syntax forest of `⊢ Γ` make a multigraph forest, for every
switching of `⊢ Γ`. -/
theorem correctMIX_iff_multiAcyclic :
    p.CorrectMIX = true ↔ MultiAcyclic (rootPlacement Γ 0) p.axiomLinking := by
  rw [correctMIX_iff]
  constructor
  · rintro ⟨-, h⟩ ϕ
    exact (not_hasCycle_iff hwf hty hcut hΓ ϕ).mp (h _ (switchingOf_length ϕ))
  · intro h
    refine ⟨hwf, fun c hc => ?_⟩
    obtain ⟨ϕ, rfl⟩ := exists_switchingOf hwf hcut hty hc
    exact (not_hasCycle_iff hwf hty hcut hΓ ϕ).mpr (h ϕ)

include hwf hty hcut hΓ in
/-- **`CorrectMLL` on the named graphs**: an eligible structure is `CorrectMLL` exactly when
`⊢ Γ` is nonempty and, for every switching of `⊢ Γ`, its axioms' names and the switched syntax
forest make a multigraph forest that joins any two vertices of `⊢ Γ`. -/
theorem correctMLL_iff_named :
    p.CorrectMLL = true ↔ Γ ≠ [] ∧ ∀ ϕ : Switching,
      MultiForest (p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0)) ∧
        Spans Γ (p.axiomLinking ++ placedEdges ϕ (rootPlacement Γ 0)) := by
  obtain ⟨hin, -, hsurj⟩ := live_names hwf hty hcut hΓ
  rw [correctMLL_iff]
  constructor
  · rintro ⟨-, hne, h⟩
    refine ⟨?_, fun ϕ => ?_⟩
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨B, hB, -⟩ := hin v hv
      rintro rfl
      simp at hB
    · obtain ⟨hf, hc⟩ := h _ (switchingOf_length ϕ)
      exact ⟨(not_hasCycle_iff hwf hty hcut hΓ ϕ).mp
          ((SwitchingGraph.forest_eq_true_iff).mp hf).2,
        (connected_iff_spans hwf hty hcut hΓ ϕ).mp hc⟩
  · rintro ⟨hne, h⟩
    refine ⟨hwf, ?_, fun c hc => ?_⟩
    · obtain ⟨A, Γ', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨v, hv, -⟩ := hsurj (0, []) A ⟨A, rfl, by cases A <;> rfl⟩
      exact List.ne_nil_of_mem hv
    · obtain ⟨ϕ, rfl⟩ := exists_switchingOf hwf hcut hty hc
      exact ⟨(SwitchingGraph.forest_eq_true_iff).mpr ⟨switching_edgesScoped hwf _,
          (not_hasCycle_iff hwf hty hcut hΓ ϕ).mpr (h ϕ).1⟩,
        (connected_iff_spans hwf hty hcut hΓ ϕ).mpr (h ϕ).2⟩

end ProofStructure

/-! ## The structure of a linking -/

namespace ProofLikeStructure

variable {Γ : List Formula} {L : Links}

/-- **The axioms' names in the structure of a linking are the linking.** -/
theorem axiomLinking_structureOf (hL : IsLinking Γ L) : (structureOf Γ L).axiomLinking = L := by
  unfold ProofStructure.axiomLinking
  rw [show (structureOf Γ L).axioms = L.map (axiomOf Γ) from rfl, List.map_map]
  refine Eq.trans (List.map_congr_left (g := id) fun f hf => ?_) (List.map_id L)
  have hax : axiomOf Γ f ∈ (structureOf Γ L).axioms := List.mem_map_of_mem hf
  have hat : ∀ v, v = (axiomOf Γ f).1 ∨ v = (axiomOf Γ f).2 →
      (structureOf Γ L).IsAtom v = true := fun v hv => by
    unfold ProofStructure.IsAtom
    rw [List.any_eq_true]
    exact ⟨axiomOf Γ f, hax, by rcases hv with rfl | rfl <;> simp⟩
  obtain ⟨h₁, h₂⟩ := mem_leafVertices hL hf
  exact Prod.ext (nameOf_leaf hL h₁ (hat _ (.inl rfl))) (nameOf_leaf hL h₂ (hat _ (.inr rfl)))

end ProofLikeStructure

/-! ## The transfers -/

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n} (hwf : p.WellFormed = true) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) (hcut : p.cuts = []) {Γ : List Formula}
  (hΓ : p.conclusions.map label = Γ)

include hwf hty hcut hΓ in
/-- **`CorrectMLL` transfers to the structure of the linking**: an eligible structure is
`CorrectMLL` exactly when `structureOf Γ (p.linkingOf label)` is. Both are read on one named graph
for each switching of `⊢ Γ`, up to the orientation of the axioms' pairs. -/
theorem correctMLL_eq :
    p.CorrectMLL = (structureOf Γ (p.linkingOf label)).CorrectMLL := by
  have hL := isLinking_linkingOf hwf hty hcut hΓ
  have hd := joinsDual_linkingOf hwf hty hcut hΓ
  have hr := reorient_linkingOf (p := p) label
  rw [Bool.eq_iff_iff, correctMLL_iff_named hwf hty hcut hΓ,
    correctMLL_iff_named (wellFormed hL) (wellTyped hL rfl hd) cuts_eq (conclusions_label rfl),
    axiomLinking_structureOf hL]
  refine and_congr Iff.rfl (forall_congr' fun ϕ => and_congr ?_ ?_)
  · exact multiForest_iff_of_reorient hr
  · exact spans_iff_of_reorient hr

include hwf hty hcut hΓ in
/-- **`CorrectMIX` transfers to the structure of the linking, through the names**: the equality of
#328's `correctMIX_eq`, proved on the named graphs instead of #319's located tests. -/
theorem correctMIX_eq_of_names :
    p.CorrectMIX = (structureOf Γ (p.linkingOf label)).CorrectMIX := by
  have hL := isLinking_linkingOf hwf hty hcut hΓ
  have hd := joinsDual_linkingOf hwf hty hcut hΓ
  have hr := reorient_linkingOf (p := p) label
  rw [Bool.eq_iff_iff, correctMIX_iff_multiAcyclic hwf hty hcut hΓ,
    correctMIX_iff_multiAcyclic (wellFormed hL) (wellTyped hL rfl hd) cuts_eq (conclusions_label rfl),
    axiomLinking_structureOf hL]
  exact forall_congr' fun ϕ => multiForest_iff_of_reorient hr

/-! ## Derivations -/

include hwf hty hcut hΓ in
/-- **An eligible `CorrectMLL` structure's derivations have no MIX**: every derivation whose
linking is the structure's, up to orientation and order, is MIX-free (#329's
`Derivation.mixFree_of_correctMLL`, transferred by `correctMLL_eq`). -/
theorem mixFree_of_correctMLL (hc : p.CorrectMLL = true) (d : Derivation Γ)
    (hdL : LinkEquiv d.linking (p.linkingOf label)) : d.MixFree :=
  d.mixFree_of_correctMLL (by rwa [← correctMLL_eq hwf hty hcut hΓ]) hdL

include hwf hty hcut hΓ in
/-- **MLL sequentialisation of eligible structures**: an eligible structure with nonempty
conclusions `Γ` is `CorrectMLL` exactly when its linking is that of a MIX-free cut-free
derivation of `⊢ Γ`, up to the orientation and the order of its pairs (#329's
`correctMLL_iff_mixFree_derivable`, transferred by `correctMLL_eq`). -/
theorem correctMLL_iff_mixFree_derivable (hne : Γ ≠ []) :
    p.CorrectMLL = true ↔ ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking (p.linkingOf label) := by
  rw [correctMLL_eq hwf hty hcut hΓ]
  exact MLL.correctMLL_iff_mixFree_derivable hne (isLinking_linkingOf hwf hty hcut hΓ)
    (joinsDual_linkingOf hwf hty hcut hΓ)

include hwf hty hcut hΓ in
/-- **MLL+MIX sequentialisation of eligible structures, through the names**: #328's
`correctMIX_iff_derivable` with `correctMIX_eq_of_names` in place of #319's located tests, so
with no stable vehicle. -/
theorem correctMIX_iff_derivable_of_names (hne : Γ ≠ []) :
    p.CorrectMIX = true ↔ ∃ d : Derivation Γ, LinkEquiv d.linking (p.linkingOf label) := by
  have hL := isLinking_linkingOf hwf hty hcut hΓ
  have hd := joinsDual_linkingOf hwf hty hcut hΓ
  rw [correctMIX_eq_of_names hwf hty hcut hΓ]
  exact ⟨MLL.exists_derivation_of_correctMIX hne hL hd, fun ⟨d, hdL⟩ => d.correctMIX_of_linkEquiv hL hd hdL⟩

end ProofStructure

end TranscendentalSyntax.MLL
