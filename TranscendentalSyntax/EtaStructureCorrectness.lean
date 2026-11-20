import TranscendentalSyntax.EtaStructure
import TranscendentalSyntax.SwitchingGraphWalks

/-!
# The η-expanded proof-structure is a proof-net, independently of the semantics

The theorem #311's review (section 1) asked for in #58's C3 programme: #311's `etaStructure A`,
the η-expanded proof-structure of `⊢ A, A^⊥`, is correct for MLL, so also for MLL+MIX, for every
formula `A`. A reconstruction (#58's evidence label 6): the structures are ES2022 Def 4.1's, and
correctness is the library's Danos–Regnier criterion on the switching graphs of Def 4.23, with
each par link reduced to the edge to its chosen premise (`ProofStructure.CorrectMLL`, every
switching graph a tree; `ProofStructure.CorrectMIX`, every one a forest). ES2022 Thms 4.25 and
4.26, which identify these with certifiability (Def 4.24), are cited by ES2022 and not proved in the
library; nothing here uses them.

**The correctness proof is independent of the semantics.** It is graph theory on the switching
graphs of `etaStructure A`: no constellation, execution, behaviour, orthogonality or basis is used,
nor #240's orthogonality characterisation of `CorrectMIX`. The semantics enters only in the
corollary, through #311's `EtaStructure.stableVehicle_mem`.

**Proved, for every formula `A` and every switching.**
- **Connected** (`EtaStructure.switching_connected`): by induction on the subformulas, every
  position of a subformula's two copies, in `A` and in `A^⊥`, reaches the subformula's root in `A`
  (`EtaStructure.reach_root`). An atom's two copies are joined by its axiom. At a compound node one
  side has a tensor, which joins its premises' components, and the other a par, which joins its
  conclusion to one of them (`EtaStructure.reach_step`); each premise's two copies are already
  joined.
- **One edge fewer than vertices** (`EtaStructure.switching_edges_length`): with `ℓ` leaves, `A`
  has `2ℓ − 1` positions and `ℓ − 1` links, so the structure has `ℓ` axioms and `ℓ − 1` tensors
  and as many pars (`EtaStructure.tensors_length`, each tensor of one side a par of the other), and
  a switching graph has `ℓ + 2(ℓ − 1) + (ℓ − 1) = 2(2ℓ − 1) − 1` edges.
- So every switching graph is a forest (`EtaStructure.switching_forest`, by
  `SwitchingGraph.forest_of_edges_length`), and `etaStructure A` is `CorrectMLL`
  (`EtaStructure.correctMLL`) and `CorrectMIX` (`EtaStructure.correctMIX`, through
  `ProofStructure.correctMIX_of_correctMLL`, which holds for every structure).
- **The combined corollary** (`EtaStructure.proofNet_mem`): `etaStructure A` is well formed, well
  typed with the conclusions `A` and `A^⊥`, `CorrectMLL` and `CorrectMIX`, and its stable vehicle
  lies in `⟦⊢ A, A^⊥⟧` over any located basis of the linear base that realises every atomic axiom.
  One typed proof-net, its correctness checked independently of the model, that the model
  accepts.

**Scope.** The correctness half is about the library's structures and switching graphs, for this
one presentation of the η-expansion (#311's numbering and order of links). The corollary's
membership half is #311's, with its scope: #292's linear base (counting classes), at the stable
sites, on the library's ray-injective reconstruction, which ES2022 Def 2.16 does not ask for, under
#302's basis axioms and conditional on every atomic axiom. Atom matching is the typing layer's
(#58's decision): the semantics does not check it (#304).

**Not claimed.** That `etaStructure A` is Figure 24's translation of a sequent proof; ES2022
Thms 4.25, 4.26 or 6.7; that the model accepts only correct structures (#310 gives one wrong-link
rejection, not a converse); cut.
-/

namespace TranscendentalSyntax.MLL

variable {n : Nat}

/-! ## Edges of a switching graph -/

namespace SwitchingGraph

variable {g : SwitchingGraph n}

/-- **The two ends of an edge reach each other.** -/
theorem Reach.of_mem {e : Edge n} (h : e ∈ g.edges) : g.Reach e.1 e.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact Reach.single (g := g) (⟨i, hi⟩, false)

end SwitchingGraph

namespace ProofStructure

variable {p : ProofStructure n}

/-- **Each axiom is an edge of every switching graph.** -/
theorem axiom_mem_switching {e : Edge n} (he : e ∈ p.axioms) (c : List Bool) :
    e ∈ (p.switching c).edges := by
  simp [switching, he]

/-- **A tensor link gives both its edges to every switching graph.** -/
theorem tensor_mem_switching {l : BinaryLink n} (hl : l ∈ p.tensors) (c : List Bool) :
    (l.principal, l.left) ∈ (p.switching c).edges ∧
      (l.principal, l.right) ∈ (p.switching c).edges := by
  constructor <;>
    simp only [switching, List.mem_append, List.mem_flatMap] <;>
    exact .inl (.inl (.inr ⟨l, hl, by simp⟩))

/-- **A par link gives one of its edges to a switching graph**, its chosen premise's. -/
theorem par_mem_switching {l : BinaryLink n} (hl : l ∈ p.pars) {c : List Bool}
    (hc : c.length = p.pars.length) :
    (l.principal, l.left) ∈ (p.switching c).edges ∨
      (l.principal, l.right) ∈ (p.switching c).edges := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have hz : (p.pars[i], c[i]'(hc ▸ hi)) ∈ p.pars.zip c := by
    have := List.getElem_mem (l := p.pars.zip c) (n := i) (by simp [hc, hi])
    rwa [List.getElem_zip] at this
  cases hb : c[i]'(hc ▸ hi)
  · refine .inl ?_
    simp only [switching, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨_, hz, by simp [hb]⟩)
  · refine .inr ?_
    simp only [switching, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨_, hz, by simp [hb]⟩)

/-- **MLL correctness implies MLL+MIX correctness**: a tree is a forest. -/
theorem correctMIX_of_correctMLL (h : p.CorrectMLL = true) : p.CorrectMIX = true := by
  obtain ⟨hwf, -, hc⟩ := correctMLL_iff.mp h
  exact correctMIX_iff.mpr ⟨hwf, fun c hcl =>
    ((p.switching c).forest_eq_true_iff.mp (hc c hcl).1).2⟩

end ProofStructure

namespace EtaStructure

/-! ## Counting the links -/

/-- A side has one link fewer than leaves. -/
theorem links_length (s : Nat) (f : Bool) : ∀ (B : Formula) (o : Nat),
    (links s f B o).length + 1 = (leaves B o).length
  | .atom _, _ | .negAtom _, _ => rfl
  | .tensor a b, o | .par a b, o => by
      have ha := links_length s f a o
      have hb := links_length s f b (o + a.size)
      simp only [links, leaves, List.length_append, List.length_map, List.length_singleton]
      omega

/-- A formula has one position fewer than twice its leaves. -/
theorem size_leaves : ∀ (B : Formula) (o : Nat), B.size + 1 = 2 * (leaves B o).length
  | .atom _, _ | .negAtom _, _ => rfl
  | .tensor a b, o | .par a b, o => by
      have ha := size_leaves a o
      have hb := size_leaves b (o + a.size)
      simp only [leaves, Formula.size, List.length_append, List.length_map]
      omega

/-- **Each tensor of one side is a par of the other**: the two sides' links of `B` have as many
tensors on one side as pars on the other. -/
theorem tensors_pars (s s' : Nat) (f : Bool) : ∀ (B : Formula) (o o' : Nat),
    ((links s f B o).filter (·.1)).length =
      ((links s' (!f) B o').filter fun l => !l.1).length
  | .atom _, _, _ | .negAtom _, _, _ => rfl
  | .tensor a b, o, o' | .par a b, o, o' => by
      have ha := tensors_pars s s' f a o o'
      have hb := tensors_pars s s' f b (o + a.size) (o' + a.size)
      simp only [links, List.filter_append, List.length_append, node, Bool.not_not] at ha hb ⊢
      cases f <;> simp [ha, hb]

/-- A list splits into the entries a test keeps and those it drops. -/
theorem length_filter_add {α : Type} (q : α → Bool) : ∀ L : List α,
    (L.filter q).length + (L.filter fun x => !q x).length = L.length
  | [] => rfl
  | x :: L => by
      have := length_filter_add q L
      cases h : q x <;> simp [h] <;> omega

/-- A list of pairs of each entry's two edges has two edges per entry. -/
theorem length_flatMap_pair {β : Type} (x y : β → Edge n) : ∀ L : List β,
    (L.flatMap fun l => [(x l), (y l)]).length = 2 * L.length
  | [] => rfl
  | l :: L => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        length_flatMap_pair x y L]
      omega

variable {A : Formula}

/-- **The structure has as many tensors as pars**, one fewer than its leaves. -/
theorem tensors_length : (etaStructure A).tensors.length + 1 = (leaves A 0).length ∧
    (etaStructure A).pars.length + 1 = (leaves A 0).length := by
  have h₁ := tensors_pars 0 A.size false A 0 0
  have h₂ := tensors_pars A.size 0 true A 0 0
  have h₃ := length_filter_add (fun l : Bool × Nat × Nat × Nat => l.1) (links 0 false A 0)
  have h₄ := links_length 0 false A 0
  simp only [Bool.not_false, Bool.not_true] at h₁ h₂
  rw [tensors_eq, pars_eq]
  simp only [allLinks, List.filter_append, List.map_append, List.length_append, List.length_map]
  omega

/-- **Each switching graph has one edge fewer than vertices.** -/
theorem switching_edges_length {c : List Bool} (hc : c.length = (etaStructure A).pars.length) :
    ((etaStructure A).switching c).edges.length + 1 = 2 * A.size := by
  have ht := tensors_length (A := A)
  have hs := size_leaves A 0
  simp only [ProofStructure.switching, List.length_append, length_flatMap_pair, List.length_map,
    List.length_zip, hc, Nat.min_self]
  have hax : (etaStructure A).axioms.length = (leaves A 0).length := List.length_map _
  have hcut : (etaStructure A).cuts.length = 0 := rfl
  omega

/-! ## Connectivity -/

theorem pos_congr {x y : Nat} (h : x = y) : pos A x = pos A y := h ▸ rfl

/-- A tensor of either side reaches its premises in every switching graph. -/
theorem reach_tensor (c : List Bool) {l : Bool × Nat × Nat × Nat} (hl : l ∈ allLinks A)
    (ht : l.1 = true) :
    ((etaStructure A).switching c).Reach (pos A l.2.1) (pos A l.2.2.1) ∧
      ((etaStructure A).switching c).Reach (pos A l.2.1) (pos A l.2.2.2) := by
  have hm : toLink A l ∈ (etaStructure A).tensors := by
    rw [tensors_eq]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, ht⟩)
  have h := ProofStructure.tensor_mem_switching hm c
  exact ⟨SwitchingGraph.Reach.of_mem h.1, SwitchingGraph.Reach.of_mem h.2⟩

/-- A par of either side reaches one of its premises in each switching graph. -/
theorem reach_par {c : List Bool} (hc : c.length = (etaStructure A).pars.length)
    {l : Bool × Nat × Nat × Nat} (hl : l ∈ allLinks A) (ht : l.1 = false) :
    ((etaStructure A).switching c).Reach (pos A l.2.1) (pos A l.2.2.1) ∨
      ((etaStructure A).switching c).Reach (pos A l.2.1) (pos A l.2.2.2) := by
  have hm : toLink A l ∈ (etaStructure A).pars := by
    rw [pars_eq]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, by simp [ht]⟩)
  rcases ProofStructure.par_mem_switching hm hc with h | h
  · exact .inl (SwitchingGraph.Reach.of_mem h)
  · exact .inr (SwitchingGraph.Reach.of_mem h)

/-- Joining two components through a compound node and its dual. -/
theorem reach_join {g : SwitchingGraph n} {ra ra' rb rb' R R' : Fin n}
    (ha : g.Reach ra' ra) (hb : g.Reach rb' rb)
    (h : (g.Reach R ra ∧ g.Reach R rb ∧ (g.Reach R' ra' ∨ g.Reach R' rb')) ∨
      (g.Reach R' ra' ∧ g.Reach R' rb' ∧ (g.Reach R ra ∨ g.Reach R rb))) :
    g.Reach ra R ∧ g.Reach rb R ∧ g.Reach R' R := by
  rcases h with ⟨h₁, h₂, h₃ | h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact ⟨h₁.symm, h₂.symm, h₃.trans (ha.trans h₁.symm)⟩
  · exact ⟨h₁.symm, h₂.symm, h₃.trans (hb.trans h₂.symm)⟩
  · have hab : g.Reach ra rb := ha.symm.trans (h₁.symm.trans (h₂.trans hb))
    rcases h₃ with h₃ | h₃
    · exact ⟨h₃.symm, hab.symm.trans h₃.symm, h₁.trans (ha.trans h₃.symm)⟩
    · exact ⟨hab.trans h₃.symm, h₃.symm, h₂.trans (hb.trans h₃.symm)⟩

/-- **A compound node joins its premises' components**, with the dual node on the other side:
everything in either copy of `a ∘ b` reaches its root once everything in the copies of `a` and
of `b` reaches theirs. -/
theorem reach_step {c : List Bool} (hc : c.length = (etaStructure A).pars.length)
    {a b : Formula} {o : Nat} (t : Bool) (hl : node 0 t a b o ∈ allLinks A)
    (hr : node A.size (!t) a b o ∈ allLinks A)
    (ha : ∀ k < a.size,
      ((etaStructure A).switching c).Reach (pos A (o + k)) (pos A (o + a.size - 1)) ∧
        ((etaStructure A).switching c).Reach (pos A (A.size + (o + k)))
          (pos A (o + a.size - 1)))
    (hb : ∀ k < b.size,
      ((etaStructure A).switching c).Reach (pos A (o + a.size + k))
          (pos A (o + a.size + b.size - 1)) ∧
        ((etaStructure A).switching c).Reach (pos A (A.size + (o + a.size + k)))
          (pos A (o + a.size + b.size - 1))) :
    ∀ k < a.size + b.size + 1,
      ((etaStructure A).switching c).Reach (pos A (o + k))
          (pos A (o + (a.size + b.size + 1) - 1)) ∧
        ((etaStructure A).switching c).Reach (pos A (A.size + (o + k)))
          (pos A (o + (a.size + b.size + 1) - 1)) := by
  have hsa := size_pos a
  have hsb := size_pos b
  have hra : ((etaStructure A).switching c).Reach (pos A (A.size + o + a.size - 1))
      (pos A (o + a.size - 1)) := by
    have := (ha (a.size - 1) (by omega)).2
    rwa [pos_congr (show A.size + (o + (a.size - 1)) = A.size + o + a.size - 1 by omega)] at this
  have hrb : ((etaStructure A).switching c).Reach (pos A (A.size + o + a.size + b.size - 1))
      (pos A (o + a.size + b.size - 1)) := by
    have := (hb (b.size - 1) (by omega)).2
    rwa [pos_congr (show A.size + (o + a.size + (b.size - 1)) =
      A.size + o + a.size + b.size - 1 by omega)] at this
  obtain ⟨hja, hjb, hjR⟩ := reach_join hra hrb (R := pos A (o + a.size + b.size))
    (R' := pos A (A.size + o + a.size + b.size)) (by
      cases t
      · have h₁ := reach_par hc hl rfl
        have h₂ := reach_tensor c hr rfl
        simp only [node, Nat.zero_add] at h₁ h₂
        exact .inr ⟨h₂.1, h₂.2, h₁⟩
      · have h₁ := reach_tensor c hl rfl
        have h₂ := reach_par hc hr rfl
        simp only [node, Nat.zero_add] at h₁ h₂
        exact .inl ⟨h₁.1, h₁.2, h₂⟩)
  intro k hk
  rw [pos_congr (show o + (a.size + b.size + 1) - 1 = o + a.size + b.size by omega)]
  by_cases h₁ : k < a.size
  · exact ⟨(ha k h₁).1.trans hja, (ha k h₁).2.trans hja⟩
  by_cases h₂ : k < a.size + b.size
  · have := hb (k - a.size) (by omega)
    rw [pos_congr (show o + a.size + (k - a.size) = o + k by omega),
      pos_congr (show A.size + (o + a.size + (k - a.size)) = A.size + (o + k) by omega)] at this
    exact ⟨this.1.trans hjb, this.2.trans hjb⟩
  · rw [pos_congr (show o + k = o + a.size + b.size by omega),
      pos_congr (show A.size + (o + k) = A.size + o + a.size + b.size by omega)]
    exact ⟨.refl _, hjR⟩

/-- **Every position of a subformula's two copies reaches the subformula's root in `A`**, in
every switching graph: by induction on the subformula, through its axioms and its links. -/
theorem reach_root {c : List Bool} (hc : c.length = (etaStructure A).pars.length) :
    ∀ (B : Formula) (o : Nat), o + B.size ≤ A.size →
      (∀ l ∈ links 0 false B o, l ∈ allLinks A) → (∀ l ∈ links A.size true B o, l ∈ allLinks A) →
      (∀ x ∈ leaves B o, ∃ y ∈ leaves A 0, y.1 = x.1) →
      ∀ k < B.size,
        ((etaStructure A).switching c).Reach (pos A (o + k)) (pos A (o + B.size - 1)) ∧
          ((etaStructure A).switching c).Reach (pos A (A.size + (o + k)))
            (pos A (o + B.size - 1))
  | .atom _, o, _, _, _, hX | .negAtom _, o, _, _, _, hX => by
      intro k hk
      simp only [Formula.size] at hk ⊢
      obtain ⟨y, hy, hyo⟩ := hX _ (List.mem_singleton_self _)
      have he := SwitchingGraph.Reach.of_mem (g := (etaStructure A).switching c)
        (ProofStructure.axiom_mem_switching (List.mem_map_of_mem (f := axiomOf A) hy) c)
      rw [show k = 0 by omega, Nat.add_zero, Nat.add_sub_cancel]
      refine ⟨.refl _, ?_⟩
      unfold axiomOf at he
      simp only at hyo
      rw [hyo] at he
      cases hb : y.2.2
      · simpa [hb] using he
      · simpa [hb] using he.symm
  | .tensor a b, o, hs, hL, hR, hX => by
      have hsa := size_pos a
      simp only [Formula.size] at hs
      exact reach_step hc true (hL _ (by simp [links])) (hR _ (by simp [links]))
        (reach_root hc a o (by omega)
          (fun l h => hL l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_left _ h)))
          (fun l h => hR l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_left _ h)))
          (fun x h => hX (under .left x) (List.mem_append_left _ (List.mem_map_of_mem h))))
        (reach_root hc b (o + a.size) (by omega)
          (fun l h => hL l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_right _ h)))
          (fun l h => hR l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_right _ h)))
          (fun x h => hX (under .right x) (List.mem_append_right _ (List.mem_map_of_mem h))))
  | .par a b, o, hs, hL, hR, hX => by
      have hsa := size_pos a
      simp only [Formula.size] at hs
      exact reach_step hc false (hL _ (by simp [links])) (hR _ (by simp [links]))
        (reach_root hc a o (by omega)
          (fun l h => hL l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_left _ h)))
          (fun l h => hR l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_left _ h)))
          (fun x h => hX (under .left x) (List.mem_append_left _ (List.mem_map_of_mem h))))
        (reach_root hc b (o + a.size) (by omega)
          (fun l h => hL l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_right _ h)))
          (fun l h => hR l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_right _ h)))
          (fun x h => hX (under .right x) (List.mem_append_right _ (List.mem_map_of_mem h))))

/-- **Every switching graph is connected.** -/
theorem switching_connected {c : List Bool} (hc : c.length = (etaStructure A).pars.length) :
    ((etaStructure A).switching c).connected = true := by
  rw [SwitchingGraph.connected_eq_true_iff (ProofStructure.switching_edgesScoped wellFormed c)]
  have h := reach_root hc A 0 (by omega) (fun l hl => List.mem_append_left _ hl)
    (fun l hl => List.mem_append_right _ hl) (fun x hx => ⟨x, hx, rfl⟩)
  simp only [Nat.zero_add] at h
  have hroot : ∀ v : Fin (2 * A.size),
      ((etaStructure A).switching c).Reach v (pos A (A.size - 1)) := by
    intro v
    by_cases hv : v.val < A.size
    · have := (h v.val hv).1
      rwa [pos_of_val] at this
    · have := (h (v.val - A.size) (by omega)).2
      rwa [show A.size + (v.val - A.size) = v.val by omega, pos_of_val] at this
  intro u _ v _
  exact (hroot u).trans (hroot v).symm

/-! ## Correctness -/

/-- **Every switching graph is a tree**: connected, with one edge fewer than vertices, so a
forest (`SwitchingGraph.forest_of_edges_length`). -/
theorem switching_forest {c : List Bool} (hc : c.length = (etaStructure A).pars.length) :
    ((etaStructure A).switching c).forest = true := by
  have hN := size_pos A
  have hv : ((etaStructure A).switching c).vertices.length = 2 * A.size - 1 + 1 := by
    show ((List.range (2 * A.size)).map (pos A)).length = _
    rw [List.length_map, List.length_range]
    omega
  have he := switching_edges_length hc
  exact SwitchingGraph.forest_of_edges_length (2 * A.size - 1) _ hv
    (ProofStructure.switching_edgesScoped wellFormed c)
    ((ProofStructure.wellFormed_iff _).mp wellFormed).1 (switching_connected hc) (by omega)

/-- **`etaStructure A` is correct for MLL** (the Danos–Regnier criterion): well formed, and every
switching graph is a tree. -/
theorem correctMLL : (etaStructure A).CorrectMLL = true :=
  ProofStructure.correctMLL_iff.mpr ⟨wellFormed,
    List.ne_nil_of_mem (mem_live (A := A) ⟨0, by have := size_pos A; omega⟩),
    fun _ hc => ⟨switching_forest hc, switching_connected hc⟩⟩

/-- **`etaStructure A` is correct for MLL+MIX**: every switching graph is a forest. -/
theorem correctMIX : (etaStructure A).CorrectMIX = true :=
  ProofStructure.correctMIX_of_correctMLL correctMLL

/-! ## A typed proof-net that the model accepts -/

/-- **The η-expanded proof-net of `⊢ A, A^⊥`, and its semantic membership**: `etaStructure A` is
well formed, well typed with the conclusions `A` and `A^⊥`, correct for MLL (so for MLL+MIX), all
proved without the semantics; and over a located basis of the linear base that realises every
atomic axiom, its stable vehicle lies in `⟦⊢ A, A^⊥⟧` (`stableVehicle_mem`). -/
theorem proofNet_mem (Ω : LocatedBasis linearBase)
    (h : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) (A : Formula) :
    (etaStructure A).WellFormed = true ∧ (etaStructure A).WellTyped (etaLabel A) = true ∧
      (etaStructure A).conclusions.map (etaLabel A) = [A, A.dual] ∧
      (etaStructure A).CorrectMLL = true ∧ (etaStructure A).CorrectMIX = true ∧
      ∃ V, (etaStructure A).stableVehicle? = some V ∧ (Ω.sequent [A, A.dual]).carrier V :=
  ⟨wellFormed, wellTyped, conclusions_label, correctMLL, correctMIX, stableVehicle_mem Ω h A⟩

end EtaStructure

end TranscendentalSyntax.MLL
