import TranscendentalSyntax.StellarCorrectness

/-!
# The MLL+MIX criterion on sets of entries

`StellarCorrectness` (#240) reads ES2022 Cor 4.32's first point and the MLL+MIX criterion
counting classes, and on sets of entries only one way: for one switching, finitely many entries
do not make `S^ϕ` acyclic, since a switched par can detach a sub-net with a cycle from every
conclusion (`StellarCorrectnessExamples.cor4_32_first_point_fails_on_sets`). Over **all**
switchings the converse holds: another switching reattaches the cycle to a conclusion. So a
well-formed, well-typed, cut-free structure is MLL+MIX-correct exactly when, for every switching,
its test beside its vehicle has finitely many entries
(`ProofStructure.correctMIX_iff_orthogonalFin`).

- **The reattaching switching.** Take a cycle of `S^c` and on it a vertex `x` whose label is
  largest. Below `x`, along `parent?` (`ProofStructure.OnChain`), the labels grow strictly
  (`ProofStructure.fsize_lt_of_parent?`), so no position strictly below `x` is on the cycle.
  The switching `ProofStructure.chainChoices` makes each par link with a premise on the chain
  below `x` keep that premise, and leaves the others as `c` has them. Only the edges of par links
  whose choice changes differ (`ProofStructure.switching_chainChoices_getElem?`), and each meets
  its link's conclusion, strictly below `x`: so the cycle is a cycle of the new switching graph
  too (`SwitchingGraph.dartCycle_of_agree`). Its two premises are never both on the chain
  (`ProofStructure.not_onChain_both`), so the chain below `x` is a path of the new switching
  graph down to a conclusion (`ProofStructure.reach_conclusion`).
- **A cycle joined to a conclusion gives infinitely many entries**
  (`ProofStructure.not_orthogonalFin_of_cycle_reach`). The cycle lifts to a closed walk of the
  dependency graph (#234), whose component holds the conclusion's star and so its root, a free
  ray; #238 then gives ever longer entries.
- **General facts:** a list of traversals moved to another graph whose edges agree on them
  (`DartChain.map_of`, `SwitchingGraph.dartCycle_of_agree`), and the vertices of a chain joined
  to its first one (`SwitchingGraph.reach_of_dartChain`).

Scope: ES2022 Cor 4.32's first point over all switchings, that is, the MLL+MIX criterion (Thm
4.25's condition, as `CorrectMIX` states it), read on sets of entries as ES2022 Def 2.27 writes the
execution, for well-formed, well-typed, cut-free structures; the ray-injective reconstruction,
with entries under `hMGU`. The typing is what orders the positions below a cycle: labels grow
strictly towards the conclusions. Structures with cuts are #135's T5.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Lists of traversals moved between graphs -/

section DartLists

variable {δ δ' ν : Type} {tl hd : δ → ν} {Back : δ → δ → Prop}
  {tl' hd' : δ' → ν} {Back' : δ' → δ' → Prop}

/-- **A chain keeps its shape along a map** that keeps the ends of its traversals and reflects
traversing back. -/
theorem DartChain.map_of (f : δ → δ') {ds : List δ} (h : DartChain tl hd Back ds)
    (hv : ∀ d ∈ ds, tl' (f d) = tl d ∧ hd' (f d) = hd d)
    (hb : ∀ d d', Back' (f d) (f d') → Back d d') :
    DartChain tl' hd' Back' (ds.map f) := by
  induction h with
  | nil => exact .nil
  | single d => exact .single (f d)
  | @cons d d' ds chain forward _ ih =>
      refine .cons ?_ (fun h => forward (hb d d' h))
        (ih fun e he => hv e (List.mem_cons_of_mem _ he))
      rw [(hv d' (List.mem_cons_of_mem _ List.mem_cons_self)).1, (hv d List.mem_cons_self).2]
      exact chain

end DartLists

namespace SwitchingGraph

/-- **A traversal moved to a graph with the same number of edges**, at the same place, in the
same direction. -/
def moveDart {g g' : SwitchingGraph n} (hlen : g.edges.length = g'.edges.length) (d : g.Dart) :
    g'.Dart :=
  (Fin.cast hlen d.1, d.2)

/-- Where the two graphs have one edge at the traversal's place, the moved traversal leaves and
reaches the same vertices. -/
theorem moveDart_ends {g g' : SwitchingGraph n} (hlen : g.edges.length = g'.edges.length)
    {d : g.Dart} (h : g'.edges[d.1.val]? = g.edges[d.1.val]?) :
    g'.tail (moveDart hlen d) = g.tail d ∧ g'.head (moveDart hlen d) = g.head d := by
  have he : g'.edges[(moveDart hlen d).1] = g.edges[d.1] := by
    have h' := h
    rw [List.getElem?_eq_getElem (hlen ▸ d.1.isLt), List.getElem?_eq_getElem d.1.isLt] at h'
    exact Option.some.inj h'
  unfold tail head
  simp only [moveDart] at he ⊢
  rw [he]
  exact ⟨rfl, rfl⟩

/-- Moved traversals traverse each other back only if the traversals did. -/
theorem backtracks_of_moveDart {g g' : SwitchingGraph n} (hlen : g.edges.length = g'.edges.length)
    {d d' : g.Dart} (h : g'.Backtracks (moveDart hlen d) (moveDart hlen d')) :
    g.Backtracks d d' := by
  simp only [Backtracks, reverse, moveDart, Prod.mk.injEq] at h ⊢
  obtain ⟨h₁, h₂⟩ := h
  have : d'.1 = d.1 := Fin.ext (by simpa using congrArg Fin.val h₁)
  exact Prod.ext this h₂

/-- **A cycle is a cycle of any graph whose edges agree with it on its traversals**: moved to a
graph with the same number of edges and the same edges at the places it traverses, it is a cycle
there, through the same vertices. -/
theorem dartCycle_of_agree {g g' : SwitchingGraph n} (hlen : g.edges.length = g'.edges.length)
    {cs : List g.Dart} (hc : DartCycle g.tail g.head g.Backtracks cs)
    (hag : ∀ d ∈ cs, g'.edges[d.1.val]? = g.edges[d.1.val]?) :
    DartCycle g'.tail g'.head g'.Backtracks (cs.map (moveDart hlen)) ∧
      (cs.map (moveDart hlen)).map g'.tail = cs.map g.tail := by
  obtain ⟨hne, hch, hcl, hf⟩ := hc
  have hv : ∀ d ∈ cs, g'.tail (moveDart hlen d) = g.tail d ∧ g'.head (moveDart hlen d) = g.head d :=
    fun d hd => moveDart_ends hlen (hag d hd)
  have hne' : cs.map (moveDart hlen) ≠ [] := by simpa using hne
  refine ⟨⟨hne', hch.map_of _ hv fun _ _ h => backtracks_of_moveDart hlen h, ?_, ?_⟩, ?_⟩
  · rw [List.getLast_map, List.head_map, (hv _ (List.getLast_mem hne)).2,
      (hv _ (List.head_mem hne)).1]
    exact hcl
  · rw [List.getLast_map, List.head_map]
    exact fun h => hf (backtracks_of_moveDart hlen h)
  · rw [List.map_map]
    exact List.map_congr_left fun d hd => (hv d hd).1

/-- **Every vertex a chain leaves is joined to the one it leaves first.** -/
theorem reach_of_dartChain {g : SwitchingGraph n} :
    ∀ {d : g.Dart} {ds : List g.Dart}, DartChain g.tail g.head g.Backtracks (d :: ds) →
      ∀ e ∈ d :: ds, g.Reach (g.tail d) (g.tail e)
  | d, [], _, e, he => by
      rw [List.mem_singleton.mp he]
      exact .refl _
  | d, d' :: ds, .cons chain _ rest, e, he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact .refl _
      · have h₁ := Reach.single d
        rw [← chain] at h₁
        exact h₁.trans (reach_of_dartChain rest e he)

end SwitchingGraph

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## Labels grow towards the conclusions -/

/-- The size of a formula: its atoms and connectives. -/
private def fsize : Formula → Nat
  | .atom _ => 1
  | .negAtom _ => 1
  | .tensor a b => fsize a + fsize b + 1
  | .par a b => fsize a + fsize b + 1

/-- **Under a typing, a position's parent has a larger label**: it is the tensor or the par of
the position's label and its sibling's. -/
private theorem fsize_lt_of_parent? {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {v w : Fin n} {b : Branch} (h : p.parent? v = some (w, b)) :
    fsize (label v) < fsize (label w) := by
  obtain ⟨l, hl, rfl, rfl⟩ := parent?_eq_some h
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
  obtain ⟨⟨⟨-, ht⟩, hp⟩, -⟩ := hty
  rcases List.mem_append.mp hl with hl | hl
  · rw [ht l hl]
    cases b <;> simp only [fsize, BinaryLink.premise] <;> omega
  · rw [hp l hl]
    cases b <;> simp only [fsize, BinaryLink.premise] <;> omega

/-- `v` lies **on the chain below `x`**: it is `x`, or some steps below `x` along `parent?`. -/
def OnChain (p : ProofStructure n) (x v : Fin n) : Prop :=
  ∃ k, p.parentIter k x = some v

theorem OnChain.refl (x : Fin n) : p.OnChain x x := ⟨0, rfl⟩

/-- One step further down the chain. -/
theorem OnChain.step {x v w : Fin n} {b : Branch} (h : p.OnChain x v)
    (hp : p.parent? v = some (w, b)) : p.OnChain x w := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  rw [parentIter_succ', hk]
  simp [hp]

/-- **The chain below `x` is a line**: of two positions on it, one is on the chain below the
other. -/
theorem OnChain.total {x a b : Fin n} (ha : p.OnChain x a) (hb : p.OnChain x b) :
    p.OnChain a b ∨ p.OnChain b a := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  rcases Nat.le_total i j with hij | hji
  · refine .inl ⟨j - i, ?_⟩
    have h := parentIter_add p i (j - i) x
    rw [Nat.add_sub_cancel' hij, hi, hj] at h
    exact h.symm
  · refine .inr ⟨i - j, ?_⟩
    have h := parentIter_add p j (i - j) x
    rw [Nat.add_sub_cancel' hji, hj, hi] at h
    exact h.symm

/-- **Under a typing, labels do not shrink down the chain.** -/
private theorem fsize_le_of_onChain {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {x v : Fin n} (h : p.OnChain x v) : fsize (label x) ≤ fsize (label v) := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing v with
  | zero =>
      have : x = v := Option.some.inj hk
      subst this
      exact Nat.le_refl _
  | succ k ih =>
      rw [parentIter_succ'] at hk
      cases hu : p.parentIter k x with
      | none => simp [hu] at hk
      | some u =>
          rw [hu, Option.bind_some] at hk
          cases hpu : p.parent? u with
          | none => simp [hpu] at hk
          | some wb =>
              obtain ⟨w, b⟩ := wb
              have hw : w = v := by simpa [hpu] using hk
              subst hw
              exact Nat.le_trans (ih hu) (Nat.le_of_lt (fsize_lt_of_parent? hty hpu))

/-- **The two premises of a link are never both on one chain**: the chain would pass the
link's conclusion and come back up to the other premise, whose label is smaller. -/
theorem not_onChain_both (hwf : p.WellFormed = true) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars)
    {x : Fin n} (hL : p.OnChain x l.left) (hR : p.OnChain x l.right) : False := by
  have pL := parent?_premise hwf hl .left
  have pR := parent?_premise hwf hl .right
  simp only [BinaryLink.premise] at pL pR
  have hne : l.left ≠ l.right := by
    intro h
    rw [h, pR] at pL
    cases pL
  -- one premise is on the chain below the other, one step down from which is the conclusion
  have key : ∀ {a a' : Fin n} {b b' : Branch}, a ≠ a' → p.parent? a = some (l.principal, b) →
      p.parent? a' = some (l.principal, b') → ¬ p.OnChain a a' := by
    intro a a' b b' hne' pa pa' ⟨k, hk⟩
    cases k with
    | zero => exact hne' (Option.some.inj hk)
    | succ k =>
        rw [parentIter_succ_of_parent? pa] at hk
        have h₁ := fsize_le_of_onChain hty ⟨k, hk⟩
        have h₂ := fsize_lt_of_parent? (label := label) hty pa'
        omega
  rcases hL.total hR with h | h
  · exact key hne pL pR h
  · exact key (Ne.symm hne) pR pL h

/-! ## The switching that keeps the chain below a vertex -/

open Classical in
/-- **The switching that keeps the chain below `x`**: each par link with a premise on the chain
below `x` keeps that premise, and every other par link keeps its premise in `c`. -/
noncomputable def chainChoices (p : ProofStructure n) (x : Fin n) (c : List Bool) : List Bool :=
  (p.pars.zip c).map fun lb =>
    if p.OnChain x lb.1.right then true else if p.OnChain x lb.1.left then false else lb.2

theorem length_chainChoices {x : Fin n} {c : List Bool} (hc : c.length = p.pars.length) :
    (p.chainChoices x c).length = p.pars.length := by
  simp [chainChoices, List.length_zip, hc]

open Classical in
theorem chainChoices_getElem {x : Fin n} {c : List Bool} {j : Nat}
    (hj : j < (p.chainChoices x c).length) :
    (p.chainChoices x c)[j] =
      if p.OnChain x (p.pars[j]'(by simp [chainChoices, List.length_zip] at hj; omega)).right
        then true
      else if p.OnChain x (p.pars[j]'(by simp [chainChoices, List.length_zip] at hj; omega)).left
        then false
      else c[j]'(by simp [chainChoices, List.length_zip] at hj; omega) := by
  simp only [chainChoices, List.getElem_map, List.getElem_zip]

/-- **The edges of the two switching graphs agree, except at par links whose choice changes**:
the conclusion of such a link has a premise on the chain below `x`. -/
theorem switching_chainChoices_getElem? (hcut : p.cuts = []) {x : Fin n} {c : List Bool}
    (hc : c.length = p.pars.length) (i : Nat) :
    (p.switching (p.chainChoices x c)).edges[i]? = (p.switching c).edges[i]? ∨
      ∃ l ∈ p.pars, (p.OnChain x l.left ∨ p.OnChain x l.right) ∧
        ∃ e, (p.switching c).edges[i]? = some e ∧ e.1 = l.principal := by
  classical
  rw [switching_edges, switching_edges, hcut, List.append_nil, List.append_nil,
    ← List.append_assoc, ← List.append_assoc]
  by_cases hi : i < (p.axioms ++
      p.tensors.flatMap fun l => [(l.principal, l.left), (l.principal, l.right)]).length
  · exact .inl (by rw [List.getElem?_append_left hi, List.getElem?_append_left hi])
  · have hi' := Nat.le_of_not_lt hi
    rw [List.getElem?_append_right hi', List.getElem?_append_right hi', List.getElem?_map,
      List.getElem?_map]
    generalize i - (p.axioms ++
      p.tensors.flatMap fun l => [(l.principal, l.left), (l.principal, l.right)]).length = j
    by_cases hj : j < p.pars.length
    · have hjc : j < (p.pars.zip c).length := by simp [List.length_zip, hc, hj]
      have hjc' : j < (p.pars.zip (p.chainChoices x c)).length := by
        simp [List.length_zip, length_chainChoices hc, hj]
      have hjx : j < (p.chainChoices x c).length := by rw [length_chainChoices hc]; exact hj
      rw [List.getElem?_eq_getElem hjc, List.getElem?_eq_getElem hjc', List.getElem_zip,
        List.getElem_zip, Option.map_some, Option.map_some, chainChoices_getElem hjx]
      by_cases hR : p.OnChain x p.pars[j].right
      · exact .inr ⟨p.pars[j], List.getElem_mem hj, .inr hR, _, rfl, rfl⟩
      · by_cases hL : p.OnChain x p.pars[j].left
        · exact .inr ⟨p.pars[j], List.getElem_mem hj, .inl hL, _, rfl, rfl⟩
        · left
          simp [hR, hL]
    · left
      have h₁ : (p.pars.zip c).length ≤ j := by simp [List.length_zip, hc]; omega
      have h₂ : (p.pars.zip (p.chainChoices x c)).length ≤ j := by
        simp [List.length_zip, length_chainChoices hc]; omega
      rw [List.getElem?_eq_none h₁, List.getElem?_eq_none h₂]

/-- **The new switching graph has the edge from each position on the chain below `x` to its
parent**: a tensor link has both premise edges, and a par link on the chain keeps the chain's
premise. -/
theorem reach_parent (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {x : Fin n} {c : List Bool}
    (hc : c.length = p.pars.length) {v w : Fin n} {b : Branch} (hv : p.OnChain x v)
    (hp : p.parent? v = some (w, b)) : (p.switching (p.chainChoices x c)).Reach v w := by
  classical
  obtain ⟨l, hl, rfl, rfl⟩ := parent?_eq_some hp
  have hmem : (l.principal, l.premise b) ∈ (p.switching (p.chainChoices x c)).edges := by
    rw [switching_edges, hcut, List.append_nil]
    rcases List.mem_append.mp hl with ht | hpar
    · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, ht, ?_⟩))
      cases b <;> simp [BinaryLink.premise]
    · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ?_))
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpar
      have hjx : j < (p.chainChoices x c).length := by rw [length_chainChoices hc]; exact hj
      have hjz : j < (p.pars.zip (p.chainChoices x c)).length := by
        simp [List.length_zip, length_chainChoices hc, hj]
      refine ⟨(p.pars.zip (p.chainChoices x c))[j], List.getElem_mem hjz, ?_⟩
      rw [List.getElem_zip]
      simp only [BinaryLink.chosen, chainChoices_getElem hjx]
      cases b with
      | right =>
          have hv' : p.OnChain x p.pars[j].right := hv
          simp [BinaryLink.premise, hv']
      | left =>
          have hv' : p.OnChain x p.pars[j].left := hv
          have hnR : ¬ p.OnChain x p.pars[j].right := fun hR =>
            not_onChain_both hwf hty hl hv' hR
          simp [BinaryLink.premise, hnR, hv']
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  have h := SwitchingGraph.Reach.single (g := p.switching (p.chainChoices x c)) (⟨i, hi⟩, true)
  simp only [SwitchingGraph.tail, SwitchingGraph.head, Fin.getElem_fin, he] at h
  exact h

/-- A position's parent is live. -/
theorem live_of_parent? (hwf : p.WellFormed = true) {v w : Fin n} {b : Branch}
    (hp : p.parent? v = some (w, b)) : w ∈ p.live := by
  obtain ⟨l, hl, rfl, -⟩ := parent?_eq_some hp
  exact (((wellFormed_iff p).mp hwf).2.2.1 l hl).1

private theorem le_sum_of_mem : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ xs.sum
  | [], _, h => absurd h List.not_mem_nil
  | y :: ys, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp only [List.sum_cons]
        omega
      · have := le_sum_of_mem h
        simp only [List.sum_cons]
        omega

/-- **Down the chain below `x`, the new switching graph reaches a conclusion**: the labels grow
at each step, so the chain stops, at a live position with no parent, which in a cut-free
structure is a conclusion. -/
theorem reach_conclusion (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {x : Fin n} {c : List Bool}
    (hc : c.length = p.pars.length) {v : Fin n} (hv : p.OnChain x v) (hlive : v ∈ p.live) :
    ∃ r ∈ p.conclusions, (p.switching (p.chainChoices x c)).Reach v r := by
  let M := ((List.finRange n).map fun u => fsize (label u)).sum
  have hM : ∀ u : Fin n, fsize (label u) ≤ M := fun u =>
    le_sum_of_mem (List.mem_map_of_mem (List.mem_finRange u))
  suffices h : ∀ (m : Nat) (v : Fin n), p.OnChain x v → v ∈ p.live →
      M - fsize (label v) ≤ m → ∃ r ∈ p.conclusions, (p.switching (p.chainChoices x c)).Reach v r
    from h _ v hv hlive (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
      intro v hv hlive hm
      cases hp : p.parent? v with
      | none => exact ⟨v, mem_conclusions_of_root hcut hlive hp, .refl v⟩
      | some wb =>
          obtain ⟨w, b⟩ := wb
          have h₁ := fsize_lt_of_parent? hty hp
          have h₂ := hM w
          omega
  | succ m ih =>
      intro v hv hlive hm
      cases hp : p.parent? v with
      | none => exact ⟨v, mem_conclusions_of_root hcut hlive hp, .refl v⟩
      | some wb =>
          obtain ⟨w, b⟩ := wb
          have h₁ := fsize_lt_of_parent? hty hp
          have h₂ := hM w
          obtain ⟨r, hr, hreach⟩ := ih w (hv.step hp) (live_of_parent? hwf hp) (by omega)
          exact ⟨r, hr, (reach_parent hwf hcut hty hc hv hp).trans hreach⟩

/-! ## A cycle joined to a conclusion -/

private theorem carries_of_eq' {Φ : RawConstellation signature} {i j : Nat} (h : i = j)
    {κ : RayKey n} (r : IndexedRay Φ i) (hr : r.value = p.keyRay κ) : p.Carries Φ j κ := by
  subst h
  exact ⟨r, hr⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A cycle of `S^ϕ` joined to a conclusion gives infinitely many entries**: the cycle lifts
to a closed walk of the dependency graph of the test beside its vehicle (#234), and the
component of that walk holds the conclusion's star (#234's `union_reach_linkReach` and
`union_linkReach_intro`), whose root is a free ray. #238 then gives ever longer entries. -/
theorem not_orthogonalFin_of_cycle_reach (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {choices : List Bool} {R V : RawConstellation signature} (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {cs : List (p.switching choices).Dart}
    (hcyc : DartCycle (p.switching choices).tail (p.switching choices).head
      (p.switching choices).Backtracks cs)
    {x r : Fin n} (hx : x ∈ cs.map (p.switching choices).tail) (hr : r ∈ p.conclusions)
    (hreach : (p.switching choices).Reach x r) : ¬ OrthogonalFin hMGU selectCT R V := by
  obtain ⟨-, atoms, hatoms, hRL⟩ := test?_stars hR
  have hRL' : R = RawConstellation.ofList (testStars p choices atoms) := hRL
  subst hRL'
  obtain ⟨N, hN, hup, hlink⟩ := union_conditions hwf hcut hR hV
  obtain ⟨hne, hch, hcl, -⟩ := hcyc
  -- the cycle as a walk, from its first traversal `d`
  obtain ⟨d, ds, rfl⟩ : ∃ d ds, cs = d :: ds := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hw := SwitchingGraph.walk_of_chain hch
  obtain ⟨t, l', hwalk, ht, hl'⟩ := exists_dependencyWalk_of_walk hwf hcut hR hV hw
  have hdlive : (p.switching choices).tail d ∈ p.live :=
    SwitchingGraph.tail_mem_of_edgesScoped (switching_edgesScoped hwf choices) d
  have hc₁ := union_carries_incKey hwf hcut hR hV (carries_of_eq' t.tail_eq.symm _ ht)
  have hc₂ := union_carries_incKey hwf hcut hR hV (carries_of_eq' l'.head_eq.symm _ hl')
  rw [SwitchingGraph.tail_reverse] at hc₂
  simp only [List.head_cons] at hcl
  rw [hcl] at hc₂
  obtain ⟨r₁, hr₁⟩ := hc₁
  obtain ⟨r₂, hr₂⟩ := hc₂
  have hclosed : l'.head = t.tail :=
    (union_key_unique hwf hcut hR hV (κ := .c true _) hdlive r₂ r₁ hr₂ hr₁).1
  -- the start of the walk reaches `x`, on the cycle, and so the conclusion `r`
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have hreach' := (SwitchingGraph.reach_of_dartChain hch e he).trans hreach
  have hrlive : r ∈ p.live := (List.mem_filter.mp hr).1
  obtain ⟨k₀, hk₀⟩ := union_carries_of_keyInUse hwf hcut hR hV (κ := .c true r) hrlive
  have hlr₁ := union_reach_linkReach hwf hcut hR hV hreach' hdlive ⟨r₁, hr₁⟩ hk₀
  -- the conclusion's star carries `−c.p_r(g·X)`, next to the star of `+c.p_r(g·X)`
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  let kc := conclusionIndex p choices atoms i
  have hkc : p.Carries (testUnion p choices atoms V) kc (.c false p.conclusions[i]) :=
    ⟨⟨2, (conclusionTestStar p.conclusions[i]).2, union_conclusion hcut hi, ⟨0, by decide⟩⟩, rfl⟩
  have hlr₂ := union_linkReach_intro hwf hcut hR hV (κ := .c false p.conclusions[i]) hrlive hkc hk₀
  have hlink' : (testUnion p choices atoms V).LinkReach selectCT t.tail kc :=
    RawConstellation.LinkReach.trans hlr₁ (RawConstellation.LinkReach.symm hlr₂)
  have hkcs : (testUnion p choices atoms V kc).isSome := by
    rw [union_conclusion hcut hi]
    rfl
  refine RawConstellation.not_finiteEntries_of_closedWalk hMGU hN hup hlink hwalk hclosed
    ⟨kc, RawConstellation.mem_component.mpr ⟨hN kc hkcs, hkcs, hlink'⟩, rootRay hcut hi, ?_⟩
  rw [rootRay_value]
  exact PlainTerm.not_hasSelectedColour (plainTerm_located _ plainTerm_X)

/-! ## The criterion -/

/-- **Finitely many entries for every switching make a structure MLL+MIX-correct**: if some
switching graph had a cycle, the switching that keeps the chain below the cycle's vertex of
largest label would keep the cycle and join it to a conclusion, so its test beside its vehicle
would have infinitely many entries. -/
theorem correctMIX_of_orthogonalFin (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true)
    (h : ∀ (choices : List Bool) (R V : RawConstellation signature), p.test? choices = some R →
      p.testVehicle? = some V → OrthogonalFin hMGU selectCT R V) :
    p.CorrectMIX = true := by
  refine correctMIX_iff.mpr ⟨hwf, fun c hc hcyc => ?_⟩
  obtain ⟨cs, hcs⟩ := hcyc.exists_dartCycle
  have hne : cs ≠ [] := hcs.1
  -- a vertex of the cycle with the largest label
  obtain ⟨dx, hdx, hmax⟩ : ∃ dx ∈ cs, ∀ d ∈ cs,
      fsize (label ((p.switching c).tail d)) ≤ fsize (label ((p.switching c).tail dx)) := by
    clear hcs
    induction cs with
    | nil => exact absurd rfl hne
    | cons d ds ih =>
        by_cases hds : ds = []
        · subst hds
          exact ⟨d, List.mem_cons_self, fun e he => by
            rw [List.mem_singleton.mp he]
            exact Nat.le_refl _⟩
        · obtain ⟨m, hm, hmm⟩ := ih hds
          by_cases hle : fsize (label ((p.switching c).tail d)) ≤
              fsize (label ((p.switching c).tail m))
          · exact ⟨m, List.mem_cons_of_mem _ hm, fun e he => by
              rcases List.mem_cons.mp he with rfl | he
              · exact hle
              · exact hmm e he⟩
          · exact ⟨d, List.mem_cons_self, fun e he => by
              rcases List.mem_cons.mp he with rfl | he
              · exact Nat.le_refl _
              · exact Nat.le_trans (hmm e he) (Nat.le_of_lt (Nat.lt_of_not_le hle))⟩
  let x := (p.switching c).tail dx
  have hc' := length_chainChoices (x := x) hc
  have hlen : (p.switching c).edges.length = (p.switching (p.chainChoices x c)).edges.length := by
    simp [switching_edges, List.length_zip, hc, hc']
  -- the edges agree on the cycle: a changed par link's conclusion is strictly below `x`
  have hag : ∀ d ∈ cs,
      (p.switching (p.chainChoices x c)).edges[d.1.val]? = (p.switching c).edges[d.1.val]? := by
    intro d hd
    rcases switching_chainChoices_getElem? hcut hc (x := x) d.1.val with
      h | ⟨l, hl, hon, e, he, he₁⟩
    · exact h
    · exfalso
      have hl' : l ∈ p.tensors ++ p.pars := List.mem_append_right _ hl
      -- the conclusion of `l` is an end of `d`, so on the cycle
      have hend : (p.switching c).tail d = l.principal ∨ (p.switching c).head d = l.principal := by
        rw [List.getElem?_eq_getElem d.1.isLt] at he
        have he' := Option.some.inj he
        unfold SwitchingGraph.tail SwitchingGraph.head
        cases d.2 <;> simp [he', he₁]
      have hbound : fsize (label l.principal) ≤ fsize (label x) := by
        rcases hend with h₁ | h₁
        · rw [← h₁]
          exact hmax d hd
        · obtain ⟨z, hz, hzt⟩ := (hcs.pred_succ hd).2
          rw [← h₁, ← hzt]
          exact hmax z hz
      -- but a premise of `l` is on the chain below `x`
      have hgrow : fsize (label x) < fsize (label l.principal) := by
        rcases hon with hon | hon
        · exact Nat.lt_of_le_of_lt (fsize_le_of_onChain hty hon)
            (fsize_lt_of_parent? hty (parent?_premise hwf hl' .left))
        · exact Nat.lt_of_le_of_lt (fsize_le_of_onChain hty hon)
            (fsize_lt_of_parent? hty (parent?_premise hwf hl' .right))
      omega
  obtain ⟨hcs', hverts⟩ := SwitchingGraph.dartCycle_of_agree hlen hcs hag
  have hx : x ∈ (cs.map (SwitchingGraph.moveDart hlen)).map
      (p.switching (p.chainChoices x c)).tail := by
    rw [hverts]
    exact List.mem_map_of_mem hdx
  have hxlive : x ∈ p.live :=
    SwitchingGraph.tail_mem_of_edgesScoped (switching_edgesScoped hwf c) dx
  obtain ⟨r, hr, hreach⟩ := reach_conclusion hwf hcut hty hc (OnChain.refl x) hxlive
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hc')
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  exact not_orthogonalFin_of_cycle_reach hMGU hwf hcut hR hV hcs' hx hr hreach (h _ R V hR hV)

/-- **The MLL+MIX criterion, on sets of entries**: a well-formed, well-typed, cut-free structure
is MLL+MIX-correct exactly when, for every switching, its test beside its vehicle has finitely
many entries, `Φ ⊥^fin Ψ` as ES2022 Def 2.27 writes the execution. For one switching the
equivalence fails (`StellarCorrectnessExamples.cor4_32_first_point_fails_on_sets`); over all
switchings a cycle cut off from the conclusions is reattached by another switching. -/
theorem correctMIX_iff_orthogonalFin (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMIX = true ↔ ∀ (choices : List Bool) (R V : RawConstellation signature),
      p.test? choices = some R → p.testVehicle? = some V → OrthogonalFin hMGU selectCT R V :=
  ⟨fun h _ _ _ hR hV => orthogonalFin_of_correctMIX hMGU hwf hcut hty h hR hV,
    correctMIX_of_orthogonalFin hMGU hwf hcut hty⟩

end ProofStructure

end TranscendentalSyntax.MLL
