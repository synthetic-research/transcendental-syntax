import TranscendentalSyntax.ProofStructureVehicle

/-!
# Atoms above the roots of a proof-structure

ES2022 Def 4.9 gives an atom the address `p_c(path · X)`, for the position `c` it lies
above in the structure without its cuts and the route from `c` down to it
(`ProofStructure.address?`). This module shows that under Def 4.1's constraints
(`ProofStructure.WellFormed`) every **root**, a live position that is the premise of no
tensor or par link (`ProofStructure.parent? v = none`), such as a cut premise or a
conclusion, has atoms above it whose addresses are at that root, along any route one
chooses.

- **Going up** (`ProofStructure.ascend`): from a position, step to a chosen premise of
  the tensor or par link concluding there (`ProofStructure.introducer?`,
  `BinaryLink.premise`), and stay at a position no such link concludes.
- **Each step is the climb's, reversed** (`ProofStructure.parent?_premise`,
  `ProofStructure.parent?_ascend`): a premise is the source of at most one link, so its
  parent is the conclusion of the link it was reached through, on the side it was
  reached by. Conversely, with no hypothesis, what `parent?` returns is the conclusion of a
  link with the position as its premise on the side returned
  (`ProofStructure.parent?_eq_some`, moved here from `SequentTests` (#216) as the one copy
  of that lemma).
- **No position is visited twice from a root** (`ProofStructure.ascend_ne`): a repeat
  would make the position before it, and so the root itself, a premise. So the walk
  stops within `n` steps (`ProofStructure.exists_stop`), at a live position that no
  tensor or par link concludes, which is an atom, since every live position is the
  target of exactly one link (`ProofStructure.isAtom_of_introducer?_eq_none`).
- **The climb from that atom retraces the walk** (`ProofStructure.climb_ascend`), within
  the fuel `n` of `address?`. So the atom's address is at the root, with the chosen
  route (`ProofStructure.exists_address_of_root`).
- **Corollaries.** A cut premise is a root (`ProofStructure.parent?_eq_none_of_mem_cuts`),
  so it has an atom above it (`ProofStructure.exists_address_at_cut`). Above each
  premise of a tensor or par link whose conclusion is a root there is an atom, whose
  route from that conclusion starts with the premise's side
  (`ProofStructure.exists_address_above_premise`): for the ⊗/⅋ step of Lemma 4.18, the
  atoms above the premises of the cut tensor and par.

Def 4.1 allows directed cycles of tensor and par links, but none lies above a root:
going up from a position that is not a root may cycle, so the results are stated for
roots. Typing and proof-net correctness are not used.

Scope: Def 4.1's structural constraints on unlabelled proof-structures, as
`ProofStructures` states them. The use is #135's plan for Thm 4.19: the cut rays of the
translation are linkable, for the per-cut colouring (`ProofStructurePerCut`) and the
⊗/⅋ case. New: ES2022 does not state it.
-/

namespace TranscendentalSyntax.MLL

variable {n : Nat}

/-- The premise of a tensor or par link on a side. -/
def BinaryLink.premise (l : BinaryLink n) : Branch → Fin n
  | .left => l.left
  | .right => l.right

namespace ProofStructure

/-! ## Counting the links at a position -/

/-- The sum of `w` over a list. -/
private def total {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => w a + total w as

private theorem le_total {α : Type} (w : α → Nat) {l : List α} {a : α} (h : a ∈ l) :
    w a ≤ total w l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
      cases h with
      | head => simp only [total]; omega
      | tail _ h => have := ih h; simp only [total]; omega

private theorem total_erase {α : Type} [BEq α] [LawfulBEq α] (w : α → Nat) {l : List α}
    {a : α} (h : a ∈ l) : total w l = w a + total w (l.erase a) := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
      rw [List.erase_cons]
      by_cases hb : b = a
      · subst hb
        simp only [beq_self_eq_true, ite_true, total]
      · have hba : (b == a) = false := beq_eq_false_iff_ne.mpr hb
        simp only [hba, Bool.false_eq_true, ite_false, total]
        rw [ih (List.mem_of_ne_of_mem (Ne.symm hb) h)]
        omega

/-- Two distinct members of a list count separately. -/
private theorem add_le_total {α : Type} [BEq α] [LawfulBEq α] (w : α → Nat) {l : List α}
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : w a + w b ≤ total w l := by
  rw [total_erase w ha]
  have := le_total w ((List.mem_erase_of_ne (Ne.symm hab)).mpr hb)
  omega

private theorem total_eq_zero {α : Type} (w : α → Nat) {l : List α}
    (h : ∀ a ∈ l, w a = 0) : total w l = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      simp only [total, h b List.mem_cons_self,
        ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem exists_of_total_pos {α : Type} (w : α → Nat) {l : List α}
    (h : 1 ≤ total w l) : ∃ a ∈ l, 1 ≤ w a := by
  induction l with
  | nil => simp [total] at h
  | cons b l ih =>
      by_cases hb : 1 ≤ w b
      · exact ⟨b, List.mem_cons_self, hb⟩
      · have : 1 ≤ total w l := by simp only [total] at h; omega
        obtain ⟨a, ha, hwa⟩ := ih this
        exact ⟨a, List.mem_cons_of_mem _ ha, hwa⟩

/-- The ends of the link `e` at `v`. -/
private def ends (e : Edge n) (v : Fin n) : Nat :=
  (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)

/-- The premises of the link `l` at `v`. -/
private def premises (l : BinaryLink n) (v : Fin n) : Nat :=
  (if l.left = v then 1 else 0) + (if l.right = v then 1 else 0)

/-- Whether the link `l` concludes at `v`. -/
private def heads (l : BinaryLink n) (v : Fin n) : Nat :=
  if l.principal = v then 1 else 0

private theorem foldl_ends (es : List (Edge n)) (v : Fin n) (k : Nat) :
    es.foldl (fun k e => k + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) k =
      k + total (fun e => ends e v) es := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
      rw [List.foldl_cons, ih]
      simp only [total, ends]
      omega

private theorem foldl_premises (ls : List (BinaryLink n)) (v : Fin n) (k : Nat) :
    ls.foldl (fun k l => k + (if l.left = v then 1 else 0) + (if l.right = v then 1 else 0)) k =
      k + total (fun l => premises l v) ls := by
  induction ls generalizing k with
  | nil => rfl
  | cons l ls ih =>
      rw [List.foldl_cons, ih]
      simp only [total, premises]
      omega

private theorem length_filter_heads (ls : List (BinaryLink n)) (v : Fin n) :
    (ls.filter (fun l => l.principal == v)).length = total (fun l => heads l v) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      by_cases h : l.principal = v
      · simp [h, total, heads, ih]
        omega
      · simp [h, total, heads, ih]

private theorem introCount_eq (p : ProofStructure n) (v : Fin n) :
    p.introCount v = total (fun e => ends e v) p.axioms + total (fun l => heads l v) p.tensors +
      total (fun l => heads l v) p.pars := by
  unfold introCount
  rw [foldl_ends, length_filter_heads, length_filter_heads, Nat.zero_add]

private theorem useCount_eq (p : ProofStructure n) (v : Fin n) :
    p.useCount v = total (fun l => premises l v) (p.tensors ++ p.pars) +
      total (fun e => ends e v) p.cuts := by
  unfold useCount
  rw [foldl_premises, foldl_ends, Nat.zero_add, Nat.zero_add]

/-! ## Def 4.1 at a position -/

private theorem counts_of_live {p : ProofStructure n} (hwf : p.WellFormed = true) {v : Fin n}
    (hv : v ∈ p.live) : p.introCount v = 1 ∧ p.useCount v ≤ 1 :=
  ((wellFormed_iff p).mp hwf).2.2.2.2 v hv

private theorem premise_live {p : ProofStructure n} (hwf : p.WellFormed = true)
    {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) (b : Branch) : l.premise b ∈ p.live := by
  have h := ((wellFormed_iff p).mp hwf).2.2.1 l hl
  cases b
  · exact h.2.1
  · exact h.2.2

private theorem premises_premise (l : BinaryLink n) (b : Branch) :
    1 ≤ premises l (l.premise b) := by
  cases b <;> simp [premises, BinaryLink.premise]

/-- **The parent of a premise** (`parent?`) is the conclusion of its link, on its side:
under Def 4.1 a live position is the source of at most one link. -/
theorem parent?_premise {p : ProofStructure n} (hwf : p.WellFormed = true) {l : BinaryLink n}
    (hl : l ∈ p.tensors ++ p.pars) (b : Branch) :
    p.parent? (l.premise b) = some (l.principal, b) := by
  have hle : total (fun l' => premises l' (l.premise b)) (p.tensors ++ p.pars) ≤ 1 := by
    have h := (counts_of_live hwf (premise_live hwf hl b)).2
    rw [useCount_eq] at h
    omega
  have hpl := premises_premise l b
  have hpred : (l.left == l.premise b || l.right == l.premise b) = true := by
    cases b <;> simp [BinaryLink.premise]
  unfold parent?
  cases hf : (p.tensors ++ p.pars).find?
      (fun l' => l'.left == l.premise b || l'.right == l.premise b) with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd hpred (hf l hl)
  | some l' =>
      have hl' := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      have heq : l' = l := by
        refine Classical.byContradiction fun hne => ?_
        have h2 := add_le_total (fun l'' => premises l'' (l.premise b)) hl hl' (Ne.symm hne)
        have h1 : 1 ≤ premises l' (l.premise b) := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hp'
          rcases hp' with h | h <;> simp [premises, h]
        omega
      subst heq
      cases b
      · simp [BinaryLink.premise]
      · have hne : l'.left ≠ l'.right := by
          intro h
          have : premises l' (l'.premise .right) = 2 := by simp [premises, BinaryLink.premise, h]
          have := le_total (fun l'' => premises l'' (l'.premise .right)) hl
          omega
        simp [BinaryLink.premise, hne]

/-- The tensor or par link of which `v` is a premise, as `parent?` finds it: its conclusion
is the parent, and `v` is its premise on the side found. -/
theorem parent?_eq_some {p : ProofStructure n} {v w : Fin n} {b : Branch}
    (h : p.parent? v = some (w, b)) :
    ∃ l ∈ p.tensors ++ p.pars, l.principal = w ∧ l.premise b = v := by
  unfold parent? at h
  cases hf : (p.tensors ++ p.pars).find? (fun l => l.left == v || l.right == v) with
  | none => simp [hf] at h
  | some l =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hw, hb⟩ := h
      refine ⟨l, List.mem_of_find?_eq_some hf, hw, ?_⟩
      have hp := List.find?_some hf
      by_cases hl : l.left = v
      · simp only [hl, beq_self_eq_true, ite_true] at hb
        subst hb
        exact hl
      · have hr : l.right = v := by simpa [hl] using hp
        have hlb : (l.left == v) = false := by simpa using hl
        simp only [hlb, Bool.false_eq_true, ite_false] at hb
        subst hb
        exact hr

/-- A cut premise is a **root**: the premise of no tensor or par link. -/
theorem parent?_eq_none_of_mem_cuts {p : ProofStructure n} (hwf : p.WellFormed = true)
    {e : Edge n} (he : e ∈ p.cuts) {w : Fin n} (hw : e.1 = w ∨ e.2 = w) :
    p.parent? w = none := by
  have hlive : w ∈ p.live := by
    have h := ((wellFormed_iff p).mp hwf).2.2.2.1 e he
    rcases hw with rfl | rfl
    · exact h.1
    · exact h.2.1
  have hcut : 1 ≤ total (fun e => ends e w) p.cuts :=
    Nat.le_trans (by rcases hw with h | h <;> simp [ends, h]) (le_total _ he)
  have h := (counts_of_live hwf hlive).2
  rw [useCount_eq] at h
  unfold parent?
  have hnone : (p.tensors ++ p.pars).find? (fun l => l.left == w || l.right == w) = none := by
    rw [List.find?_eq_none]
    intro l hl hpred
    have : 1 ≤ premises l w := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hpred
      rcases hpred with h' | h' <;> simp [premises, h']
    have := le_total (fun l' => premises l' w) hl
    omega
  rw [hnone]

/-! ## Going up -/

/-- The tensor or par link whose conclusion is `v`, if any. -/
def introducer? (p : ProofStructure n) (v : Fin n) : Option (BinaryLink n) :=
  (p.tensors ++ p.pars).find? (fun l => l.principal == v)

theorem introducer?_spec {p : ProofStructure n} {v : Fin n} {l : BinaryLink n}
    (h : p.introducer? v = some l) : l ∈ p.tensors ++ p.pars ∧ l.principal = v :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A tensor or par link has an introducer at its conclusion. -/
theorem introducer?_ne_none {p : ProofStructure n} {l : BinaryLink n}
    (hl : l ∈ p.tensors ++ p.pars) : p.introducer? l.principal ≠ none := by
  intro h
  unfold introducer? at h
  rw [List.find?_eq_none] at h
  exact h l hl (by simp)

/-- **Going up from `v`**, `k` steps: at the `i`-th step, to the premise `f i` of the
tensor or par link concluding at the current position, staying where no such link
concludes. -/
def ascend (p : ProofStructure n) (f : Nat → Branch) (v : Fin n) : Nat → Fin n
  | 0 => v
  | k + 1 =>
      match p.introducer? (p.ascend f v k) with
      | some l => l.premise (f k)
      | none => p.ascend f v k

theorem ascend_succ {p : ProofStructure n} {f : Nat → Branch} {v : Fin n} {k : Nat}
    {l : BinaryLink n} (h : p.introducer? (p.ascend f v k) = some l) :
    p.ascend f v (k + 1) = l.premise (f k) := by
  simp only [ascend, h]

/-- The walk stays among the live positions. -/
theorem ascend_live {p : ProofStructure n} (hwf : p.WellFormed = true) (f : Nat → Branch)
    {v : Fin n} (hv : v ∈ p.live) : ∀ k, p.ascend f v k ∈ p.live
  | 0 => hv
  | k + 1 => by
      cases h : p.introducer? (p.ascend f v k) with
      | none =>
          simp only [ascend, h]
          exact ascend_live hwf f hv k
      | some l =>
          rw [ascend_succ h]
          exact premise_live hwf (introducer?_spec h).1 _

/-- **The walk moved** at each of its first `k` steps. -/
def Moves (p : ProofStructure n) (f : Nat → Branch) (v : Fin n) (k : Nat) : Prop :=
  ∀ i < k, p.introducer? (p.ascend f v i) ≠ none

/-- **Each step of the walk is a step of the climb, reversed.** -/
theorem parent?_ascend {p : ProofStructure n} (hwf : p.WellFormed = true) {f : Nat → Branch}
    {v : Fin n} {k : Nat} (hk : p.introducer? (p.ascend f v k) ≠ none) :
    p.parent? (p.ascend f v (k + 1)) = some (p.ascend f v k, f k) := by
  cases h : p.introducer? (p.ascend f v k) with
  | none => exact absurd h hk
  | some l =>
      obtain ⟨hl, hp⟩ := introducer?_spec h
      rw [ascend_succ h, parent?_premise hwf hl, hp]

/-- **From a root, the walk visits no position twice** while it moves: a repeat would
make the position before it, and so the root itself, a premise. -/
theorem ascend_ne {p : ProofStructure n} (hwf : p.WellFormed = true) {f : Nat → Branch}
    {v : Fin n} (hroot : p.parent? v = none) {k : Nat} (hk : p.Moves f v k) :
    ∀ i j, i < j → j ≤ k → p.ascend f v i ≠ p.ascend f v j := by
  intro i
  induction i with
  | zero =>
      intro j hij hjk heq
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h := parent?_ascend hwf (hk j' (by omega))
      rw [← heq] at h
      change p.parent? v = _ at h
      rw [hroot] at h
      cases h
  | succ i ih =>
      intro j hij hjk heq
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hi := parent?_ascend hwf (hk i (by omega))
      have hj := parent?_ascend hwf (hk j' (by omega))
      rw [heq, hj] at hi
      injection hi with hi
      injection hi with hi
      exact ih j' (by omega) (by omega) hi.symm

/-- **The walk stops within `n` steps**: it visits distinct positions while it moves. -/
theorem exists_stop {p : ProofStructure n} (hwf : p.WellFormed = true) (f : Nat → Branch)
    {v : Fin n} (hroot : p.parent? v = none) :
    ∃ k ≤ n, p.Moves f v k ∧ p.introducer? (p.ascend f v k) = none := by
  have key : ∀ m, (∃ k ≤ m, p.Moves f v k ∧ p.introducer? (p.ascend f v k) = none) ∨
      p.Moves f v (m + 1) := by
    intro m
    induction m with
    | zero =>
        cases h : p.introducer? (p.ascend f v 0) with
        | none => exact .inl ⟨0, Nat.le_refl 0, fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
        | some l =>
            refine .inr fun i hi => ?_
            obtain rfl : i = 0 := by omega
            rw [h]
            exact Option.some_ne_none l
    | succ m ih =>
        rcases ih with ⟨k, hk, hm, hs⟩ | hm
        · exact .inl ⟨k, by omega, hm, hs⟩
        · cases h : p.introducer? (p.ascend f v (m + 1)) with
          | none => exact .inl ⟨m + 1, Nat.le_refl _, hm, h⟩
          | some l =>
              refine .inr fun i hi => ?_
              by_cases him : i < m + 1
              · exact hm i him
              · obtain rfl : i = m + 1 := by omega
                rw [h]
                exact Option.some_ne_none l
  rcases key n with h | hm
  · exact h
  · have hnodup : ((List.range (n + 1)).map (p.ascend f v)).Nodup := by
      refine List.Pairwise.map (p.ascend f v) (R := fun i j => i < j ∧ j < n + 1)
        (fun i j hij => ascend_ne hwf hroot hm i j hij.1 (by omega)) ?_
      exact (List.Pairwise.and_mem.mp List.pairwise_lt_range).imp
        fun h => ⟨h.2.2, List.mem_range.mp h.2.1⟩
    have hlen := hnodup.length_le_of_subset (l₂ := List.finRange n)
      (fun x _ => List.mem_finRange x)
    simp only [List.length_map, List.length_range, List.length_finRange] at hlen
    omega

/-- **A live position that no tensor or par link concludes is an atom**: under Def 4.1
it is the target of exactly one link, so of an axiom. -/
theorem isAtom_of_introducer?_eq_none {p : ProofStructure n} (hwf : p.WellFormed = true)
    {v : Fin n} (hv : v ∈ p.live) (h : p.introducer? v = none) : p.IsAtom v = true := by
  unfold introducer? at h
  rw [List.find?_eq_none] at h
  have hc := (counts_of_live hwf hv).1
  rw [introCount_eq] at hc
  have ht : total (fun l => heads l v) p.tensors = 0 :=
    total_eq_zero _ fun l hl => by
      have := h l (List.mem_append_left _ hl)
      simp only [beq_iff_eq] at this
      simp [heads, this]
  have hp : total (fun l => heads l v) p.pars = 0 :=
    total_eq_zero _ fun l hl => by
      have := h l (List.mem_append_right _ hl)
      simp only [beq_iff_eq] at this
      simp [heads, this]
  obtain ⟨e, he, hev⟩ := exists_of_total_pos (fun e => ends e v) (l := p.axioms) (by omega)
  unfold IsAtom
  rw [List.any_eq_true]
  refine ⟨e, he, ?_⟩
  by_cases h1 : e.1 = v
  · simp [h1]
  · by_cases h2 : e.2 = v
    · simp [h2]
    · simp [ends, h1, h2] at hev

/-- **The climb from the end of the walk retraces it**, within any fuel at least its
length: the root, and the route of the chosen branches. -/
theorem climb_ascend {p : ProofStructure n} (hwf : p.WellFormed = true) {f : Nat → Branch}
    {v : Fin n} (hroot : p.parent? v = none) :
    ∀ k, p.Moves f v k → ∀ fuel, k ≤ fuel → ∀ path,
      p.climb fuel (p.ascend f v k) path = some (v, (List.range k).map f ++ path) := by
  intro k
  induction k with
  | zero =>
      intro _ fuel _ path
      cases fuel with
      | zero => simp only [climb, ascend, hroot, List.range_zero, List.map_nil, List.nil_append]
      | succ fuel =>
          simp only [climb, ascend, hroot, List.range_zero, List.map_nil, List.nil_append]
  | succ k ih =>
      intro hk fuel hfuel path
      obtain ⟨fuel, rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      have hpar := parent?_ascend hwf (hk k (by omega))
      have hmk : p.Moves f v k := fun i hi => hk i (by omega)
      simp only [climb, hpar]
      rw [ih hmk fuel (by omega), List.range_succ, List.map_append, List.append_assoc]
      rfl

/-- **Every root has an atom above it, along any route**: going up from a root `v`
along the branches `f 0, f 1, …` stops within `n` steps at an atom whose address is at
`v`, with the route of the branches taken. -/
theorem exists_address_of_root {p : ProofStructure n} (hwf : p.WellFormed = true)
    {v : Fin n} (hv : v ∈ p.live) (hroot : p.parent? v = none) (f : Nat → Branch) :
    ∃ k ≤ n, p.introducer? (p.ascend f v k) = none ∧
      p.address? (p.ascend f v k) = some (v, (List.range k).map f) := by
  obtain ⟨k, hkn, hk, hs⟩ := exists_stop hwf f hroot
  refine ⟨k, hkn, hs, ?_⟩
  have hatom := isAtom_of_introducer?_eq_none hwf (ascend_live hwf f hv k) hs
  unfold address?
  simp only [hatom, ↓reduceIte]
  rw [climb_ascend hwf hroot k hk n hkn [], List.append_nil]

/-- **Every cut premise has an atom above it**, whose address is at that premise. -/
theorem exists_address_at_cut {p : ProofStructure n} (hwf : p.WellFormed = true)
    {e : Edge n} (he : e ∈ p.cuts) {w : Fin n} (hw : e.1 = w ∨ e.2 = w) :
    ∃ a π, p.address? a = some (w, π) := by
  have hlive : w ∈ p.live := by
    have h := ((wellFormed_iff p).mp hwf).2.2.2.1 e he
    rcases hw with rfl | rfl
    · exact h.1
    · exact h.2.1
  obtain ⟨k, -, -, h⟩ :=
    exists_address_of_root hwf hlive (parent?_eq_none_of_mem_cuts hwf he hw) (fun _ => .left)
  exact ⟨_, _, h⟩

/-- **Above each premise of a tensor or par link whose conclusion is a root** there is an
atom, whose route from that conclusion starts with the premise's side: for the ⊗/⅋ step,
the atoms above the premises of the cut tensor and par. -/
theorem exists_address_above_premise {p : ProofStructure n} (hwf : p.WellFormed = true)
    {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) (hroot : p.parent? l.principal = none)
    (b : Branch) : ∃ a π, p.address? a = some (l.principal, b :: π) := by
  have hlive : l.principal ∈ p.live := (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
  let f : Nat → Branch := fun i => if i = 0 then b else .left
  obtain ⟨k, -, hs, h⟩ := exists_address_of_root hwf hlive hroot f
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => exact absurd hs (introducer?_ne_none hl)
    | succ k => exact ⟨k, rfl⟩
  rw [List.range_succ_eq_map, List.map_cons] at h
  exact ⟨_, _, h⟩

end ProofStructure

end TranscendentalSyntax.MLL
