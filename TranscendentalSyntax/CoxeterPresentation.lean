import TranscendentalSyntax.CoxeterWords

/-!
# The Coxeter presentation of the symmetric group, on positive words

Fact C of the proof identity for cell derivations (#58, C3), and the word lemmas that its exchange
layer uses. The module imports only `CoxeterWords`.

- **The action of a word** (`swapWord_append`, `length_swapWord`, `perm_swapWord`). Words act by
  concatenation in functional order, keep the length, and permute the list.
- **Shifts** (`swapWord_cons_shift`, `swapWord_append_shift`, `swapWord_append_of_letters`). A word
  whose letters are shifted by `k` acts behind a prefix of length `k`; a word acting inside `l`
  leaves a suffix of `l ++ r` alone.
- **Existence of words** (`exists_word`, `exists_word_append`, `exists_word_of_take_eq`). Every
  `Perm` is the action of a word with letters inside the length; when the two lists share a prefix
  of length `k`, the word's letters can be chosen at least `k`.
- **The action is through positions** (`swapWord_eq_of_action`, `swapWord_eq_iff_of_nodup`,
  `swapWord_range_of_nodup`). Two words with the same action on `0, …, n − 1` act equally on every
  list of length `n`; on a Nodup list the converse holds.

**Sources and labels.** Fact C is the Coxeter presentation of the symmetric group (E. H. Moore,
Proc. London Math. Soc. (1) 28 (1896/97), 357–366, Theorem A), read for positive words [cited].
The word lemmas are bubble sort, by induction on `List.Perm` [Lean].
-/

namespace TranscendentalSyntax.Coxeter

/-! ## The action of a word -/

@[simp] theorem swapWord_nil {α : Type} (l : List α) : swapWord [] l = l := rfl

@[simp] theorem swapWord_cons {α : Type} (i : Nat) (V : Word) (l : List α) :
    swapWord (i :: V) l = swapAt i (swapWord V l) := rfl

/-- Concatenated words act one after the other, the right one first. -/
theorem swapWord_append {α : Type} (V W : Word) (l : List α) :
    swapWord (V ++ W) l = swapWord V (swapWord W l) := by
  simp only [swapWord, List.foldr_append]

/-- An exchange keeps the length. -/
@[simp] theorem length_swapAt {α : Type} : ∀ (i : Nat) (l : List α), (swapAt i l).length = l.length
  | 0, [] | 0, [_] | 0, _ :: _ :: _ | _ + 1, [] => rfl
  | i + 1, _ :: l => congrArg (· + 1) (length_swapAt i l)

/-- A word keeps the length. -/
@[simp] theorem length_swapWord {α : Type} : ∀ (V : Word) (l : List α),
    (swapWord V l).length = l.length
  | [], _ => rfl
  | i :: V, l => (length_swapAt i _).trans (length_swapWord V l)

/-- An exchange permutes the list. -/
theorem perm_swapAt {α : Type} : ∀ (i : Nat) (l : List α), (swapAt i l).Perm l
  | 0, a :: b :: l => List.Perm.swap a b l
  | 0, [] | 0, [_] | _ + 1, [] => List.Perm.refl _
  | i + 1, a :: l => (perm_swapAt i l).cons a

/-- A word permutes the list. -/
theorem perm_swapWord {α : Type} : ∀ (V : Word) (l : List α), (swapWord V l).Perm l
  | [], _ => List.Perm.refl _
  | i :: V, l => (perm_swapAt i _).trans (perm_swapWord V l)

/-- Exchanges commute with `map`. -/
theorem swapAt_map {α β : Type} (f : α → β) : ∀ (i : Nat) (l : List α),
    swapAt i (l.map f) = (swapAt i l).map f
  | 0, [] | 0, [_] | 0, _ :: _ :: _ | _ + 1, [] => rfl
  | i + 1, a :: l => congrArg (f a :: ·) (swapAt_map f i l)

/-- Words commute with `map`. -/
theorem swapWord_map {α β : Type} (f : α → β) : ∀ (V : Word) (l : List α),
    swapWord V (l.map f) = (swapWord V l).map f
  | [], _ => rfl
  | i :: V, l => by rw [swapWord_cons, swapWord_cons, swapWord_map f V l, swapAt_map]

/-! ## Letters -/

theorem letters_nil (n : Nat) : Letters n [] := fun _ h => nomatch h

theorem Letters.append {n : Nat} {V W : Word} (hV : Letters n V) (hW : Letters n W) :
    Letters n (V ++ W) := fun a ha => (List.mem_append.1 ha).elim (hV a) (hW a)

theorem Letters.mono {n m : Nat} {V : Word} (hV : Letters n V) (h : n ≤ m) : Letters m V :=
  fun a ha => Nat.lt_of_lt_of_le (hV a ha) h

/-- Letters shifted by `k` act inside a length larger by `k`. -/
theorem Letters.shift {n : Nat} {V : Word} (hV : Letters n V) (k : Nat) :
    Letters (n + k) (V.map (· + k)) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  have := hV b hb
  omega

/-! ## Shifts -/

/-- An exchange behind a prefix. -/
theorem swapAt_append_shift {α : Type} : ∀ (p : List α) (i : Nat) (l : List α),
    swapAt (i + p.length) (p ++ l) = p ++ swapAt i l
  | [], _, _ => rfl
  | a :: p, i, l => by
      rw [List.length_cons, ← Nat.add_assoc, List.cons_append, swapAt_cons,
        swapAt_append_shift p i l, List.cons_append]

/-- A shifted word acts behind the head. -/
theorem swapWord_cons_shift {α : Type} (a : α) : ∀ (V : Word) (l : List α),
    swapWord (V.map (· + 1)) (a :: l) = a :: swapWord V l
  | [], _ => rfl
  | i :: V, l => by
      rw [List.map_cons, swapWord_cons, swapWord_cons_shift a V l, swapWord_cons, swapAt_cons]

/-- A word shifted by the length of a prefix acts behind the prefix. -/
theorem swapWord_append_shift {α : Type} (p : List α) : ∀ (V : Word) (l : List α),
    swapWord (V.map (· + p.length)) (p ++ l) = p ++ swapWord V l
  | [], _ => rfl
  | i :: V, l => by
      rw [List.map_cons, swapWord_cons, swapWord_append_shift p V l, swapWord_cons,
        swapAt_append_shift]

/-- An exchange inside `l` leaves a suffix alone. -/
theorem swapAt_append_of_lt {α : Type} : ∀ {i : Nat} {l : List α} (r : List α),
    i + 1 < l.length → swapAt i (l ++ r) = swapAt i l ++ r
  | 0, _ :: _ :: _, _, _ => rfl
  | i + 1, a :: l, r, h =>
      congrArg (a :: ·) (swapAt_append_of_lt r (by simp only [List.length_cons] at h; omega))
  | 0, [], _, h | 0, [_], _, h | _ + 1, [], _, h => by
      simp only [List.length_cons, List.length_nil] at h
      omega

/-- A word acting inside `l` leaves a suffix alone. -/
theorem swapWord_append_of_letters {α : Type} {l : List α} (r : List α) :
    ∀ {V : Word}, Letters l.length V → swapWord V (l ++ r) = swapWord V l ++ r
  | [], _ => rfl
  | i :: V, h => by
      rw [swapWord_cons, swapWord_cons,
        swapWord_append_of_letters r (fun a ha => h a (List.mem_cons_of_mem i ha)),
        swapAt_append_of_lt r (by rw [length_swapWord]; exact h i List.mem_cons_self)]

/-! ## Existence of words: bubble sort -/

/-- **Every permutation is the action of a word** with letters inside the length. -/
theorem exists_word {α : Type} {l l' : List α} (h : l.Perm l') :
    ∃ V : Word, Letters l.length V ∧ swapWord V l = l' := by
  induction h with
  | nil => exact ⟨[], letters_nil 0, rfl⟩
  | cons x _ ih =>
      obtain ⟨V, hV, hVl⟩ := ih
      exact ⟨V.map (· + 1), hV.shift 1, (swapWord_cons_shift x V _).trans (congrArg (x :: ·) hVl)⟩
  | swap x y l =>
      refine ⟨[0], ?_, rfl⟩
      intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      simp
  | trans h₁ _ ih₁ ih₂ =>
      obtain ⟨V₁, hV₁, h₁'⟩ := ih₁
      obtain ⟨V₂, hV₂, h₂'⟩ := ih₂
      refine ⟨V₂ ++ V₁, Letters.append (h₁.length_eq ▸ hV₂) hV₁, ?_⟩
      rw [swapWord_append, h₁', h₂']

/-- **The shift of `exists_word`**: lists with a common prefix `p` are related by a word whose
letters are at least `p.length`. -/
theorem exists_word_append {α : Type} (p : List α) {t t' : List α} (h : t.Perm t') :
    ∃ V : Word, Letters (p ++ t).length V ∧ (∀ a ∈ V, p.length ≤ a) ∧
      swapWord V (p ++ t) = p ++ t' := by
  obtain ⟨V, hV, hVt⟩ := exists_word h
  refine ⟨V.map (· + p.length), ?_, ?_, ?_⟩
  · rw [List.length_append, Nat.add_comm]
    exact hV.shift p.length
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
    omega
  · rw [swapWord_append_shift, hVt]

/-- **The shift of `exists_word`**, for lists whose prefixes of length `k` agree. -/
theorem exists_word_of_take_eq {α : Type} {l l' : List α} (h : l.Perm l') (k : Nat)
    (hk : l.take k = l'.take k) :
    ∃ V : Word, Letters l.length V ∧ (∀ a ∈ V, k ≤ a) ∧ swapWord V l = l' := by
  by_cases hkl : k ≤ l.length
  · have hl : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    have hl' : l' = l.take k ++ l'.drop k := by rw [hk, List.take_append_drop]
    have hp : (l.drop k).Perm (l'.drop k) := by
      rw [← List.perm_append_left_iff (l.take k), ← hl, ← hl']
      exact h
    obtain ⟨V, hV, hVk, hVl⟩ := exists_word_append (l.take k) hp
    rw [← hl, ← hl'] at hVl
    rw [← hl] at hV
    refine ⟨V, hV, fun a ha => ?_, hVl⟩
    have := hVk a ha
    rw [List.length_take, Nat.min_eq_left hkl] at this
    exact this
  · have h₁ : l.take k = l := List.take_of_length_le (by omega)
    have h₂ : l'.take k = l' := List.take_of_length_le (by rw [← h.length_eq]; omega)
    exact ⟨[], letters_nil _, (fun _ h => nomatch h), by rw [swapWord_nil, ← h₁, hk, h₂]⟩

/-! ## The action of a word is through positions -/

/-- **A word acts through positions**: its action on `l` is its action on `0, …, |l| − 1`, read
through `l`. -/
theorem map_some_swapWord {α : Type} (V : Word) (l : List α) :
    (swapWord V l).map some = (swapWord V (List.range l.length)).map (fun p => l[p]?) := by
  rw [← swapWord_map, ← swapWord_map]
  congr 1
  apply List.ext_getElem <;> simp

/-- **Two words with the same action on `0, …, |l| − 1` act equally on `l`.** -/
theorem swapWord_eq_of_action {α : Type} {V V' : Word} {l : List α}
    (h : swapWord V (List.range l.length) = swapWord V' (List.range l.length)) :
    swapWord V l = swapWord V' l := by
  have hm := map_some_swapWord V l
  rw [h, ← map_some_swapWord V' l] at hm
  exact (List.map_inj_right (fun _ _ h => Option.some.inj h)).1 hm

/-- The positions of a Nodup list, read through `idxOf`. -/
theorem map_idxOf_of_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ {l : List α}, l.Nodup →
    l.map (fun a => l.idxOf a) = List.range l.length
  | [], _ => rfl
  | a :: t, h => by
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 h
      rw [List.map_cons, List.idxOf_cons_self, List.length_cons, List.range_succ_eq_map,
        ← map_idxOf_of_nodup ht, List.map_map]
      congr 1
      apply List.map_congr_left
      intro b hb
      have hab : (a == b) = false := by
        rw [beq_eq_false_iff_ne]
        rintro rfl
        exact ha hb
      simp only [Function.comp_apply, List.idxOf_cons, hab]
      rfl

/-- **On a Nodup list, two words act equally iff they have the same action on positions.** -/
theorem swapWord_eq_iff_of_nodup {α : Type} {V V' : Word} {l : List α} (hl : l.Nodup) :
    swapWord V l = swapWord V' l ↔
      swapWord V (List.range l.length) = swapWord V' (List.range l.length) := by
  refine ⟨fun h => ?_, swapWord_eq_of_action⟩
  classical
  rw [← map_idxOf_of_nodup hl, swapWord_map, swapWord_map, h]

/-- A word fixing a Nodup list acts trivially on positions. -/
theorem swapWord_range_of_nodup {α : Type} {V : Word} {l : List α} (hl : l.Nodup)
    (h : swapWord V l = l) : swapWord V (List.range l.length) = List.range l.length :=
  (swapWord_eq_iff_of_nodup (V' := []) hl).1 h

end TranscendentalSyntax.Coxeter
