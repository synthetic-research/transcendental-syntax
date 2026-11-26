import TranscendentalSyntax.CoxeterWords

/-!
# The Coxeter presentation of the symmetric group, on positive words

Moore's theorem for positive words (`presentation`, Fact C): two words in the adjacent
transpositions that act inside `n` with the same action on `0, …, n − 1` are related by the
Coxeter moves inside `n`. The module also has the lemmas about words that the proof, the
exchanges of cell derivations, and the exchanges and cut reductions of the localised stellar
model's calculus G use. It imports only `CoxeterWords`.

**The word lemmas.**
- **The action of a word** (`swapWord_append`, `length_swapWord`, `perm_swapWord`). Words act by
  concatenation in functional order, keep the length, and permute the list.
- **Shifts** (`swapWord_cons_shift`, `swapWord_append_shift`, `swapWord_append_of_letters`). A word
  whose letters are shifted by `k` acts behind a prefix of length `k`; a word acting inside `l`
  leaves a suffix of `l ++ r` alone.
- **Existence of words** (`exists_word`, `exists_word_append`, `exists_word_of_take_eq`). Every
  `Perm` is the action of a word with letters inside the length. When the two lists share a prefix
  of length `k`, the word's letters can be chosen at least `k`.
- **The action is through positions** (`swapWord_eq_of_action`, `swapWord_eq_iff_of_nodup`,
  `swapWord_range_of_nodup`). Two words with the same action on `0, …, n − 1` act equally on every
  list of length `n`; on a Nodup list the converse holds.
- **Exchanges against erasures** (`eraseIdx_swapAt_of_lt`, `eraseIdx_swapAt_of_gt`,
  `eraseIdx_swapAt_left`, `eraseIdx_swapAt_right`, `swapAt_eraseIdx`, `swapAt_eraseIdx_append`,
  `swapAt_append_eraseIdx`, `eraseIdx_swapAt_other`; the entries `getElem?_swapAt_of_ne`,
  `getElem?_swapAt_left`, `getElem?_swapAt_right`, `getElem_swapAt_other`, `getElem_swapAt_of_ne`;
  and `swapAt_nil`). An exchange away from an erased position is the exchange of the erased list at
  the shifted position; erasing an exchanged entry is erasing the other one.
- **Words to the front, and block words** (`swapWord_front`, `swapWord_reverse_front`,
  `swapAt_range`, `blockWord`, `swapWord_blockWord`). The word `[0, 1, …, |Δ₁| − 1]` brings the
  entry at `|Δ₁|` to the front, and `blockWord` moves a block of entries before the next one:
  `X ++ P ++ Q ++ Y` becomes `X ++ Q ++ P ++ Y`.

**Fact C** (`presentation`), by the coset argument, by induction on `n`.
- **The moves** (`Equiv.append_left`, `Equiv.append_right`, `Equiv.mono`, `Equiv.swapWord_eq`).
  The equivalence inside `n` is a congruence, grows with `n`, and keeps the action on every list
  of length at least `n`: the easy half of Fact C.
- **Normal forms** (`exists_normal`). Inside `m + 1`, every word is equivalent to a normal form
  `[j, j + 1, …, m − 1] ++ h`, with `j ≤ m` and `h` acting inside `m`. Letters are added on the
  left, in the four cases of the coset argument (`normal_cons`): far moves; the cycle grows; an
  involution; far moves, a braid move and far moves.
- **Trivial action** (`normal_trivial`, `equiv_nil_of_trivial`). The cycle takes the entry at
  position `m` to position `j`, and `h` fixes position `m`. So a normal form with trivial action
  has `j = m`, and its `h` acts trivially inside `m`. By induction on the length, a word with
  trivial action is equivalent to the empty word.
- **Two words** (`presentation`). `V ++ rev V'` acts trivially, and `V ≈ V ++ rev V' ++ V' ≈ V'`.

Every move of the proof is a move inside `n`: the equivalence inside `m` is lifted by `Equiv.mono`.

**Its place.** Public theory (role P) in the main library, for its own mathematical content: the
Coxeter presentation of the symmetric group, the standard presentation of Sₙ by adjacent
transpositions, proved for positive words acting on lists. With `CoxeterWords` it is standard
mathematics, independent of linear logic. The exchange layer of the proof identity of cell
derivations rests on it (#58, C3; promotion package 6).

**Scope.** `presentation` relates two words by the moves inside `n` when both have their letters
inside `n` and their actions on the positions `0, …, n − 1` agree. It is a statement about
positive words; it does not construct the group, and says nothing about letters outside `n`.

**Sources.** E. H. Moore, *Concerning the abstract groups of order k! and ½k! holohedrically
isomorphic with the symmetric and the alternating substitution-groups on k letters*, Proc. London
Math. Soc. (1) 28 (1896/97), 357–366, Theorem A, read for positive words. The proof is the
classical coset argument for the order bound `n!`, read on positive words and mirrored, so that
letters are added on the left. The word lemmas are bubble sort, by induction on `List.Perm`. The
proofs here are our own.

**Changes from the research proofs.** The research module
`TranscendentalSyntax/CoxeterPresentation.lean` of branch `research/c3-cell-identity` at 9e170ce,
whole. The docstrings of `normal_cons` and `exists_normal` no longer cite a section of a research
note. The header is new. The lemmas on exchanges against erasures, words to the front and block
words come from the probes `Probe/PolycategoryCorrespondence.lean`,
`Probe/PolycategoryCutReductionDefs.lean` and `Probe/PolycategoryCutReduction.lean` of branch
`research/c3-v0-multiplicative` at a415129, unchanged, in the namespace `Coxeter` by the role rule
(#58, C3; promotion package 8, PR 8B); their list helper `getElem_of_getElem?_eq` is private here.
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

/-- A word followed by its reverse acts as the identity. -/
theorem swapWord_append_reverse {α : Type} : ∀ (V : Word) (l : List α),
    swapWord (V ++ V.reverse) l = l
  | [], _ => rfl
  | a :: V, l => by
      rw [List.reverse_cons, List.cons_append, swapWord_cons, ← List.append_assoc, swapWord_append,
        swapWord_append_reverse V, swapWord_cons, swapWord_nil, swapAt_swapAt]

/-! ## The moves and the equivalence inside `n` -/

/-- `V ≈[n] V'`: the Coxeter equivalence inside `n`, in `calc` chains. -/
local notation:50 V " ≈[" n "] " V' => Equiv n V V'

namespace Move

/-- A move inside `n` is a move inside every larger length. -/
theorem mono {n n' : Nat} {V V' : Word} (h : Move n V V') (hn : n ≤ n') : Move n' V V' := by
  cases h with
  | invol u v i hi => exact .invol u v i (by omega)
  | braid u v i hi => exact .braid u v i (by omega)
  | far u v i j hij => exact .far u v i j hij

/-- A move in a factor, with a prefix. -/
theorem append_left {n : Nat} {V V' : Word} (p : Word) (h : Move n V V') :
    Move n (p ++ V) (p ++ V') := by
  cases h with
  | invol u v i hi => simpa only [List.append_assoc] using Move.invol (n := n) (p ++ u) v i hi
  | braid u v i hi => simpa only [List.append_assoc] using Move.braid (n := n) (p ++ u) v i hi
  | far u v i j hij => simpa only [List.append_assoc] using Move.far (n := n) (p ++ u) v i j hij

/-- A move in a factor, with a suffix. -/
theorem append_right {n : Nat} {V V' : Word} (s : Word) (h : Move n V V') :
    Move n (V ++ s) (V' ++ s) := by
  cases h with
  | invol u v i hi =>
      simpa only [List.append_assoc, List.cons_append] using Move.invol (n := n) u (v ++ s) i hi
  | braid u v i hi =>
      simpa only [List.append_assoc, List.cons_append] using Move.braid (n := n) u (v ++ s) i hi
  | far u v i j hij =>
      simpa only [List.append_assoc, List.cons_append] using Move.far (n := n) u (v ++ s) i j hij

/-- **A move keeps the action** on every list of length at least `n`. -/
theorem swapWord_eq {α : Type} {n : Nat} {V V' : Word} (h : Move n V V') {l : List α}
    (hl : n ≤ l.length) : swapWord V l = swapWord V' l := by
  cases h with
  | invol u v i _ =>
      rw [swapWord_append, swapWord_append, swapWord_cons, swapWord_cons, swapAt_swapAt]
  | braid u v i hi =>
      rw [swapWord_append, swapWord_append, swapWord_cons, swapWord_cons, swapWord_cons,
        swapWord_cons, swapWord_cons, swapWord_cons,
        swapAt_braid i _ (by rw [length_swapWord]; omega)]
  | far u v i j hij =>
      rw [swapWord_append, swapWord_append, swapWord_cons, swapWord_cons, swapWord_cons,
        swapWord_cons, swapAt_far hij]

end Move

namespace Equiv

/-- Chains of equivalences, for `calc`. -/
instance (n : Nat) : Trans (Equiv n) (Equiv n) (Equiv n) := ⟨Equiv.trans⟩

/-- Equal words are equivalent. -/
theorem of_eq {n : Nat} {V V' : Word} (h : V = V') : Equiv n V V' := h ▸ .refl V

/-- Words equivalent inside `n` are equivalent inside every larger length. -/
theorem mono {n n' : Nat} {V V' : Word} (h : Equiv n V V') (hn : n ≤ n') : Equiv n' V V' := by
  induction h with
  | refl V => exact .refl V
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | move h => exact .move (h.mono hn)

/-- The equivalence is a congruence: a prefix. -/
theorem append_left {n : Nat} {V V' : Word} (p : Word) (h : Equiv n V V') :
    Equiv n (p ++ V) (p ++ V') := by
  induction h with
  | refl V => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | move h => exact .move (h.append_left p)

/-- The equivalence is a congruence: a suffix. -/
theorem append_right {n : Nat} {V V' : Word} (s : Word) (h : Equiv n V V') :
    Equiv n (V ++ s) (V' ++ s) := by
  induction h with
  | refl V => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | move h => exact .move (h.append_right s)

/-- The equivalence is a congruence: a first letter. -/
theorem cons {n : Nat} {V V' : Word} (a : Nat) (h : Equiv n V V') : Equiv n (a :: V) (a :: V') :=
  h.append_left [a]

/-- **Soundness** (the easy half of Fact C): equivalent words act equally on every list of length
at least `n`. -/
theorem swapWord_eq {α : Type} {n : Nat} {V V' : Word} (h : Equiv n V V') {l : List α}
    (hl : n ≤ l.length) : swapWord V l = swapWord V' l := by
  induction h with
  | refl V => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move h => exact h.swapWord_eq hl

/-- A letter far from every letter of `U` moves past `U`. -/
theorem far_past {n : Nat} (i : Nat) : ∀ {U : Word}, (∀ b ∈ U, i + 1 < b ∨ b + 1 < i) →
    Equiv n (i :: U) (U ++ [i])
  | [], _ => .refl _
  | b :: U, h => by
      have step : Equiv n (i :: b :: U) (b :: i :: U) := by
        rcases h b List.mem_cons_self with hb | hb
        · exact .move (Move.far [] U i b hb)
        · exact .symm (.move (Move.far [] U b i hb))
      exact step.trans ((far_past i (fun c hc => h c (List.mem_cons_of_mem b hc))).cons b)

end Equiv

/-- `rev V ++ V` is equivalent to the empty word. -/
theorem reverse_append_equiv_nil {n : Nat} : ∀ {V : Word}, Letters n V →
    Equiv n (V.reverse ++ V) []
  | [], _ => .refl _
  | a :: V, h => by
      have ih := reverse_append_equiv_nil (fun b hb => h b (List.mem_cons_of_mem a hb))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact (Equiv.move (Move.invol V.reverse V a (h a List.mem_cons_self))).trans ih

/-! ## The cycles `[j, j + 1, …, m − 1]` -/

/-- Shifted ranges. -/
private theorem map_add_right_range' (a : Nat) : ∀ (s k : Nat),
    (List.range' s k).map (· + a) = List.range' (s + a) k
  | _, 0 => rfl
  | s, k + 1 => by
      rw [List.range'_succ, List.map_cons, map_add_right_range' a (s + 1) k, List.range'_succ,
        Nat.add_right_comm]

/-- The cycle `[0, 1, …, |r| − 1]` takes the last entry to the front. -/
theorem swapWord_range'_zero {α : Type} (x : α) : ∀ r : List α,
    swapWord (List.range' 0 r.length) (r ++ [x]) = x :: r
  | [] => rfl
  | z :: r => by
      rw [List.length_cons, List.range'_succ, Nat.zero_add, ← Nat.zero_add 1,
        ← map_add_right_range', swapWord_cons, List.cons_append, swapWord_cons_shift,
        swapWord_range'_zero x r]
      rfl

/-- **The cycle `[j, j + 1, …, j + |r| − 1]` takes the entry at `j + |r|` to position `j`.** -/
theorem swapWord_range'_append {α : Type} {j k : Nat} (q r : List α) (x : α) (hq : q.length = j)
    (hr : r.length = k) : swapWord (List.range' j k) (q ++ r ++ [x]) = q ++ x :: r := by
  subst hq hr
  rw [← Nat.zero_add q.length, ← map_add_right_range', List.append_assoc, swapWord_append_shift,
    swapWord_range'_zero]

/-! ## Normal forms: the coset decomposition, read on the left -/

/-- **One letter on the left of a normal form** (cases (i)–(iv) of the coset argument, mirrored).
For `j ≤ m` and `h` with letters below `m − 1`, `i :: [j, …, m − 1] ++ h` is equivalent inside
`m + 1` to a normal form `[j', …, m − 1] ++ h'` of the same kind. -/
theorem normal_cons {m i j : Nat} {h : Word} (hi : i < m) (hj : j ≤ m) (hh : Letters m h) :
    ∃ j' h', j' ≤ m ∧ Letters m h' ∧
      Equiv (m + 1) (i :: (List.range' j (m - j) ++ h)) (List.range' j' (m - j') ++ h') := by
  rcases Nat.lt_trichotomy (i + 1) j with hij | hij | hij
  · -- (i) `i` commutes with every letter of the cycle.
    refine ⟨j, i :: h, hj, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · omega
      · exact hh a ha
    · have := (Equiv.far_past (n := m + 1) i (U := List.range' j (m - j)) (fun b hb => by
        rw [List.mem_range'_1] at hb
        omega)).append_right h
      simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
        using this
  · -- (ii) `i` extends the cycle.
    subst hij
    refine ⟨i, h, by omega, hh, .of_eq ?_⟩
    rw [show m - i = m - (i + 1) + 1 by omega, List.range'_succ]
    rfl
  · by_cases hji : j < i
    · -- (iv) `i` lies inside the cycle: far moves, a braid move, far moves.
      obtain ⟨i₀, rfl⟩ : ∃ i₀, i = i₀ + 1 := ⟨i - 1, by omega⟩
      refine ⟨j, i₀ :: h, hj, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · omega
        · exact hh a ha
      · have hsplit : List.range' j (m - j) =
            List.range' j (i₀ - j) ++ i₀ :: (i₀ + 1) :: List.range' (i₀ + 2) (m - (i₀ + 2)) := by
          rw [show m - j = (i₀ - j) + (m - (i₀ + 2) + 1 + 1) by omega, ← List.range'_append_1,
            show j + (i₀ - j) = i₀ by omega, List.range'_succ, List.range'_succ]
        have hU : ∀ b ∈ List.range' j (i₀ - j), i₀ + 1 + 1 < b ∨ b + 1 < i₀ + 1 := fun b hb => by
          rw [List.mem_range'_1] at hb
          omega
        have hV : ∀ b ∈ List.range' (i₀ + 2) (m - (i₀ + 2)), i₀ + 1 < b ∨ b + 1 < i₀ :=
          fun b hb => by
            rw [List.mem_range'_1] at hb
            omega
        rw [hsplit]
        generalize List.range' j (i₀ - j) = U at hU ⊢
        generalize List.range' (i₀ + 2) (m - (i₀ + 2)) = V at hV ⊢
        calc (i₀ + 1) :: (U ++ i₀ :: (i₀ + 1) :: V ++ h)
            = ((i₀ + 1) :: U) ++ (i₀ :: (i₀ + 1) :: V ++ h) := by simp
          _ ≈[m + 1] (U ++ [i₀ + 1]) ++ (i₀ :: (i₀ + 1) :: V ++ h) :=
            (Equiv.far_past (i₀ + 1) hU).append_right _
          _ = U ++ (i₀ + 1) :: i₀ :: (i₀ + 1) :: (V ++ h) := by simp
          _ ≈[m + 1] U ++ i₀ :: (i₀ + 1) :: i₀ :: (V ++ h) :=
            .symm (.move (Move.braid U (V ++ h) i₀ (by omega)))
          _ = (U ++ [i₀, i₀ + 1]) ++ (i₀ :: V) ++ h := by simp
          _ ≈[m + 1] (U ++ [i₀, i₀ + 1]) ++ (V ++ [i₀]) ++ h :=
            ((Equiv.far_past i₀ hV).append_left _).append_right _
          _ = U ++ i₀ :: (i₀ + 1) :: V ++ i₀ :: h := by simp
    · -- (iii) `i` is the cycle's first letter, and cancels.
      have hji' : j = i := by omega
      subst hji'
      refine ⟨j + 1, h, by omega, hh, ?_⟩
      rw [show m - j = m - (j + 1) + 1 by omega, List.range'_succ]
      exact .move (Move.invol [] _ j (by omega))

/-- **Every word is equivalent to a normal form** `[j, …, m − 1] ++ h`, with `h` acting inside `m`:
the coset decomposition, mirrored. -/
theorem exists_normal (m : Nat) : ∀ W : Word, Letters (m + 1) W →
    ∃ j h, j ≤ m ∧ Letters m h ∧ Equiv (m + 1) W (List.range' j (m - j) ++ h)
  | [], _ => ⟨m, [], Nat.le_refl m, letters_nil m, by
      rw [Nat.sub_self, List.range'_zero, List.append_nil]
      exact .refl _⟩
  | i :: W, hW => by
      obtain ⟨j, h, hj, hh, e⟩ :=
        exists_normal m W (fun a ha => hW a (List.mem_cons_of_mem i ha))
      have hi : i < m := by
        have := hW i List.mem_cons_self
        omega
      obtain ⟨j', h', hj', hh', e'⟩ := normal_cons hi hj hh
      exact ⟨j', h', hj', hh', (e.cons i).trans e'⟩

/-- A normal form acts by taking the last entry to position `j`, behind the action of `h`. -/
theorem swapWord_normal {α : Type} {m j : Nat} {h : Word} (hj : j ≤ m) (hh : Letters m h)
    (l : List α) (hl : l.length = m) (x : α) :
    swapWord (List.range' j (m - j) ++ h) (l ++ [x]) =
      (swapWord h l).take j ++ x :: (swapWord h l).drop j := by
  rw [swapWord_append, swapWord_append_of_letters [x] (hl ▸ hh)]
  have hp : (swapWord h l).length = m := by rw [length_swapWord, hl]
  have e : swapWord h l ++ [x] = (swapWord h l).take j ++ (swapWord h l).drop j ++ [x] := by
    rw [List.take_append_drop]
  rw [e, swapWord_range'_append _ _ x (by rw [List.length_take, hp]; omega)
    (by rw [List.length_drop, hp])]

/-- **A normal form with trivial action has an empty cycle**, and its `h` acts trivially inside
`m`. -/
theorem normal_trivial {m j : Nat} {h : Word} (hj : j ≤ m) (hh : Letters m h)
    (e : swapWord (List.range' j (m - j) ++ h) (List.range (m + 1)) = List.range (m + 1)) :
    j = m ∧ swapWord h (List.range m) = List.range m := by
  have hp : (swapWord h (List.range m)).length = m := by rw [length_swapWord, List.length_range]
  have e' := e
  rw [List.range_succ, swapWord_normal hj hh _ List.length_range] at e'
  -- `e'` : `p.take j ++ m :: p.drop j = List.range m ++ [m]`, with `p` the action of `h`.
  have hjm : j = m := by
    have h1 := congrArg (·[j]?) e'
    rw [List.getElem?_append_right (by rw [List.length_take, hp]; omega), List.length_take, hp,
      Nat.min_eq_left hj, Nat.sub_self] at h1
    rcases Nat.eq_or_lt_of_le hj with hjm | hjm
    · exact hjm
    · rw [List.getElem?_append_left (by rw [List.length_range]; exact hjm),
        List.getElem?_range hjm] at h1
      simp at h1
      omega
  refine ⟨hjm, ?_⟩
  subst hjm
  rw [List.take_of_length_le (Nat.le_of_eq hp), List.drop_of_length_le (Nat.le_of_eq hp)] at e'
  exact List.append_cancel_right e'

/-- **A word with trivial action is equivalent to the empty word**, by induction on the length. -/
theorem equiv_nil_of_trivial (n : Nat) : ∀ W : Word, Letters n W →
    swapWord W (List.range n) = List.range n → Equiv n W [] := by
  induction n with
  | zero =>
      intro W hW _
      cases W with
      | nil => exact .refl _
      | cons a W =>
          have := hW a List.mem_cons_self
          omega
  | succ m ih =>
      intro W hW e
      obtain ⟨j, h, hj, hh, hWe⟩ := exists_normal m W hW
      have e' : swapWord (List.range' j (m - j) ++ h) (List.range (m + 1)) =
          List.range (m + 1) := by
        rw [← hWe.swapWord_eq (by rw [List.length_range]; exact Nat.le_refl _)]
        exact e
      obtain ⟨hjm, eh⟩ := normal_trivial hj hh e'
      rw [hjm, Nat.sub_self, List.range'_zero, List.nil_append] at hWe
      exact hWe.trans ((ih h hh eh).mono (Nat.le_succ m))

/-! ## Fact C -/

/-- **Fact C** (Moore 1897, Theorem A, for positive words): two words acting inside `n` with the
same action on `0, …, n − 1` are related by the Coxeter moves inside `n`. Proof: `V ++ rev V'`
acts trivially, so it is equivalent to the empty word, and `V ≈ V ++ rev V' ++ V' ≈ V'`. -/
theorem presentation : Presentation := by
  intro n V V' hV hV' e
  have hrev : Letters n V'.reverse := fun a ha => hV' a (List.mem_reverse.1 ha)
  have htriv : swapWord (V ++ V'.reverse) (List.range n) = List.range n := by
    have hl : (swapWord V'.reverse (List.range n)).length = n := by
      rw [length_swapWord, List.length_range]
    rw [swapWord_append, swapWord_eq_of_action (V' := V') (by rw [hl]; exact e),
      ← swapWord_append, swapWord_append_reverse]
  have h₁ : Equiv n (V ++ V'.reverse) [] := equiv_nil_of_trivial n _ (hV.append hrev) htriv
  calc V = V ++ [] := (List.append_nil V).symm
    _ ≈[n] V ++ (V'.reverse ++ V') := ((reverse_append_equiv_nil hV').append_left V).symm
    _ = (V ++ V'.reverse) ++ V' := (List.append_assoc _ _ _).symm
    _ ≈[n] [] ++ V' := h₁.append_right V'
    _ = V' := List.nil_append V'

/-! ## Exchanges against erasures, words to the front, and block words -/

section Erasures

variable {α : Type}

theorem swapAt_nil : ∀ i : Nat, Coxeter.swapAt i ([] : List α) = []
  | 0 | _ + 1 => rfl

theorem getElem?_swapAt_of_ne : ∀ (L : List α) (i k : Nat), k ≠ i → k ≠ i + 1 →
    (Coxeter.swapAt i L)[k]? = L[k]?
  | [], i, _, _, _ => by cases i <;> rfl
  | [_], 0, _, _, _ => rfl
  | _ :: _ :: _, 0, k, h₁, h₂ => by
      match k, h₁, h₂ with
      | 0, h, _ => exact absurd rfl h
      | 1, _, h => exact absurd rfl h
      | _ + 2, _, _ => rfl
  | _ :: l, i + 1, k, h₁, h₂ => by
      match k with
      | 0 => rfl
      | k + 1 =>
          show (Coxeter.swapAt i l)[k]? = l[k]?
          exact getElem?_swapAt_of_ne l i k (by omega) (by omega)

theorem getElem?_swapAt_left : ∀ (L : List α) (i : Nat), i + 1 < L.length →
    (Coxeter.swapAt i L)[i]? = L[i + 1]?
  | _ :: _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => by
      show (Coxeter.swapAt i l)[i]? = l[i + 1]?
      exact getElem?_swapAt_left l i (by simp only [List.length_cons] at h; omega)
  | [], _, h | [_], 0, h => by simp at h

theorem getElem?_swapAt_right : ∀ (L : List α) (i : Nat), i + 1 < L.length →
    (Coxeter.swapAt i L)[i + 1]? = L[i]?
  | _ :: _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => by
      show (Coxeter.swapAt i l)[i + 1]? = l[i]?
      exact getElem?_swapAt_right l i (by simp only [List.length_cons] at h; omega)
  | [], _, h | [_], 0, h => by simp at h

private theorem getElem_of_getElem?_eq {L L' : List α} {k k' : Nat} (h : L[k]? = L'[k']?)
    (hk : k < L.length) (hk' : k' < L'.length) : L[k] = L'[k'] := by
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at h
  exact Option.some.inj h

theorem eraseIdx_swapAt_of_lt : ∀ (L : List α) (i k : Nat), i + 1 < k →
    (Coxeter.swapAt i L).eraseIdx k = Coxeter.swapAt i (L.eraseIdx k)
  | [], i, _, _ => by cases i <;> rfl
  | [_], 0, k, h => by
      match k, h with
      | _ + 2, _ => rfl
  | _ :: _ :: _, 0, k, h => by
      match k, h with
      | _ + 2, _ => rfl
  | a :: l, i + 1, k, h => by
      match k, h with
      | k + 1, h =>
          show a :: (Coxeter.swapAt i l).eraseIdx k = a :: Coxeter.swapAt i (l.eraseIdx k)
          rw [eraseIdx_swapAt_of_lt l i k (by omega)]

theorem eraseIdx_swapAt_of_gt : ∀ (L : List α) (i k : Nat), k < i →
    (Coxeter.swapAt i L).eraseIdx k = Coxeter.swapAt (i - 1) (L.eraseIdx k)
  | [], _, _, _ => by simp only [swapAt_nil, List.eraseIdx_nil]
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | a :: l, i + 1, k + 1, h => by
      match i, h with
      | i + 1, h =>
          show a :: (Coxeter.swapAt (i + 1) l).eraseIdx k = a :: Coxeter.swapAt i (l.eraseIdx k)
          rw [eraseIdx_swapAt_of_gt l (i + 1) k (by omega)]
          rfl

theorem eraseIdx_swapAt_left : ∀ (L : List α) (i : Nat), i + 1 < L.length →
    (Coxeter.swapAt i L).eraseIdx i = L.eraseIdx (i + 1)
  | _ :: _ :: _, 0, _ => rfl
  | a :: l, i + 1, h => by
      show a :: (Coxeter.swapAt i l).eraseIdx i = a :: l.eraseIdx (i + 1)
      rw [eraseIdx_swapAt_left l i (by simp only [List.length_cons] at h; omega)]
  | [], _, h | [_], 0, h => by simp at h

theorem eraseIdx_swapAt_right : ∀ (L : List α) (i : Nat), i + 1 < L.length →
    (Coxeter.swapAt i L).eraseIdx (i + 1) = L.eraseIdx i
  | _ :: _ :: _, 0, _ => rfl
  | a :: l, i + 1, h => by
      show a :: (Coxeter.swapAt i l).eraseIdx (i + 1) = a :: l.eraseIdx i
      rw [eraseIdx_swapAt_right l i (by simp only [List.length_cons] at h; omega)]
  | [], _, h | [_], 0, h => by simp at h

/-- **An exchange away from an erased position**, at its new position. -/
theorem swapAt_eraseIdx {L : List α} {i k : Nat} (hki : k ≠ i ∧ k ≠ i + 1) :
    Coxeter.swapAt (if i < k then i else i - 1) (L.eraseIdx k) =
      (Coxeter.swapAt i L).eraseIdx k := by
  split
  · rw [eraseIdx_swapAt_of_lt L i k (by omega)]
  · rw [eraseIdx_swapAt_of_gt L i k (by omega)]

/-- **The same, before a suffix.** -/
theorem swapAt_eraseIdx_append {L : List α} {i k : Nat} (hi : i + 1 < L.length) (hk : k < L.length)
    (hki : k ≠ i ∧ k ≠ i + 1) (R : List α) :
    Coxeter.swapAt (if i < k then i else i - 1) (L.eraseIdx k ++ R) =
      (Coxeter.swapAt i L).eraseIdx k ++ R := by
  rw [← swapAt_eraseIdx hki]
  refine Coxeter.swapAt_append_of_lt R ?_
  rw [List.length_eraseIdx_of_lt hk]
  split <;> omega

/-- **The same, behind a prefix.** -/
theorem swapAt_append_eraseIdx (P : List α) {L : List α} {i l : Nat} (hli : l ≠ i ∧ l ≠ i + 1) :
    Coxeter.swapAt (P.length + (if i < l then i else i - 1)) (P ++ L.eraseIdx l) =
      P ++ (Coxeter.swapAt i L).eraseIdx l := by
  rw [Nat.add_comm, Coxeter.swapAt_append_shift, swapAt_eraseIdx hli]

/-- **Erasing an exchanged entry is erasing the other one.** -/
theorem eraseIdx_swapAt_other {L : List α} {i k : Nat} (hi : i + 1 < L.length)
    (hki : k = i ∨ k = i + 1) :
    L.eraseIdx (if k = i then i + 1 else i) = (Coxeter.swapAt i L).eraseIdx k := by
  rcases hki with rfl | rfl
  · rw [ite_eq_left rfl, eraseIdx_swapAt_left L k hi]
  · rw [ite_eq_right (by omega), eraseIdx_swapAt_right L i hi]

theorem getElem_swapAt_other {L : List α} {i k : Nat} (hi : i + 1 < L.length)
    (hki : k = i ∨ k = i + 1) (hk : k < (Coxeter.swapAt i L).length)
    (hk' : (if k = i then i + 1 else i) < L.length) :
    (Coxeter.swapAt i L)[k] = L[if k = i then i + 1 else i] := by
  refine getElem_of_getElem?_eq ?_ hk hk'
  rcases hki with rfl | rfl
  · rw [ite_eq_left rfl, getElem?_swapAt_left L k hi]
  · rw [ite_eq_right (by omega), getElem?_swapAt_right L i hi]

theorem getElem_swapAt_of_ne {L : List α} {i k : Nat} (hki : k ≠ i ∧ k ≠ i + 1)
    (hk : k < (Coxeter.swapAt i L).length) (hk' : k < L.length) :
    (Coxeter.swapAt i L)[k] = L[k] :=
  getElem_of_getElem?_eq (getElem?_swapAt_of_ne L i k hki.1 hki.2) hk hk'

end Erasures

/-- **The positions, exchanged at `i`.** -/
theorem swapAt_range (i m : Nat) :
    Coxeter.swapAt i (List.range (i + 2 + m)) =
      List.range' 0 i ++ (i + 1) :: i :: List.range' (i + 2) m := by
  have e : List.range (i + 2 + m) = List.range' 0 i ++ i :: (i + 1) :: List.range' (i + 2) m := by
    rw [List.range_eq_range', Nat.add_assoc, ← List.range'_append_1, Nat.zero_add,
      show 2 + m = m + 1 + 1 by omega, List.range'_succ, List.range'_succ]
  have h := Coxeter.swapAt_append_shift (List.range' 0 i) 0 (i :: (i + 1) :: List.range' (i + 2) m)
  rw [List.length_range', Nat.zero_add] at h
  rw [e, h]
  rfl

/-- **The word `[0, 1, …, |Δ₁| − 1]` brings the entry at `|Δ₁|` to the front.** -/
theorem swapWord_front {α : Type} (Δ₁ : List α) (a : α) (Δ₂ : List α) :
    Coxeter.swapWord (List.range' 0 Δ₁.length) (Δ₁ ++ a :: Δ₂) = a :: (Δ₁ ++ Δ₂) := by
  have h := Coxeter.swapWord_append_of_letters (l := Δ₁ ++ [a]) Δ₂
    (V := List.range' 0 Δ₁.length) (fun x hx => by
      rw [List.mem_range'_1] at hx
      simp only [List.length_append, List.length_singleton]
      omega)
  rw [List.append_assoc, List.singleton_append] at h
  rw [h, Coxeter.swapWord_range'_zero]
  rfl

/-- **Its reverse, on the positions, takes the front position to `k`.** -/
theorem swapWord_reverse_front (k m : Nat) :
    Coxeter.swapWord (List.range' 0 k).reverse (List.range (k + 1 + m)) =
      List.range' 1 k ++ 0 :: List.range' (k + 1) m := by
  have h := swapWord_front (List.range' 1 k) 0 (List.range' (k + 1) m)
  rw [List.length_range'] at h
  have e₁ : List.range' 1 k ++ List.range' (k + 1) m = List.range' 1 (k + m) := by
    have := @List.range'_append_1 1 k m
    rwa [Nat.add_comm 1 k] at this
  have e : 0 :: (List.range' 1 k ++ List.range' (k + 1) m) = List.range (k + 1 + m) := by
    rw [e₁, List.range_eq_range', show k + 1 + m = k + m + 1 by omega, List.range'_succ]
  rw [← e, ← h, ← Coxeter.swapWord_append]
  have := Coxeter.swapWord_append_reverse (List.range' 0 k).reverse
    (List.range' 1 k ++ 0 :: List.range' (k + 1) m)
  rwa [List.reverse_reverse] at this

/-- **The word moving a block of `n` entries before a block of `m` entries**, behind a prefix of
`o` entries: each entry of the second block in turn, the first one first. -/
def blockWord : Nat → Nat → Nat → Coxeter.Word
  | _, _, 0 => []
  | o, m, n + 1 => blockWord (o + 1) m n ++ List.range' o m

/-- **The action of `blockWord`**: `X ++ P ++ Q ++ Y` becomes `X ++ Q ++ P ++ Y`. -/
theorem swapWord_blockWord {α : Type} (P Y : List α) :
    ∀ (Q X : List α), Coxeter.swapWord (blockWord X.length P.length Q.length) (X ++ P ++ Q ++ Y) =
      X ++ Q ++ P ++ Y
  | [], X => by simp [blockWord]
  | q :: Q, X => by
      have hlet : Coxeter.Letters (X ++ P ++ [q]).length (List.range' X.length P.length) := by
        intro a ha
        rw [List.mem_range'_1] at ha
        simp only [List.length_append, List.length_singleton]
        omega
      have h₁ : Coxeter.swapWord (List.range' X.length P.length) (X ++ P ++ q :: Q ++ Y) =
          (X ++ [q]) ++ P ++ Q ++ Y := by
        rw [show X ++ P ++ q :: Q ++ Y = (X ++ P ++ [q]) ++ (Q ++ Y) by simp,
          Coxeter.swapWord_append_of_letters (Q ++ Y) hlet,
          Coxeter.swapWord_range'_append X P q rfl rfl]
        simp
      have h₂ := swapWord_blockWord P Y Q (X ++ [q])
      rw [List.length_append, List.length_singleton] at h₂
      rw [List.length_cons, blockWord, Coxeter.swapWord_append, h₁, h₂]
      simp

end TranscendentalSyntax.Coxeter
