/-!
# Coxeter words: words in adjacent transpositions, and their moves

The Coxeter presentation of the symmetric group, stated: words in the adjacent transpositions,
their action on lists, the Coxeter relations as moves inside a length, and the presentation itself
as a proposition (`Presentation`). `CoxeterPresentation` proves it.

- **Exchanges** (`swapAt`): the entries at `n` and `n + 1` exchanged. The list is unchanged when
  `n + 1` is not one of its positions.
- **Words** (`Word`, `swapWord`, `Letters`). A word lists the letters `i` of the adjacent
  transpositions `sᵢ`. It acts on lists in functional order: its last letter acts first. Its
  letters act inside length `n` when each `i` has `i + 1 < n`.
- **The Coxeter moves inside `n`** (`Move`, `Equiv`), on a factor of a word:
  - deleting `i i`, or, read backwards, inserting it, for `i + 1 < n`;
  - the braid move `i (i + 1) i ↦ (i + 1) i (i + 1)`, for `i + 2 < n`;
  - the far commutation `i j ↦ j i`, for `i + 1 < j`.

  No move takes a word with letters inside `n` outside it. The braid move needs its bound: on a
  list of length `i + 2` the letter `i + 1` acts as the identity, and the braid relation would then
  make `i` act as the identity too.
- **Fact C** (`Presentation`). Two words with letters inside `n` and the same action on
  `0, …, n − 1` are related by the moves inside `n`.
- **List identities**, which type the exchange moves of cell derivations:
  - the moves' identities on lists (`swapAt_swapAt`, `swapAt_braid`, `swapAt_far`);
  - an exchange behind one or two heads (`swapAt_cons`, `swapAt_cons₂`), or inside one side of a
    concatenation (`swapAt_tensorL`, `swapAt_tensorR`);
  - a list split around an adjacent pair (`take_append_getElem_cons_getElem_cons_drop`,
    `swapAt_eq_take_append`, `swapAt_of_length_le`).

**Its place.** Public theory (role P) in the main library, for its own mathematical content. It
states the Coxeter presentation of the symmetric group Sₙ: generators the adjacent transpositions
`sᵢ`, and relations `sᵢ sᵢ = 1`, `sᵢ sᵢ₊₁ sᵢ = sᵢ₊₁ sᵢ sᵢ₊₁`, and `sᵢ sⱼ = sⱼ sᵢ` when
`i + 1 < j`, for words acting on lists. This is standard mathematics, independent of linear logic.
The module imports nothing. The proof identity of cell derivations (#58, C3; promotion package 6)
types its exchange moves with these words and identities.

**Scope.**
- Words are positive: each letter is its own inverse, so no inverse letters are needed.
- `Presentation` speaks of the action on the positions `0, …, n − 1`. Two words acting inside `n`
  with the same action there act equally on every list of length `n`
  (`CoxeterPresentation`'s `swapWord_eq_of_action`).
- The moves are indexed by the length `n`, and the bound on the braid move is necessary, as above.

**`swapAt` is the library's third copy** of the exchange of two adjacent entries, with the same
equations as the other two: `MLL.swapAt` in `LocatedSoundness`, a stellar module, and
`CellNets.swapAt` in `CellNets`. This module imports nothing, so a later clean-up can make both
reuse it without crossing a library boundary (#58, C3).

**Sources.** Fact C is the Coxeter presentation of the symmetric group: E. H. Moore, *Concerning
the abstract groups of order k! and ½k! holohedrically isomorphic with the symmetric and the
alternating substitution-groups on k letters*, Proc. London Math. Soc. (1) 28 (1896/97), 357–366,
Theorem A, read for positive words, whose letters are their own inverses.

**Changes from the research proofs.** The research module `TranscendentalSyntax/CoxeterWords.lean`
of branch `research/c3-cell-identity` at 9e170ce, whole. It is unchanged but for one name:
`take_append_getElem` is now `take_append_getElem_cons_getElem_cons_drop`, core's naming of its
left-hand side. Core's `List.take_append_getElem` states something else,
`take i l ++ [l[i]] = take (i + 1) l`. The header is new.
-/

namespace TranscendentalSyntax.Coxeter

/-- The entries at `n` and `n + 1` exchanged (the equations of `LocatedSoundness.swapAt`). -/
def swapAt {α : Type} : Nat → List α → List α
  | 0, a :: b :: l => b :: a :: l
  | n + 1, a :: l => a :: swapAt n l
  | _, l => l

/-- **A word** in the adjacent transpositions `sᵢ`: its letters `i`. -/
abbrev Word := List Nat

/-- **Its action on lists**, in functional order: the last letter acts first. -/
def swapWord {α : Type} (V : Word) (l : List α) : List α := V.foldr swapAt l

/-- **The letters of `V` act inside a list of length `n`.** -/
def Letters (n : Nat) (V : Word) : Prop := ∀ a ∈ V, a + 1 < n

/-- **The Coxeter moves inside `n`**, on a factor of a word. Inserting `i i`, which is `invol` read
backwards, and the braid move need the bound `n`; the far commutation only reorders letters. -/
inductive Move (n : Nat) : Word → Word → Prop
  | invol (u v : Word) (i : Nat) (h : i + 1 < n) : Move n (u ++ i :: i :: v) (u ++ v)
  | braid (u v : Word) (i : Nat) (h : i + 2 < n) :
      Move n (u ++ i :: (i + 1) :: i :: v) (u ++ (i + 1) :: i :: (i + 1) :: v)
  | far (u v : Word) (i j : Nat) (h : i + 1 < j) : Move n (u ++ i :: j :: v) (u ++ j :: i :: v)

/-- **The Coxeter equivalence inside `n`**: the equivalence generated by `Move n`. -/
inductive Equiv (n : Nat) : Word → Word → Prop
  | refl (V : Word) : Equiv n V V
  | symm {V V' : Word} : Equiv n V V' → Equiv n V' V
  | trans {V V' V'' : Word} : Equiv n V V' → Equiv n V' V'' → Equiv n V V''
  | move {V V' : Word} : Move n V V' → Equiv n V V'

/-- **Fact C** (Moore 1897, Theorem A, for positive words): two words acting inside `n` with the
same action on `0, …, n − 1` are related by the Coxeter moves inside `n`. -/
def Presentation : Prop :=
  ∀ (n : Nat) (V V' : Word), Letters n V → Letters n V' →
    swapWord V (List.range n) = swapWord V' (List.range n) → Equiv n V V'

/-! ## The casts: list identities that type the exchange moves -/

/-- An exchange is an involution. -/
theorem swapAt_swapAt {α : Type} : ∀ (i : Nat) (l : List α), swapAt i (swapAt i l) = l
  | 0, [] | 0, [_] | 0, _ :: _ :: _ | _ + 1, [] => rfl
  | i + 1, a :: l => congrArg (a :: ·) (swapAt_swapAt i l)

/-- The braid relation, on a list in which `i + 2` is a position. -/
theorem swapAt_braid {α : Type} : ∀ (i : Nat) (l : List α), i + 2 < l.length →
    swapAt i (swapAt (i + 1) (swapAt i l)) = swapAt (i + 1) (swapAt i (swapAt (i + 1) l))
  | 0, _ :: _ :: _ :: _, _ => rfl
  | i + 1, a :: l, h =>
      congrArg (a :: ·) (swapAt_braid i l (by simp only [List.length_cons] at h; omega))
  | 0, [], h | 0, [_], h | 0, [_, _], h | _ + 1, [], h => by
      simp only [List.length_cons, List.length_nil] at h
      omega

/-- Exchanges at positions at least two apart commute. -/
theorem swapAt_far {α : Type} : ∀ {i j : Nat}, i + 1 < j → ∀ (l : List α),
    swapAt i (swapAt j l) = swapAt j (swapAt i l)
  | 0, _ + 2, _, [] | 0, _ + 2, _, [_] | 0, _ + 2, _, _ :: _ :: _ => rfl
  | _ + 1, _ + 1, _, [] => rfl
  | _ + 1, _ + 1, h, a :: l => congrArg (a :: ·) (swapAt_far (by omega) l)
  | 0, 0, h, _ | 0, 1, h, _ | _ + 1, 0, h, _ => by omega

/-- An exchange behind the head. -/
theorem swapAt_cons {α : Type} (j : Nat) (a : α) (l : List α) :
    swapAt (j + 1) (a :: l) = a :: swapAt j l := rfl

/-- An exchange behind the first two entries. -/
theorem swapAt_cons₂ {α : Type} (j : Nat) (a b : α) (l : List α) :
    swapAt (j + 2) (a :: b :: l) = a :: b :: swapAt j l := rfl

/-- An exchange inside the left context of a tensor's conclusion `a :: (Γ ++ Δ)`. -/
theorem swapAt_tensorL {α : Type} {j : Nat} {a : α} {Γ Δ : List α} (h : j + 1 < Γ.length) :
    swapAt (j + 1) (a :: (Γ ++ Δ)) = a :: (swapAt j Γ ++ Δ) := by
  show a :: swapAt j (Γ ++ Δ) = a :: (swapAt j Γ ++ Δ)
  congr 1
  induction Γ generalizing j with
  | nil => simp at h
  | cons b Γ ih =>
      cases j with
      | zero =>
          cases Γ with
          | nil => simp at h
          | cons c Γ => rfl
      | succ j => exact congrArg (b :: ·) (ih (by simp only [List.length_cons] at h; omega))

/-- An exchange inside the right context of a tensor's conclusion `a :: (Γ ++ Δ)`. -/
theorem swapAt_tensorR {α : Type} {a : α} {Γ Δ : List α} (j : Nat) :
    swapAt (Γ.length + 1 + j) (a :: (Γ ++ Δ)) = a :: (Γ ++ swapAt j Δ) := by
  rw [Nat.add_right_comm]
  show a :: swapAt (Γ.length + j) (Γ ++ Δ) = a :: (Γ ++ swapAt j Δ)
  congr 1
  induction Γ with
  | nil => simp
  | cons b Γ ih =>
      rw [List.length_cons, Nat.add_right_comm]
      show swapAt (Γ.length + j + 1) (b :: (Γ ++ Δ)) = b :: (Γ ++ swapAt j Δ)
      exact congrArg (b :: ·) ih

/-- A list split around the positions `i` and `i + 1`. -/
theorem take_append_getElem_cons_getElem_cons_drop {α : Type} {l : List α} {i : Nat}
    (h : i + 1 < l.length) : l.take i ++ l[i] :: l[i + 1] :: l.drop (i + 2) = l := by
  have h₁ : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have h₂ : l.drop (i + 1) = l[i + 1] :: l.drop (i + 2) := List.drop_eq_getElem_cons h
  rw [← h₂, ← h₁, List.take_append_drop]

/-- An exchange at positions `i` and `i + 1` of the list, split around them. -/
theorem swapAt_eq_take_append {α : Type} : ∀ {l : List α} {i : Nat} (h : i + 1 < l.length),
    swapAt i l = l.take i ++ l[i + 1] :: l[i] :: l.drop (i + 2)
  | _ :: _ :: _, 0, _ => rfl
  | a :: l, i + 1, h => by
      have ih := swapAt_eq_take_append (l := l) (i := i)
        (by simp only [List.length_cons] at h; omega)
      simp only [swapAt, List.take_succ_cons, List.getElem_cons_succ, List.cons_append, ih]
      rfl
  | [], _, h | [_], 0, h => by
      simp only [List.length_cons, List.length_nil] at h
      omega

/-- An exchange whose second position is not in the list leaves it unchanged. -/
theorem swapAt_of_length_le {α : Type} : ∀ {l : List α} {i : Nat}, l.length ≤ i + 1 →
    swapAt i l = l
  | [], 0, _ | [], _ + 1, _ | [_], 0, _ => rfl
  | a :: l, i + 1, h =>
      congrArg (a :: ·) (swapAt_of_length_le (by simp only [List.length_cons] at h; omega))
  | _ :: _ :: _, 0, h => by
      simp only [List.length_cons] at h
      omega

end TranscendentalSyntax.Coxeter
