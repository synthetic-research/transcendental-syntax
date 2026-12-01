/-!
# R_c⁺: Ramsey's theorem for triangles, the Ramsey step of IC7

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the Ramsey step of IC7, IF's exactness theorem,
which the R_c⁺ Lean plan (issuecomment-7284732686, §5) gives a model-free module of its own. It is
about colourings of pairs of natural numbers only: no term, sort or constellation.

**What it proves.**
- *The pigeonhole principle on lists* (`Ramsey.length_le_of_colourClasses`): a list whose members
  all get colours from `A`, each colour class of length at most `M`, has length at most `|A| · M`.
- *Ramsey's theorem for triangles* (`Ramsey.exists_monoTriangle`, `Ramsey.ramsey_triangle`): every
  colouring of the pairs `i < j` of `ramseyBound k` vertices with `k` colours has a monochromatic
  triangle `a < b < d`, with `c a b = c a d = c b d`. The bound is the classical one,
  `R(3; k + 1) ≤ (k + 1)(R(3; k) − 1) + 2`, from `R(3; 0) = 2`.

**Source contract.** IF's report §1.3, ll. 182–188, the step "(ii) ⇒ (iii), by Ramsey": "Colour
the pairs i < j of a sequence of distinct values c₁, c₂, … by a covering m. Ramsey's theorem gives
an infinite homogeneous set H." VIF confirms the step (report ll. 13–14, and §1.1, ll. 73–80: "the
matching substitutions on shared variables are constant on an infinite homogeneous set"). Both on
the evidence branch `research/c3-judgment-evidence` at 934b2761, read in the Gate 0 notes; the
records 7238256438 (IF) and 7238905935 (VIF).

**Choices made here, where the sources leave them open.**
- *Finite Ramsey for triangles, not infinite Ramsey for pairs.* IF's argument uses, of the
  homogeneous set, three members `i₀ < h < j₀` only: the matchings at `(i₀, h)`, `(h, j₀)` and
  `(i₀, j₀)` already glue to a matching at `(h, h)`, the diagonal point the argument needs (VIF
  report l. 80: "For h ∈ H, h > min H, the two matchings glue"). So a monochromatic triangle among
  finitely many distinct values suffices, and the theorem used is the finite one, whose proof is
  the pigeonhole induction above. It needs no choice and no infinite set. The infinite theorem is
  not proved; nothing here uses it.
- *Colourings are functions `Nat → Nat → Nat`*, read on the pairs `i < j` below the bound, and the
  colours are the numbers below `k`. The induction runs on decreasing lists of vertices, whose head
  is their largest member (`downFrom`), and removes a colour by a filter: Lean's own
  `List.pairwise_lt_range`, `List.erase` lemmas use `Classical.choice`, and these do not.

**What is not claimed.** Ramsey's theorem for infinite sets, for hypergraphs, or for colourings of
anything but pairs. Its application to IF's exactness theorem is in `CaseTyped.Exactness`.

**Choice.** None: every case split is on a decidable proposition about lists of numbers.

**Ledger** (plan §4). Scope: base. Support, proved: every declaration here (G3.exact, the item of
the theorem it serves; no supplied id). Supplied here: nothing. Generated here: nothing.

**Imports.** None: the module is model-free, as the plan's §5 asks; it uses Lean's core lists only.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

namespace Ramsey

/-! ## Lists of numbers -/

/-- **A filter and its complement add up** (support; ledger G3.exact). -/
theorem length_filter_add_filter_not (p : Nat → Bool) :
    ∀ l : List Nat, (l.filter p).length + (l.filter fun x => !p x).length = l.length
  | [] => rfl
  | a :: l => by
      have ih := length_filter_add_filter_not p l
      cases h : p a <;> simp [h] <;> omega

/-- **`x ≠ m` as a test** (support; ledger G3.exact). -/
theorem not_beq_of_ne {x m : Nat} (h : x ≠ m) : (!(x == m)) = true := by
  rw [show (x == m) = false from Bool.eq_false_iff.mpr fun e => h (beq_iff_eq.mp e)]
  rfl

/-- **Removing a colour that occurs shortens the list of colours** (support; ledger G3.exact). -/
theorem length_filter_ne_lt (m : Nat) : ∀ A : List Nat, m ∈ A →
    (A.filter fun a => !(a == m)).length < A.length
  | a :: A, h => by
      have hle := (List.filter_sublist (p := fun a => !(a == m)) (l := A)).length_le
      by_cases ha : a = m
      · have hb : (!(a == m)) = false := by
          rw [show (a == m) = true from beq_iff_eq.mpr ha]
          rfl
        rw [List.filter_cons_of_neg (p := fun a => !(a == m))
          fun h => Bool.noConfusion (hb.symm.trans h)]
        exact Nat.lt_succ_of_le hle
      · rw [List.filter_cons_of_pos (p := fun a => !(a == m)) (not_beq_of_ne ha),
          List.length_cons, List.length_cons]
        exact Nat.succ_lt_succ (length_filter_ne_lt m A
          ((List.mem_cons.mp h).resolve_left fun e => ha e.symm))

/-- **`[n − 1, …, 1, 0]`** (support; ledger G3.exact): the vertices below `n`, largest first. -/
def downFrom : Nat → List Nat
  | 0 => []
  | n + 1 => n :: downFrom n

theorem mem_downFrom : ∀ {n m : Nat}, m ∈ downFrom n ↔ m < n
  | 0, m => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h (Nat.not_lt_zero m)⟩
  | n + 1, m => by
      rw [downFrom, List.mem_cons, mem_downFrom]
      exact ⟨fun h => h.elim (fun e => e ▸ Nat.lt_succ_self m) Nat.lt_succ_of_lt,
        fun h => Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h)⟩

theorem length_downFrom : ∀ n, (downFrom n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (length_downFrom n)

theorem pairwise_downFrom : ∀ n, (downFrom n).Pairwise (· > ·)
  | 0 => List.Pairwise.nil
  | n + 1 => List.pairwise_cons.mpr ⟨fun _ h => mem_downFrom.mp h, pairwise_downFrom n⟩

/-! ## The pigeonhole principle -/

/-- **The pigeonhole principle** (support; ledger G3.exact): if every member of `W` has a colour in
`A`, and each colour class has at most `M` members, then `W` has at most `|A| · M` members. -/
theorem length_le_of_colourClasses (col : Nat → Nat) (M : Nat) :
    ∀ (A W : List Nat), (∀ w ∈ W, col w ∈ A) →
      (∀ m ∈ A, (W.filter fun w => col w == m).length ≤ M) → W.length ≤ A.length * M
  | [], W, hW, _ => by
      cases W with
      | nil => exact Nat.zero_le _
      | cons w _ => exact absurd (hW w List.mem_cons_self) List.not_mem_nil
  | a :: A, W, hW, hM => by
      have hW' : ∀ w ∈ W.filter (fun w => !(col w == a)), col w ∈ A := fun w hw => by
        obtain ⟨hw, hne⟩ := List.mem_filter.mp hw
        rcases List.mem_cons.mp (hW w hw) with h | h
        · rw [show (col w == a) = true from beq_iff_eq.mpr h] at hne
          exact Bool.noConfusion hne
        · exact h
      have ih := length_le_of_colourClasses col M A _ hW' fun m hm =>
        Nat.le_trans (List.filter_sublist.filter _).length_le (hM m (List.mem_cons_of_mem _ hm))
      have ha := hM a List.mem_cons_self
      have hsplit := length_filter_add_filter_not (fun w => col w == a) W
      rw [List.length_cons, Nat.succ_mul]
      omega

/-- **On a list, a bound holds of every member's size or fails at one** (support; ledger
G3.exact), without choice. -/
theorem forall_le_or_exists_lt (f : Nat → Nat) (N : Nat) :
    ∀ A : List Nat, (∀ m ∈ A, f m ≤ N) ∨ ∃ m ∈ A, N < f m
  | [] => .inl fun _ h => absurd h List.not_mem_nil
  | a :: A => by
      rcases Nat.lt_or_ge N (f a) with ha | ha
      · exact .inr ⟨a, List.mem_cons_self, ha⟩
      · rcases forall_le_or_exists_lt f N A with h | ⟨m, hm, hn⟩
        · exact .inl fun m hm => (List.mem_cons.mp hm).elim (fun e => e ▸ ha) (h m)
        · exact .inr ⟨m, List.mem_cons_of_mem _ hm, hn⟩

/-! ## Ramsey's theorem for triangles -/

/-- **A monochromatic triangle** of the colouring `c` among the members of `W` (support; ledger
G3.exact): `a < b < d` in `W` with `c a b = c a d = c b d`. -/
def MonoTriangle (c : Nat → Nat → Nat) (W : List Nat) : Prop :=
  ∃ a b d, a ∈ W ∧ b ∈ W ∧ d ∈ W ∧ a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d

/-- **The Ramsey bound for triangles with `k` colours** (support; ledger G3.exact): `2` for no
colour, and `(k + 1)(R_k − 1) + 2` for `k + 1` colours. -/
def ramseyBound : Nat → Nat
  | 0 => 2
  | k + 1 => (k + 1) * (ramseyBound k - 1) + 2

/-- **The bound is at least `2`** (support; ledger G3.exact). -/
theorem two_le_ramseyBound : ∀ k, 2 ≤ ramseyBound k
  | 0 => Nat.le_refl _
  | _ + 1 => Nat.le_add_left _ _

/-- **Ramsey's theorem for triangles, on a list** (support; ledger G3.exact): a colouring of the
pairs `a < b` of a decreasing list of at least `ramseyBound k` vertices, with colours in a list of
at most `k` colours, has a monochromatic triangle. By induction on `k`: the first vertex `v`, the
largest, has among the others a colour class `C` (the colour of `(w, v)`) of at least
`ramseyBound (k − 1)` members, by pigeonhole; either two members of `C` have the colour of `C`, and
they close a triangle with `v`, or `C` uses the other colours only. No choice. -/
theorem exists_monoTriangle (c : Nat → Nat → Nat) : ∀ (k : Nat) (A W : List Nat), A.length ≤ k →
    W.Pairwise (· > ·) → ramseyBound k ≤ W.length →
    (∀ a ∈ W, ∀ b ∈ W, a < b → c a b ∈ A) → MonoTriangle c W
  | 0, A, W, hA, hW, hlen, hc => by
      match W, hW, hlen with
      | a :: b :: _, hW, _ =>
          have hba : b < a := (List.pairwise_cons.mp hW).1 b List.mem_cons_self
          have hin := hc b (List.mem_cons_of_mem _ List.mem_cons_self) a List.mem_cons_self hba
          rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hA)] at hin
          exact absurd hin List.not_mem_nil
      | [], _, h => exact absurd h (by simp [ramseyBound])
      | [_], _, h => exact absurd h (by simp [ramseyBound])
  | k + 1, A, W, hA, hW, hlen, hc => by
      match W, hW, hlen, hc with
      | [], _, h, _ =>
          have := two_le_ramseyBound (k + 1)
          exact absurd h (by simp only [List.length_nil]; omega)
      | v :: W', hW, hlen, hc =>
          have hvW : ∀ w ∈ W', w < v := (List.pairwise_cons.mp hW).1
          have hW'p : W'.Pairwise (· > ·) := (List.pairwise_cons.mp hW).2
          have hcol : ∀ w ∈ W', c w v ∈ A := fun w hw =>
            hc w (List.mem_cons_of_mem _ hw) v List.mem_cons_self (hvW w hw)
          rcases forall_le_or_exists_lt (fun m => (W'.filter fun w => c w v == m).length)
              (ramseyBound k - 1) A with
            hall | ⟨m, hmA, hm⟩
          · exfalso
            have hle := length_le_of_colourClasses (fun w => c w v) (ramseyBound k - 1) A W'
              hcol hall
            have hmul := Nat.mul_le_mul_right (ramseyBound k - 1) hA
            have hlen' : (k + 1) * (ramseyBound k - 1) + 2 ≤ W'.length + 1 := hlen
            omega
          · let C := W'.filter fun w => c w v == m
            have hmk : ramseyBound k ≤ C.length := by
              have := two_le_ramseyBound k
              have hm' : ramseyBound k - 1 < C.length := hm
              omega
            have hsub : ∀ {w}, w ∈ C → w ∈ W' := fun hw => (List.mem_filter.mp hw).1
            have hcolC : ∀ {w}, w ∈ C → c w v = m := fun hw =>
              beq_iff_eq.mp (List.mem_filter.mp hw).2
            by_cases hpair : ∃ w ∈ C, ∃ w' ∈ C, w < w' ∧ c w w' = m
            · obtain ⟨w, hw, w', hw', hlt, hww'⟩ := hpair
              exact ⟨w, w', v, List.mem_cons_of_mem _ (hsub hw),
                List.mem_cons_of_mem _ (hsub hw'), List.mem_cons_self, hlt, hvW w' (hsub hw'),
                hww'.trans (hcolC hw).symm, hww'.trans (hcolC hw').symm⟩
            · have hC : ∀ a ∈ C, ∀ b ∈ C, a < b → c a b ∈ A.filter fun x => !(x == m) :=
                fun a ha b hb hab => List.mem_filter.mpr
                  ⟨hc a (List.mem_cons_of_mem _ (hsub ha)) b (List.mem_cons_of_mem _ (hsub hb)) hab,
                    not_beq_of_ne fun he => hpair ⟨a, ha, b, hb, hab, he⟩⟩
              have hlenA := length_filter_ne_lt m A hmA
              obtain ⟨a, b, d, ha, hb, hd, rest⟩ := exists_monoTriangle c k
                (A.filter fun x => !(x == m)) C (by omega)
                (hW'p.sublist List.filter_sublist) hmk hC
              exact ⟨a, b, d, List.mem_cons_of_mem _ (hsub ha), List.mem_cons_of_mem _ (hsub hb),
                List.mem_cons_of_mem _ (hsub hd), rest⟩

/-- **Ramsey's theorem for triangles** (support; ledger G3.exact): every colouring of the pairs
`i < j < ramseyBound k` with colours below `k` has a monochromatic triangle `a < b < d`. No
choice. -/
theorem ramsey_triangle (k : Nat) (c : Nat → Nat → Nat)
    (hc : ∀ i j, i < j → j < ramseyBound k → c i j < k) :
    ∃ a b d, a < b ∧ b < d ∧ d < ramseyBound k ∧ c a b = c a d ∧ c a b = c b d := by
  obtain ⟨a, b, d, -, -, hd, hab, hbd, h₁, h₂⟩ := exists_monoTriangle c k (downFrom k)
    (downFrom (ramseyBound k)) (Nat.le_of_eq (length_downFrom k)) (pairwise_downFrom _)
    (Nat.le_of_eq (length_downFrom _).symm)
    fun a _ b hb hab => mem_downFrom.mpr (hc a b hab (mem_downFrom.mp hb))
  exact ⟨a, b, d, hab, hbd, mem_downFrom.mp hd, h₁, h₂⟩

end Ramsey

end TranscendentalSyntax.MLL.CaseTyped
