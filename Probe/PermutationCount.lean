import TranscendentalSyntax.CyclicCovers

/-!
# Research probe (#58, C3): counting permutations, for Q's Theorem 1

**Never merged into main.** Part of the probe of review 29 on the R00 product and duplication
obstructions, branch `research/c3-r00-obstructions`.

Pure counting, with no constellation, for the two bounds of Q's Theorem 1 (`Probe.ProductObstruction`):
- **the factorial** `fact` (core Lean has none);
- **the permutations of a list** (`allPerms`), by inserting the head everywhere in the permutations
  of the tail: its members are exactly the permutations (`mem_allPerms`), there are `fact l.length`
  of them (`length_allPerms`), and none repeats when `l` has no repetition (`nodup_allPerms`);
- **factorials outgrow shifted factorials**: for every `m`, `(N + m)! < N!²` for all large `N`
  (`exists_fact_add_lt_sq`), by a doubling argument from `N = 2m + 1`;
- **the pigeonhole principle for squares** (`not_injective_sq`): with an injection `Fin a → S` and
  one `T → Fin b`, and `b < a²`, no map `S × S → T` is injective.
-/

namespace TranscendentalSyntax.MLL.R00Obstructions

/-! ## The factorial -/

/-- **The factorial**, `n! = 1 · 2 ⋯ n`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-! ## The permutations of a list -/

section Perms

variable {α : Type}

/-- **`a` inserted at every position of `l`**, from the front. -/
def insertEverywhere (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insertEverywhere a l).map (b :: ·)

theorem length_insertEverywhere (a : α) :
    ∀ l : List α, (insertEverywhere a l).length = l.length + 1
  | [] => rfl
  | b :: l => by simp [insertEverywhere, length_insertEverywhere a l]

theorem mem_insertEverywhere {a : α} {l s : List α} :
    s ∈ insertEverywhere a l ↔ ∃ l₁ l₂, l = l₁ ++ l₂ ∧ s = l₁ ++ a :: l₂ := by
  induction l generalizing s with
  | nil =>
      simp only [insertEverywhere, List.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨[], [], rfl, rfl⟩
      · rintro ⟨l₁, l₂, h, rfl⟩
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
        rfl
  | cons b l ih =>
      simp only [insertEverywhere, List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨[], b :: l, rfl, rfl⟩
        · obtain ⟨l₁, l₂, rfl, rfl⟩ := ih.mp ht
          exact ⟨b :: l₁, l₂, rfl, rfl⟩
      · rintro ⟨l₁, l₂, h, rfl⟩
        rcases List.cons_eq_append_iff.mp h with ⟨rfl, rfl⟩ | ⟨l₁', rfl, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨l₁' ++ a :: l₂, ih.mpr ⟨l₁', l₂, rfl, rfl⟩, rfl⟩

/-- **The permutations of `l`**: the head inserted everywhere in the permutations of the tail. -/
def allPerms : List α → List (List α)
  | [] => [[]]
  | a :: l => (allPerms l).flatMap (insertEverywhere a)

/-- **Its members are exactly the permutations of `l`.** -/
theorem mem_allPerms {l s : List α} : s ∈ allPerms l ↔ s.Perm l := by
  induction l generalizing s with
  | nil =>
      simp only [allPerms, List.mem_singleton]
      exact ⟨fun h => h ▸ List.Perm.refl _, fun h => List.perm_nil.mp h⟩
  | cons a l ih =>
      simp only [allPerms, List.mem_flatMap]
      constructor
      · rintro ⟨t, ht, hs⟩
        obtain ⟨l₁, l₂, rfl, rfl⟩ := mem_insertEverywhere.mp hs
        exact List.perm_middle.trans ((ih.mp ht).cons a)
      · intro h
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (h.symm.subset List.mem_cons_self)
        exact ⟨l₁ ++ l₂, ih.mpr (List.perm_middle.symm.trans h).cons_inv,
          mem_insertEverywhere.mpr ⟨l₁, l₂, rfl, rfl⟩⟩

theorem length_of_mem_allPerms {l s : List α} (h : s ∈ allPerms l) : s.length = l.length :=
  (mem_allPerms.mp h).length_eq

theorem length_flatMap_const {β : Type} {f : α → List β} {k : Nat} :
    ∀ {L : List α}, (∀ x ∈ L, (f x).length = k) → (L.flatMap f).length = L.length * k
  | [], _ => by simp
  | x :: L, h => by
      rw [List.flatMap_cons, List.length_append, h x List.mem_cons_self,
        length_flatMap_const fun y hy => h y (List.mem_cons_of_mem x hy), List.length_cons,
        Nat.succ_mul, Nat.add_comm]

/-- **There are `l.length!` of them.** -/
theorem length_allPerms : ∀ l : List α, (allPerms l).length = fact l.length
  | [] => rfl
  | a :: l => by
      rw [allPerms, length_flatMap_const (k := l.length + 1) fun s hs => by
        rw [length_insertEverywhere, length_of_mem_allPerms hs], length_allPerms l,
        List.length_cons, fact_succ, Nat.mul_comm]

theorem nodup_map_of_injective {β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
      obtain ⟨hx, hl⟩ := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_map_of_injective hf hl⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
      exact hx (hf y x e ▸ hy)

theorem nodup_insertEverywhere {a : α} : ∀ {l : List α}, a ∉ l → (insertEverywhere a l).Nodup
  | [], _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | b :: l, h => by
      have hb : a ≠ b := fun e => h (e ▸ List.mem_cons_self)
      have hl : a ∉ l := fun h' => h (List.mem_cons_of_mem b h')
      refine List.nodup_cons.mpr ⟨fun hm => ?_,
        nodup_map_of_injective (fun s t e => (List.cons.inj e).2) (nodup_insertEverywhere hl)⟩
      obtain ⟨t, -, ht⟩ := List.mem_map.mp hm
      exact hb (List.cons.inj ht).1.symm

theorem erase_of_mem_insertEverywhere [DecidableEq α] {a : α} {l s : List α} (ha : a ∉ l)
    (h : s ∈ insertEverywhere a l) : s.erase a = l := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ := mem_insertEverywhere.mp h
  have h₁ : a ∉ l₁ := fun h' => ha (List.mem_append_left l₂ h')
  rw [List.erase_append_right _ h₁, List.erase_cons_head]

theorem nodup_flatMap_of {β : Type} {f : α → List β} :
    ∀ {L : List α}, L.Nodup → (∀ x ∈ L, (f x).Nodup) →
      (∀ x ∈ L, ∀ y ∈ L, ∀ z, z ∈ f x → z ∈ f y → x = y) → (L.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: L, hL, h₁, h₂ => by
      obtain ⟨hx, hL'⟩ := List.nodup_cons.mp hL
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨h₁ x List.mem_cons_self,
        nodup_flatMap_of hL' (fun y hy => h₁ y (List.mem_cons_of_mem x hy))
          (fun y hy y' hy' z hz hz' => h₂ y (List.mem_cons_of_mem x hy) y'
            (List.mem_cons_of_mem x hy') z hz hz'), ?_⟩
      intro u hu v hv e
      subst e
      obtain ⟨y, hy, hv'⟩ := List.mem_flatMap.mp hv
      exact hx ((h₂ x List.mem_cons_self y (List.mem_cons_of_mem x hy) u hu hv') ▸ hy)

/-- **None repeats**, when `l` has no repetition: an insertion of `a` is read back by erasing it. -/
theorem nodup_allPerms : ∀ {l : List α}, l.Nodup → (allPerms l).Nodup
  | [], _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | a :: l, h => by
      classical
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
      have hnot : ∀ s ∈ allPerms l, a ∉ s := fun s hs hs' =>
        ha ((mem_allPerms.mp hs).subset hs')
      refine nodup_flatMap_of (nodup_allPerms hl)
        (fun s hs => nodup_insertEverywhere (hnot s hs)) ?_
      intro s hs t ht u hu hu'
      rw [← erase_of_mem_insertEverywhere (hnot s hs) hu,
        erase_of_mem_insertEverywhere (hnot t ht) hu']

/-- **The members of a list inject into its positions.** -/
theorem exists_injective_fin_of_mem (M : List α) :
    ∃ g : {s // s ∈ M} → Fin M.length, Function.Injective g := by
  classical
  refine ⟨fun s => ⟨M.idxOf s.1, List.idxOf_lt_length_of_mem s.2⟩, ?_⟩
  intro s t h
  have e : M.idxOf s.1 = M.idxOf t.1 := congrArg Fin.val h
  have hs := List.getElem_idxOf (List.idxOf_lt_length_of_mem s.2)
  have ht := List.getElem_idxOf (List.idxOf_lt_length_of_mem t.2)
  apply Subtype.ext
  rw [← hs, ← ht]
  simp only [e]

/-- **The positions of a list with no repetition inject into its members.** -/
theorem exists_injective_of_nodup {M : List α} (h : M.Nodup) :
    ∃ g : Fin M.length → {s // s ∈ M}, Function.Injective g :=
  ⟨fun k => ⟨M[k], List.getElem_mem _⟩, fun k k' e =>
    Fin.ext ((List.Nodup.getElem_inj h).mp (congrArg Subtype.val e))⟩

end Perms

/-! ## Factorials outgrow shifted factorials -/

section Growth

theorem two_mul_le_sq {n m : Nat} (h : 2 * m + 1 ≤ n) : 2 * (n + m + 1) ≤ (n + 1) * (n + 1) := by
  have h₁ : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have h₂ := Nat.le_mul_self n
  rw [h₁]
  generalize n * n = q at h₂
  omega

/-- **The doubling**: from `N₂ = 2m + 1` on, `N!² / (N + m)!` at least doubles at each step, in
cross-multiplied form. -/
theorem fact_doubling (m k : Nat) :
    2 ^ k * (fact (2 * m + 1) * fact (2 * m + 1)) * fact (2 * m + 1 + k + m) ≤
      fact (2 * m + 1 + k) * fact (2 * m + 1 + k) * fact (2 * m + 1 + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hn := two_mul_le_sq (n := 2 * m + 1 + k) (m := m) (by omega)
      have hE : fact (2 * m + 1 + (k + 1) + m) =
          (2 * m + 1 + k + m + 1) * fact (2 * m + 1 + k + m) := by
        rw [show 2 * m + 1 + (k + 1) + m = (2 * m + 1 + k + m) + 1 by omega, fact_succ]
      have hD : fact (2 * m + 1 + (k + 1)) = (2 * m + 1 + k + 1) * fact (2 * m + 1 + k) := by
        rw [show 2 * m + 1 + (k + 1) = (2 * m + 1 + k) + 1 by omega, fact_succ]
      rw [hE, hD, Nat.pow_succ]
      generalize 2 * m + 1 + k = n at hn ih
      generalize fact (2 * m + 1) * fact (2 * m + 1) = D₀ at ih ⊢
      generalize fact (n + m) = E at ih ⊢
      generalize fact n = F at ih ⊢
      generalize fact (2 * m + 1 + m) = E₀ at ih ⊢
      -- `2 ^ k * 2 * D₀ * ((n + m + 1) * E) ≤ (n + 1) * F * ((n + 1) * F) * E₀`
      calc 2 ^ k * 2 * D₀ * ((n + m + 1) * E)
          = (2 * (n + m + 1)) * (2 ^ k * D₀ * E) := by ac_rfl
        _ ≤ ((n + 1) * (n + 1)) * (F * F * E₀) := Nat.mul_le_mul hn ih
        _ = (n + 1) * F * ((n + 1) * F) * E₀ := by ac_rfl

/-- **Factorials outgrow shifted factorials**: for every `m`, `(N + m)! < N!²` for all large `N`. -/
theorem exists_fact_add_lt_sq (m : Nat) :
    ∃ N₀, ∀ N, N₀ ≤ N → fact (N + m) < fact N * fact N := by
  refine ⟨2 * m + 1 + fact (2 * m + 1 + m), fun N hN => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = 2 * m + 1 + k := ⟨N - (2 * m + 1), by omega⟩
  have hk : fact (2 * m + 1 + m) < 2 ^ k :=
    Nat.lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := k))
  have hd := fact_doubling m k
  have hD₀ : 1 ≤ fact (2 * m + 1) * fact (2 * m + 1) :=
    Nat.mul_pos (fact_pos _) (fact_pos _)
  have hE : 0 < fact (2 * m + 1 + k + m) := fact_pos _
  generalize fact (2 * m + 1) * fact (2 * m + 1) = D₀ at hd hD₀
  generalize fact (2 * m + 1 + k + m) = E at hd hE ⊢
  generalize fact (2 * m + 1 + k) = F at hd ⊢
  generalize fact (2 * m + 1 + m) = E₀ at hd hk
  -- `2^k * D₀ * E ≤ F * F * E₀`, `E₀ < 2^k`, `1 ≤ D₀`: so `E < F * F`
  apply Nat.lt_of_not_le
  intro hle
  have h₁ : 2 ^ k * E ≤ 2 ^ k * D₀ * E := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left E hD₀)
  have h₂ : F * F * E₀ ≤ E * E₀ := Nat.mul_le_mul_right _ hle
  have h₃ : E * E₀ < E * 2 ^ k := Nat.mul_lt_mul_of_pos_left hk hE
  have h₄ := Nat.le_trans h₁ (Nat.le_trans hd h₂)
  rw [Nat.mul_comm (2 ^ k) E] at h₄
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h₄ h₃)

end Growth

/-! ## The pigeonhole principle for squares -/

section Pigeonhole

/-- **`Fin (a * a)` into pairs**, injectively: `k ↦ (k / a, k % a)`. -/
theorem exists_injective_fin_sq (a : Nat) :
    ∃ f : Fin (a * a) → Fin a × Fin a, Function.Injective f := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨fun k => absurd k.isLt (by simp), fun k => absurd k.isLt (by simp)⟩
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    refine ⟨fun k => (⟨k.val / a, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨k.val % a, Nat.mod_lt _ hpos⟩),
      fun k k' h => ?_⟩
    have h₁ : k.val / a = k'.val / a := congrArg (fun p => p.1.val) h
    have h₂ : k.val % a = k'.val % a := congrArg (fun p => p.2.val) h
    apply Fin.ext
    rw [← Nat.div_add_mod k.val a, ← Nat.div_add_mod k'.val a, h₁, h₂]

/-- **The pigeonhole principle for squares**: if `S` has `a` distinct elements, `T` at most `b`,
and `b < a²`, then no map `S × S → T` is injective. -/
theorem not_injective_sq {S T : Type} {a b : Nat} (hS : ∃ f : Fin a → S, Function.Injective f)
    (hT : ∃ g : T → Fin b, Function.Injective g) (hab : b < a * a) :
    ¬ ∃ h : S × S → T, Function.Injective h := by
  rintro ⟨h, hh⟩
  obtain ⟨f, hf⟩ := hS
  obtain ⟨g, hg⟩ := hT
  obtain ⟨e, he⟩ := exists_injective_fin_sq a
  have := SourceStellar.fin_le_of_injective (fun k => g (h (f (e k).1, f (e k).2))) (by
    intro k k' hk
    apply he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hh (hg hk))
    exact Prod.ext (hf h₁) (hf h₂))
  omega

end Pigeonhole

end TranscendentalSyntax.MLL.R00Obstructions
