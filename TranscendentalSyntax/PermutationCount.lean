import TranscendentalSyntax.Indexing

/-!
# Counting permutations

Counting with no semantics, for the two bounds of Q's Theorem 1 and for N2 (#58, C3, review 29):

- **The factorial** (`factorial`, `factorial_succ`, `factorial_pos`): `n! = 1 · 2 ⋯ n`, by
  recursion from `0! = 1`.
- **The permutations of a list** (`allPerms`): the head inserted at every position
  (`insertEverywhere`) of every permutation of the tail.
  - Its members are exactly the permutations of `l`, in the sense of core's `List.Perm`
    (`mem_allPerms`).
  - There are `l.length!` of them (`length_allPerms`). An insertion into a list of length `n` has
    `n + 1` results (`length_insertEverywhere`), and a list whose members all have length `k`
    flattens to its length times `k` (`length_flatMap_const`).
  - None repeats when `l` has no repetition (`nodup_allPerms`). The insertions of `a` into one list
    without `a` are pairwise different (`nodup_insertEverywhere`), and erasing `a` reads back the
    list it was inserted into (`erase_of_mem_insertEverywhere`), so insertions into different lists
    differ (`nodup_flatMap_of`, with `nodup_map_of_injective`).
- **Factorials outgrow shifted factorials** (`exists_factorial_add_lt_sq`): for every `m`,
  `(N + m)! < N! · N!` for all large `N`. From `N = 2m + 1` on, `N!² / (N + m)!` at least doubles
  at each step (`factorial_doubling`, in cross-multiplied form, through `two_mul_le_sq`).
- **The pigeonhole principle for squares** (`not_injective_sq`): if `Fin a` injects into `S`, `T`
  injects into `Fin b`, and `b < a * a`, then no map `S × S → T` is injective. `Fin (a * a)` injects
  into `Fin a × Fin a` (`exists_injective_fin_sq`), and an injection `Fin m → Fin n` has `m ≤ n`
  (`SourceStellar.fin_le_of_injective`, from `Indexing`, this module's one import).
- **The members of a list, against its positions**: they inject into its positions
  (`exists_injective_fin_of_mem`), and the positions of a list with no repetition inject into its
  members (`exists_injective_of_nodup`). These are the two hypotheses of `not_injective_sq`, for
  the members of lists.

**Headline theorems** (the public API): `exists_factorial_add_lt_sq`, `not_injective_sq`,
`mem_allPerms`, `length_allPerms` and `nodup_allPerms`, with the two definitions they are stated
with, `factorial` and `allPerms`. The other declarations are their proof machinery. As the
promotion's rename map files them, they stay public, in this module's own namespace
`TranscendentalSyntax.PermutationCount`. Three of them are also used elsewhere:
- `nodup_map_of_injective` is the library's canonical form of its statement, by which
  `MLL.ProofLikeStructure.nodup_map_of_inj` is proved;
- `exists_injective_fin_of_mem` is used by Q's Theorem 1 and N2;
- `exists_injective_of_nodup` is used by Q's Theorem 1.

**Hypotheses.** Every type is in `Type`. The headlines assume exactly the following:
- `exists_factorial_add_lt_sq`: nothing, for every `m : Nat`;
- `not_injective_sq`: an injection `Fin a → S`, an injection `T → Fin b`, and `b < a * a`;
- `mem_allPerms` and `length_allPerms`: nothing;
- `nodup_allPerms`: `l.Nodup`, with no decidable equality, since the proof is classical.

The machinery assumes exactly the following:
- `factorial_succ`, `factorial_pos`, `factorial_doubling`, `length_insertEverywhere`,
  `mem_insertEverywhere`, `exists_injective_fin_of_mem` and `exists_injective_fin_sq`: nothing;
- `length_of_mem_allPerms`: `s ∈ allPerms l`;
- `length_flatMap_const`: `(f x).length = k` for every member `x` of `L`;
- `nodup_map_of_injective`: `f` injective, as `∀ x y, f x = f y → x = y`, and `l.Nodup`;
- `nodup_insertEverywhere`: `a ∉ l`;
- `erase_of_mem_insertEverywhere`: `DecidableEq α`, `a ∉ l` and `s ∈ insertEverywhere a l`;
- `nodup_flatMap_of`: `L.Nodup`, `(f x).Nodup` for every member `x` of `L`, and that two members of
  `L` whose images share an element are equal;
- `exists_injective_of_nodup`: `M.Nodup`;
- `two_mul_le_sq`: `2 * m + 1 ≤ n`.

**Its place.** Public theory (role P) in the main library: pure counting, with no semantics (#58,
C3; review 32's promotion package, PR G4). It serves Q's Theorem 1 and N2, the localised stellar
model's obstructions to binary products and to uniform duplicators. Both are later PRs, in
`Experiments`. Q's Theorem 1 uses the factorial, the permutations, the growth of factorials and the
pigeonhole principle, and N2 uses `exists_injective_fin_of_mem`. The mathematics is standard, and
no source result is formalised here. No `hMGU`.

**What is not claimed.**
- Nothing about stars, constellations, execution or the localised stellar model. Q's Theorem 1 and
  N2 are not stated here.
- `allPerms` lists the permutations in the order of its definition. That order is not claimed to be
  canonical, and the list is not compared with any other enumeration of permutations.
- The threshold of `exists_factorial_add_lt_sq` is existential. The proof takes
  `2m + 1 + (3m + 1)!`, far from the least one, and the statement does not record it.
- Sizes are given by injections from and into `Fin`, as Q's Theorem 1 uses them. There are no
  cardinalities, `Fintype` or `Finset`.
- The types are in `Type`, not in an arbitrary universe, as on the research branch.

**Records** (#58). issuecomment-7227273746 is agent L3's phase 1 of review 29's third priority:
Q's Theorem 1 proved, with these counts. `#print axioms` gives `propext` and `Quot.sound` for the
growth theorem. issuecomment-7228250117 is its phase 2, N2 proved, with this file unchanged.

**Changes from the research proofs.** The probe `Probe/PermutationCount.lean` of branch
`research/c3-r00-obstructions` at 3af604e (blob 6ad5acb, unchanged since a92f00a), whole: its 23
declarations, with statements and proofs unchanged but for two things.
- The namespace is `TranscendentalSyntax.PermutationCount`, for the probe's
  `TranscendentalSyntax.MLL.R00Obstructions`.
- The factorial's five names are `factorial`, `factorial_succ`, `factorial_pos`,
  `factorial_doubling` and `exists_factorial_add_lt_sq`, for the probe's `fact`, `fact_succ`,
  `fact_pos`, `fact_doubling` and `exists_fact_add_lt_sq`.

The probe imports `CyclicCovers` for one declaration, `SourceStellar.fin_le_of_injective`. That
lemma has since moved, unchanged, to the import-free `Indexing`, which is this module's one import.

Neither the library nor core Lean (v4.35.0, `Init` and `Std`) has a factorial or an enumeration of
permutations. One declaration restated a library one: `MLL.ProofLikeStructure.nodup_map_of_inj`
has the statement of `nodup_map_of_injective`, up to the names of bound variables, and core has no
lemma of that statement in any form. `nodup_map_of_injective` is now the library's canonical form.
`ProofLikeStructure` imports this module, and its `nodup_map_of_inj` keeps its name and statement,
with the canonical lemma as its proof. No other theorem here has a library theorem's statement. The
header is new.
-/

namespace TranscendentalSyntax.PermutationCount

/-! ## The factorial -/

/-- **The factorial**, `n! = 1 · 2 ⋯ n`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := rfl

theorem factorial_pos : ∀ n, 0 < factorial n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factorial_pos n)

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
theorem length_allPerms : ∀ l : List α, (allPerms l).length = factorial l.length
  | [] => rfl
  | a :: l => by
      rw [allPerms, length_flatMap_const (k := l.length + 1) fun s hs => by
        rw [length_insertEverywhere, length_of_mem_allPerms hs], length_allPerms l,
        List.length_cons, factorial_succ, Nat.mul_comm]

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
theorem factorial_doubling (m k : Nat) :
    2 ^ k * (factorial (2 * m + 1) * factorial (2 * m + 1)) * factorial (2 * m + 1 + k + m) ≤
      factorial (2 * m + 1 + k) * factorial (2 * m + 1 + k) * factorial (2 * m + 1 + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hn := two_mul_le_sq (n := 2 * m + 1 + k) (m := m) (by omega)
      have hE : factorial (2 * m + 1 + (k + 1) + m) =
          (2 * m + 1 + k + m + 1) * factorial (2 * m + 1 + k + m) := by
        rw [show 2 * m + 1 + (k + 1) + m = (2 * m + 1 + k + m) + 1 by omega, factorial_succ]
      have hD : factorial (2 * m + 1 + (k + 1)) = (2 * m + 1 + k + 1) * factorial (2 * m + 1 + k) := by
        rw [show 2 * m + 1 + (k + 1) = (2 * m + 1 + k) + 1 by omega, factorial_succ]
      rw [hE, hD, Nat.pow_succ]
      generalize 2 * m + 1 + k = n at hn ih
      generalize factorial (2 * m + 1) * factorial (2 * m + 1) = D₀ at ih ⊢
      generalize factorial (n + m) = E at ih ⊢
      generalize factorial n = F at ih ⊢
      generalize factorial (2 * m + 1 + m) = E₀ at ih ⊢
      -- `2 ^ k * 2 * D₀ * ((n + m + 1) * E) ≤ (n + 1) * F * ((n + 1) * F) * E₀`
      calc 2 ^ k * 2 * D₀ * ((n + m + 1) * E)
          = (2 * (n + m + 1)) * (2 ^ k * D₀ * E) := by ac_rfl
        _ ≤ ((n + 1) * (n + 1)) * (F * F * E₀) := Nat.mul_le_mul hn ih
        _ = (n + 1) * F * ((n + 1) * F) * E₀ := by ac_rfl

/-- **Factorials outgrow shifted factorials**: for every `m`, `(N + m)! < N!²` for all large `N`. -/
theorem exists_factorial_add_lt_sq (m : Nat) :
    ∃ N₀, ∀ N, N₀ ≤ N → factorial (N + m) < factorial N * factorial N := by
  refine ⟨2 * m + 1 + factorial (2 * m + 1 + m), fun N hN => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, N = 2 * m + 1 + k := ⟨N - (2 * m + 1), by omega⟩
  have hk : factorial (2 * m + 1 + m) < 2 ^ k :=
    Nat.lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := k))
  have hd := factorial_doubling m k
  have hD₀ : 1 ≤ factorial (2 * m + 1) * factorial (2 * m + 1) :=
    Nat.mul_pos (factorial_pos _) (factorial_pos _)
  have hE : 0 < factorial (2 * m + 1 + k + m) := factorial_pos _
  generalize factorial (2 * m + 1) * factorial (2 * m + 1) = D₀ at hd hD₀
  generalize factorial (2 * m + 1 + k + m) = E at hd hE ⊢
  generalize factorial (2 * m + 1 + k) = F at hd ⊢
  generalize factorial (2 * m + 1 + m) = E₀ at hd hk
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

end TranscendentalSyntax.PermutationCount
