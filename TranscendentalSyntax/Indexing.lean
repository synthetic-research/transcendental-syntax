/-!
# Bijections between index types

An explicitly invertible change of index type, independent of
stellarity, graph diagrams and fusion. It preserves no structure, like
`VariablePermutation`, so it is called a bijection rather than an
isomorphism. Used both for quotient transport and for the indexed positions
of a fused star. An injective and surjective map gives one, with a chosen
inverse (`IndexBijection.ofBijective`); the other constructors here give the
inverse explicitly, among them those of sums and subtypes (`IndexBijection.sumMap`,
`sumAssoc`, `sumEmpty`, `subtypeCongr`), and `IndexBijection.finCast`, which
matches `Fin n` with `Fin m` along `n = m` (moved here from
`StagedExecutionExpansion` by #58 record 7540818610). A bijection of a type
onto itself that fixes every element is the identity
(`IndexBijection.eq_identity`, moved here from `DiagramAutomorphisms` by #58
record 7552934197).

Also the pigeonhole principle for `Fin` (`no_injection_fin_succ`), which both
saturation modules use to rule out a strict extension that is an isomorphism,
and its form for any two `Fin`s: an injection `Fin m → Fin n` has `m ≤ n`
(`fin_le_of_injective`).
-/

namespace TranscendentalSyntax.SourceStellar

/-- Explicit bijection without assumptions about cardinal equality. -/
structure IndexBijection (α β : Type) where
  forward : α → β
  backward : β → α
  leftInv : ∀ x, backward (forward x) = x
  rightInv : ∀ y, forward (backward y) = y

namespace IndexBijection

def identity (α : Type) : IndexBijection α α where
  forward := id
  backward := id
  leftInv := by intro x; rfl
  rightInv := by intro x; rfl

def symm {α β : Type} (f : IndexBijection α β) : IndexBijection β α where
  forward := f.backward
  backward := f.forward
  leftInv := f.rightInv
  rightInv := f.leftInv

def trans {α β γ : Type} (f : IndexBijection α β)
    (g : IndexBijection β γ) : IndexBijection α γ where
  forward := g.forward ∘ f.forward
  backward := f.backward ∘ g.backward
  leftInv := by
    intro x
    change f.backward (g.backward (g.forward (f.forward x))) = x
    rw [g.leftInv, f.leftInv]
  rightInv := by
    intro y
    change g.forward (f.forward (f.backward (g.backward y))) = y
    rw [f.rightInv, g.rightInv]

/-- A type exhausted by two distinct elements of `Fin n` is `Fin 2`. -/
def ofTwo {n : Nat} (u v : Fin n) (hne : u ≠ v)
    (hcover : ∀ x : Fin n, x = u ∨ x = v) : IndexBijection (Fin 2) (Fin n) where
  forward := fun w => if w.val = 0 then u else v
  backward := fun x => if x = u then 0 else 1
  leftInv := by
    intro w
    have hw := w.isLt
    by_cases hz : w.val = 0
    · have : w = 0 := Fin.ext hz
      subst this
      simp
    · have : w = 1 := Fin.ext (by omega)
      subst this
      simp [Ne.symm hne]
  rightInv := by
    intro x
    rcases hcover x with hx | hx
    · subst x
      simp
    · subst x
      simp [Ne.symm hne]

/-- `Fin n` with exactly three elements `u`, `v` and `w` is `Fin 3`. -/
def ofThree {n : Nat} (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hcover : ∀ x : Fin n, x = u ∨ x = v ∨ x = w) : IndexBijection (Fin 3) (Fin n) where
  forward := fun i => if i.val = 0 then u else if i.val = 1 then v else w
  backward := fun x => if x = u then 0 else if x = v then 1 else 2
  leftInv := by
    intro i
    have hi := i.isLt
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hcases with h | h | h
    · have : i = 0 := Fin.ext h
      subst this
      simp
    · have : i = 1 := Fin.ext h
      subst this
      simp [Ne.symm huv]
    · have : i = 2 := Fin.ext h
      subst this
      simp [Ne.symm huw, Ne.symm hvw]
  rightInv := by
    intro x
    rcases hcover x with hx | hx | hx
    · subst x
      simp
    · subst x
      simp [Ne.symm huv]
    · subst x
      simp [Ne.symm huw, Ne.symm hvw]

/-- `Fin n` with a single element is `Fin 1`. -/
def ofUnique {n : Nat} (e₀ : Fin n) (hall : ∀ e : Fin n, e = e₀) :
    IndexBijection (Fin 1) (Fin n) where
  forward := fun _ => e₀
  backward := fun _ => 0
  leftInv := by
    intro e
    apply Fin.ext
    have he : e.val < 1 := e.isLt
    omega
  rightInv := fun e => (hall e).symm

/-- The members of a list without repetitions, numbered by their positions. -/
def ofNodup {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) :
    IndexBijection (Fin l.length) {a : α // a ∈ l} where
  forward i := ⟨l[i], List.getElem_mem i.isLt⟩
  backward a := ⟨l.idxOf a.val, List.idxOf_lt_length_of_mem a.property⟩
  leftInv i := Fin.ext (hl.idxOf_getElem i.val i.isLt)
  rightInv a := Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem a.property))

/-- A list without repetitions that contains every element numbers the whole type
by positions. -/
def ofComplete {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (hall : ∀ a, a ∈ l) :
    IndexBijection (Fin l.length) α where
  forward i := l[i]
  backward a := ⟨l.idxOf a, List.idxOf_lt_length_of_mem (hall a)⟩
  leftInv i := Fin.ext (hl.idxOf_getElem i.val i.isLt)
  rightInv a := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hall a))

/-- A **bijection from an injective and surjective map**, with a chosen inverse. -/
noncomputable def ofBijective {α β : Type} (f : α → β)
    (hinj : Function.Injective f) (hsurj : ∀ b, ∃ a, f a = b) : IndexBijection α β where
  forward := f
  backward b := Classical.choose (hsurj b)
  leftInv a := hinj (Classical.choose_spec (hsurj (f a)))
  rightInv b := Classical.choose_spec (hsurj b)

theorem backward_injective {α β : Type} (f : IndexBijection α β) :
    Function.Injective f.backward := fun x y h => by
  rw [← f.rightInv x, ← f.rightInv y, h]

theorem forward_injective {α β : Type} (f : IndexBijection α β) :
    Function.Injective f.forward := fun x y h => by
  rw [← f.leftInv x, ← f.leftInv y, h]

/-- **The sum of two bijections**: the first on the left summand, the second on the right. -/
def sumMap {α β γ δ : Type} (e : IndexBijection α β) (e' : IndexBijection γ δ) :
    IndexBijection (α ⊕ γ) (β ⊕ δ) where
  forward := Sum.map e.forward e'.forward
  backward := Sum.map e.backward e'.backward
  leftInv := by rintro (a | c) <;> simp [e.leftInv, e'.leftInv]
  rightInv := by rintro (b | d) <;> simp [e.rightInv, e'.rightInv]

/-- **The reassociation of a sum of three index types.** -/
def sumAssoc (α β γ : Type) : IndexBijection ((α ⊕ β) ⊕ γ) (α ⊕ (β ⊕ γ)) where
  forward
    | .inl (.inl a) => .inl a
    | .inl (.inr b) => .inr (.inl b)
    | .inr c => .inr (.inr c)
  backward
    | .inl a => .inl (.inl a)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr c) => .inr c
  leftInv := by rintro ((a | b) | c) <;> rfl
  rightInv := by rintro (a | (b | c)) <;> rfl

/-- **An index type and its sum with the empty type.** -/
def sumEmpty (α : Type) : IndexBijection α (α ⊕ Empty) where
  forward := Sum.inl
  backward
    | .inl a => a
    | .inr e => e.elim
  leftInv _ := rfl
  rightInv := by
    rintro (a | e)
    · rfl
    · exact e.elim

/-- **The subtypes of two equivalent predicates.** -/
def subtypeCongr {α : Type} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    IndexBijection {a // P a} {a // Q a} where
  forward x := ⟨x.val, (h x.val).mp x.property⟩
  backward y := ⟨y.val, (h y.val).mpr y.property⟩
  leftInv _ := rfl
  rightInv _ := rfl

end IndexBijection

/-- **A bijection of a type onto itself that fixes every element is the identity**: its
inverse fixes every element too. -/
theorem IndexBijection.eq_identity {α : Type} (f : IndexBijection α α) (h : ∀ x, f.forward x = x) :
    f = IndexBijection.identity α := by
  cases f with
  | mk forward backward leftInv rightInv =>
      have hf : forward = id := funext h
      subst hf
      have hb : backward = id := funext leftInv
      subst hb
      rfl

/-- Every element of every member of a finite family, listed member by member:
`⟨0, 0⟩, …, ⟨0, n 0 - 1⟩, ⟨1, 0⟩, …`. -/
def sigmaList {m : Nat} (n : Fin m → Nat) : List (Σ i : Fin m, Fin (n i)) :=
  (List.finRange m).flatMap fun i => (List.finRange (n i)).map fun a => ⟨i, a⟩

theorem mem_sigmaList {m : Nat} (n : Fin m → Nat) (x : Σ i : Fin m, Fin (n i)) :
    x ∈ sigmaList n := by
  obtain ⟨i, a⟩ := x
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩⟩

private theorem fst_of_mem {m : Nat} {n : Fin m → Nat} {i : Fin m}
    {x : Σ i : Fin m, Fin (n i)} (h : x ∈ (List.finRange (n i)).map fun a => ⟨i, a⟩) :
    x.1 = i := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
  rfl

theorem sigmaList_nodup {m : Nat} (n : Fin m → Nat) : (sigmaList n).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · refine List.Pairwise.map (fun a => (⟨i, a⟩ : Σ i : Fin m, Fin (n i))) ?_
      (List.nodup_finRange (n i))
    intro a b hab h
    exact hab (eq_of_heq (Sigma.mk.inj h).2)
  · refine (List.nodup_finRange m).imp ?_
    intro i j hij x hx y hy hxy
    exact hij ((fst_of_mem hx).symm.trans ((congrArg Sigma.fst hxy).trans (fst_of_mem hy)))

/-- Pigeonhole principle for `Fin`, using only Lean core arithmetic. -/
theorem no_injection_fin_succ :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), Function.Injective f → False
  | 0, f, _ => Fin.elim0 (f 0)
  | n + 1, f, hf => by
    let a := f (Fin.last (n + 1))
    have hne : ∀ i : Fin (n + 1), (f i.castSucc).val ≠ a.val := by
      intro i h
      have hcast := congrArg Fin.val (hf (Fin.ext h))
      simp at hcast
      omega
    let g : Fin (n + 1) → Fin n := fun i =>
      if h : (f i.castSucc).val < a.val then
        ⟨(f i.castSucc).val, by have := a.isLt; omega⟩
      else
        ⟨(f i.castSucc).val - 1, by
          have := (f i.castSucc).isLt; have := hne i; omega⟩
    apply no_injection_fin_succ n g
    intro i j hij
    have hi := hne i
    have hj := hne j
    have hval : (f i.castSucc).val = (f j.castSucc).val := by
      simp only [g] at hij
      split at hij <;> split at hij <;>
        simp only [Fin.mk.injEq] at hij <;> omega
    have hcs := congrArg Fin.val (hf (Fin.ext hval))
    simp at hcs
    exact Fin.ext hcs

/-- **An injection from `Fin m` to `Fin n` has `m ≤ n`.** -/
theorem fin_le_of_injective {m n : Nat} (f : Fin m → Fin n) (hf : Function.Injective f) :
    m ≤ n := by
  by_cases h : m ≤ n
  · exact h
  · have hle : n + 1 ≤ m := by omega
    exact (no_injection_fin_succ n (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)
      fun i j hij => Fin.ext (by
        have h := congrArg Fin.val (hf hij)
        exact h)).elim

/-! ## Matching `Fin n` with `Fin m` -/

/-- **`Fin n` and `Fin m` matched by `Fin.cast`**, for `n = m`: for example, the positions
of two stars with as many rays. -/
def IndexBijection.finCast {n m : Nat} (h : n = m) : IndexBijection (Fin n) (Fin m) where
  forward := Fin.cast h
  backward := Fin.cast h.symm
  leftInv _ := rfl
  rightInv _ := rfl

end TranscendentalSyntax.SourceStellar
