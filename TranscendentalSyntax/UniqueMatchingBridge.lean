import TranscendentalSyntax.DerivationCorrectness

/-!
# A matching with no alternating cycle has a bridge in it

Graph theory for the general splitting lemma of #58's C3 sequentialisation gate
(`SplittingTensor`). Nothing here mentions formulas, placements or the semantics: the vertices are
any type with decidable equality.

**The setting.** Two finite edge lists on the same vertices, the **red** edges `red` and the
**blue** edges `blue`. The red edges form a matching (`IsMatching`: no vertex is the end of two red
edges, nor both ends of one); a vertex no red edge touches has at most one blue edge (`Pendant`).
An **alternating cycle** (`AltCycle`) is a nonempty list of red edges, each in a chosen
orientation, through pairwise distinct vertices, each joined to the next, and the last to the
first, by a blue edge: red and blue alternate around it. Blue edges may be repeated and may join
the two ends of a red edge, so a red edge with a blue edge parallel to it is an alternating cycle
of length two.

**The theorem** (`exists_bridge`): if the red edges form a matching, the unmatched vertices are
pendant, there is no alternating cycle and there is a red edge, then some red edge `f` is a
**bridge**: its ends are not joined by a path of the other edges (`Adj red blue f`). This is
Kotzig's theorem on graphs with a unique perfect matching (a perfect matching is unique exactly
when it has no alternating cycle), with pendant unmatched vertices allowed.

**The proof**, by induction on the number of red edges.
- Take an alternating path (`AltPath`) that cannot be extended at its first vertex `x₀`
  (`exists_front_maximal`): every matched blue neighbour of `x₀` lies on it.
- A blue edge from `x₀` to the second end of a red edge of the path closes an alternating cycle.
  A blue edge from `x₀` to the first end of a later red edge closes a **blossom**: the red edges
  before it, `Q₁`, and the vertex `b` they lead to.
- With no blossom, the blue neighbours of `x₀` are `x₀` itself or pendant, and the first red edge
  is a bridge (`bridge_of_pendant_neighbours`).
- With a blossom, contract it onto `b` (`Blossom.proj`, `Blossom.cRed`, `Blossom.cBlue`): drop the
  red edges of `Q₁`, and send the blue edges along the map that takes the vertices of `Q₁` to `b`.
  The contracted graph has fewer red edges and no alternating cycle (`Blossom.noAlt`): one through
  `b` is lifted by an alternating path inside the blossom from `b` to the vertex the blue edge
  really leaves from (`Blossom.inner`, `Blossom.lift_core`). A red bridge of the contracted graph is
  one of the original (`Blossom.bridge`), since a path maps to a path.

**Not claimed.** Nothing about proof structures here; the use in sequentialisation is
`SplittingTensor`'s. No source item states this theorem: it is the graph theory behind the
classical splitting lemma (a terminal ⊗ is splitting exactly when its two premises' ports are
joined only through it), not ES2022 Thms 4.25 or 4.26.
-/

namespace TranscendentalSyntax.MLL

namespace UniqueMatching

variable {V : Type}

/-! ## Ends, matchings and adjacency -/

/-- **The ends of a list of edges**, in order. -/
def ends (E : List (V × V)) : List V := E.flatMap fun e => [e.1, e.2]

theorem ends_cons (e : V × V) (E : List (V × V)) : ends (e :: E) = e.1 :: e.2 :: ends E := rfl

theorem ends_append (E F : List (V × V)) : ends (E ++ F) = ends E ++ ends F :=
  List.flatMap_append

theorem mem_ends {E : List (V × V)} {x : V} : x ∈ ends E ↔ ∃ e ∈ E, x = e.1 ∨ x = e.2 := by
  simp [ends, List.mem_flatMap]

theorem ends_revswap : ∀ E : List (V × V), ends (E.map Prod.swap).reverse = (ends E).reverse
  | [] => rfl
  | e :: E => by
      simp only [List.map_cons, List.reverse_cons, ends_append, ends_revswap E, ends_cons]
      simp [ends]

theorem ends_perm_of_perm {E F : List (V × V)} (h : E.Perm F) : (ends E).Perm (ends F) :=
  h.flatMap_right _

/-- **The red edges form a matching**: their ends are pairwise distinct. -/
def IsMatching (red : List (V × V)) : Prop := (ends red).Nodup

/-- **`e` is a red edge in one of its two orientations.** -/
def RedMem (red : List (V × V)) (e : V × V) : Prop := e ∈ red ∨ e.swap ∈ red

/-- **A blue edge joins `x` and `y`**, in either direction. -/
def BlueAdj (blue : List (V × V)) (x y : V) : Prop := (x, y) ∈ blue ∨ (y, x) ∈ blue

theorem BlueAdj.symm {blue : List (V × V)} {x y : V} (h : BlueAdj blue x y) : BlueAdj blue y x :=
  Or.symm h

theorem RedMem.swap {red : List (V × V)} {e : V × V} (h : RedMem red e) : RedMem red e.swap := by
  rcases h with h | h
  · exact .inr (by simpa using h)
  · exact .inl h

/-- **The red edge through a vertex is unique**: two red edges sharing an end are equal. -/
theorem IsMatching.eq_of_share : ∀ {red : List (V × V)}, IsMatching red → ∀ {e f : V × V} {x : V},
    e ∈ red → f ∈ red → (x = e.1 ∨ x = e.2) → (x = f.1 ∨ x = f.2) → e = f
  | [], _, _, _, _, he, _, _, _ => absurd he List.not_mem_nil
  | a :: red, h, e, f, x, he, hf, hxe, hxf => by
      unfold IsMatching at h
      rw [ends_cons] at h
      simp only [List.nodup_cons, List.mem_cons, not_or] at h
      obtain ⟨⟨h₁, h₁'⟩, h₂, h₃⟩ := h
      have out : ∀ g ∈ red, (x = g.1 ∨ x = g.2) → (x = a.1 ∨ x = a.2) → False :=
        fun g hg hxg hxa => by
          have : x ∈ ends red := mem_ends.mpr ⟨g, hg, hxg⟩
          rcases hxa with rfl | rfl
          · exact h₁' this
          · exact h₂ this
      rcases List.mem_cons.mp he with he' | he <;> rcases List.mem_cons.mp hf with hf' | hf
      · rw [he', hf']
      · exact (out f hf hxf (he' ▸ hxe)).elim
      · exact (out e he hxe (hf' ▸ hxf)).elim
      · exact IsMatching.eq_of_share h₃ he hf hxe hxf

theorem IsMatching.ne {red : List (V × V)} (h : IsMatching red) {e : V × V} (he : e ∈ red) :
    e.1 ≠ e.2 := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem he
  unfold IsMatching at h
  rw [ends_append, ends_cons] at h
  have := (List.nodup_append.mp h).2.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at this
  exact this.1.1

/-- **Two oriented red edges sharing an end are equal or reversed.** -/
theorem IsMatching.eq_or_swap {red : List (V × V)} (h : IsMatching red) {e f : V × V} {x : V}
    (he : RedMem red e) (hf : RedMem red f) (hxe : x = e.1 ∨ x = e.2) (hxf : x = f.1 ∨ x = f.2) :
    f = e ∨ f = e.swap := by
  have key : ∀ {g : V × V}, RedMem red g → ∃ r ∈ red, g = r ∨ g = r.swap := fun {g} hg => by
    rcases hg with hg | hg
    · exact ⟨g, hg, .inl rfl⟩
    · exact ⟨g.swap, hg, .inr (by simp)⟩
  obtain ⟨r, hr, hre⟩ := key he
  obtain ⟨s, hs, hsf⟩ := key hf
  have hx₁ : x = r.1 ∨ x = r.2 := by
    rcases hre with rfl | rfl
    · exact hxe
    · simpa [or_comm] using hxe
  have hx₂ : x = s.1 ∨ x = s.2 := by
    rcases hsf with rfl | rfl
    · exact hxf
    · simpa [or_comm] using hxf
  have := h.eq_of_share hs hr hx₂ hx₁
  subst this
  rcases hre with rfl | rfl <;> rcases hsf with rfl | rfl <;> simp

theorem ends_sublist {E F : List (V × V)} (hs : E.Sublist F) : (ends E).Sublist (ends F) := by
  induction hs with
  | slnil => exact .slnil
  | cons a _ ih => rw [ends_cons]; exact (ih.cons _).cons _
  | cons_cons a _ ih => rw [ends_cons, ends_cons]; exact (ih.cons_cons _).cons_cons _

theorem IsMatching.sublist {red red' : List (V × V)} (h : IsMatching red) (hs : red'.Sublist red) :
    IsMatching red' :=
  List.Nodup.sublist (ends_sublist hs) h

/-- **A vertex touched by no red edge has at most one blue edge.** -/
def Pendant [DecidableEq V] (red blue : List (V × V)) : Prop :=
  ∀ v, v ∉ ends red → blue.countP (fun e => decide (e.1 = v ∨ e.2 = v)) ≤ 1

theorem eq_of_countP_le_one {α : Type} {p : α → Bool} :
    ∀ {l : List α}, l.countP p ≤ 1 → ∀ {a b : α}, a ∈ l → b ∈ l → p a = true → p b = true → a = b
  | [], _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | c :: l, h, a, b, ha, hb, hpa, hpb => by
      rw [List.countP_cons] at h
      rcases List.mem_cons.mp ha with ha' | ha <;> rcases List.mem_cons.mp hb with hb' | hb
      · rw [ha', hb']
      · have : 0 < l.countP p := List.countP_pos_iff.mpr ⟨b, hb, hpb⟩
        have hc : p c = true := ha' ▸ hpa
        simp only [hc, ↓reduceIte] at h; omega
      · have : 0 < l.countP p := List.countP_pos_iff.mpr ⟨a, ha, hpa⟩
        have hc : p c = true := hb' ▸ hpb
        simp only [hc, ↓reduceIte] at h; omega
      · have : l.countP p ≤ 1 := by split at h <;> omega
        exact eq_of_countP_le_one this ha hb hpa hpb

/-- **The edges other than the red edge `f`**: the other red edges and all the blue ones. -/
def Adj (red blue : List (V × V)) (f : V × V) (x y : V) : Prop :=
  ((x, y) ∈ red ∧ (x, y) ≠ f) ∨ (x, y) ∈ blue

/-! ## Linked lists -/

/-- **Each element is related to the next.** -/
inductive Linked {α : Type} (R : α → α → Prop) : List α → Prop
  | nil : Linked R []
  | single (a : α) : Linked R [a]
  | cons {a b : α} {l : List α} : R a b → Linked R (b :: l) → Linked R (a :: b :: l)

namespace Linked

variable {α : Type} {R S : α → α → Prop}

theorem tail {a : α} {l : List α} (h : Linked R (a :: l)) : Linked R l := by
  cases h with
  | single => exact .nil
  | cons _ t => exact t

theorem rel {a b : α} {l : List α} (h : Linked R (a :: b :: l)) : R a b := by
  cases h with
  | cons r _ => exact r

theorem left : ∀ {l₁ l₂ : List α}, Linked R (l₁ ++ l₂) → Linked R l₁
  | [], _, _ => .nil
  | [a], _, _ => .single a
  | _ :: _ :: _, l₂, h => .cons h.rel (left (l₂ := l₂) h.tail)

theorem right : ∀ {l₁ l₂ : List α}, Linked R (l₁ ++ l₂) → Linked R l₂
  | [], _, h => h
  | _ :: l₁, _, h => right (l₁ := l₁) h.tail

/-- **Two linked lists sharing their junction element glue.** -/
theorem glue : ∀ {l m : List α} {a : α}, Linked R (l ++ [a]) → Linked R (a :: m) →
    Linked R (l ++ a :: m)
  | [], _, _, _, h => h
  | [_], _, _, h, h' => .cons h.rel h'
  | _ :: d :: l, _, _, h, h' => .cons h.rel (glue (l := d :: l) h.tail h')

theorem imp_mem : ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → Linked R l → Linked S l
  | [], _, _ => .nil
  | [a], _, _ => .single a
  | a :: b :: l, hRS, h => .cons (hRS a (by simp) b (by simp) h.rel)
      (imp_mem (fun x hx y hy => hRS x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
        h.tail)

theorem map {β : Type} {S : β → β → Prop} {g : α → β} (hg : ∀ a b, R a b → S (g a) (g b)) :
    ∀ {l : List α}, Linked R l → Linked S (l.map g)
  | [], _ => .nil
  | [a], _ => .single (g a)
  | _ :: _ :: _, h => .cons (hg _ _ h.rel) (map hg h.tail)

theorem reverse : ∀ {l : List α}, Linked R l → Linked (fun a b => R b a) l.reverse
  | [], _ => .nil
  | [a], _ => .single a
  | a :: b :: l, h => by
      have ih := reverse h.tail
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      rw [List.reverse_cons] at ih
      exact glue ih (.cons h.rel (.single a))

end Linked

/-! ## Alternating paths and cycles -/

/-- **One red edge is followed by the next along a blue edge**, from the second end of the first
to the first end of the next. -/
def Step (blue : List (V × V)) (e f : V × V) : Prop := BlueAdj blue e.2 f.1

/-- **An alternating path**: red edges, each in a chosen orientation, through pairwise distinct
vertices, each joined to the next by a blue edge. -/
structure AltPath (red blue : List (V × V)) (P : List (V × V)) : Prop where
  red : ∀ e ∈ P, RedMem red e
  nodup : (ends P).Nodup
  linked : Linked (Step blue) P

/-- **An alternating cycle**: a nonempty alternating path whose last red edge is joined to its first
by a blue edge. -/
def AltCycle (red blue : List (V × V)) (C : List (V × V)) : Prop :=
  AltPath red blue C ∧ ∃ e D, C = e :: D ∧ Linked (Step blue) (C ++ [e])

/-- **No alternating cycle.** -/
def NoAlt (red blue : List (V × V)) : Prop := ∀ C, ¬ AltCycle red blue C

theorem Linked.revswap {blue : List (V × V)} {l : List (V × V)} (h : Linked (Step blue) l) :
    Linked (Step blue) (l.map Prod.swap).reverse :=
  (h.map (S := fun a b => Step blue b a) fun a b r => by
    show BlueAdj blue b.1 a.2
    exact r.symm).reverse

theorem AltPath.left {red blue : List (V × V)} {l₁ l₂ : List (V × V)}
    (h : AltPath red blue (l₁ ++ l₂)) : AltPath red blue l₁ where
  red e he := h.red e (List.mem_append_left _ he)
  nodup := by
    have := h.nodup
    rw [ends_append] at this
    exact (List.nodup_append.mp this).1
  linked := h.linked.left

theorem AltPath.right {red blue : List (V × V)} {l₁ l₂ : List (V × V)}
    (h : AltPath red blue (l₁ ++ l₂)) : AltPath red blue l₂ where
  red e he := h.red e (List.mem_append_right _ he)
  nodup := by
    have := h.nodup
    rw [ends_append] at this
    exact (List.nodup_append.mp this).2.1
  linked := h.linked.right

theorem AltPath.perm_ends {red blue : List (V × V)} {P P' : List (V × V)} (h : AltPath red blue P)
    (hp : P.Perm P') (hl : Linked (Step blue) P') : AltPath red blue P' where
  red e he := h.red e (hp.mem_iff.mpr he)
  nodup := (ends_perm_of_perm hp).nodup_iff.mp h.nodup
  linked := hl

/-- **Rotating an alternating cycle by one.** -/
theorem AltCycle.rotate_one {red blue : List (V × V)} {e : V × V} {D : List (V × V)}
    (h : AltCycle red blue (e :: D)) : AltCycle red blue (D ++ [e]) := by
  obtain ⟨hp, e', D', he, hl⟩ := h
  simp only [List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  match D, hp, hl with
  | [], hp, hl => exact ⟨hp, e, [], rfl, hl⟩
  | d :: D, hp, hl =>
      have hl' : Linked (Step blue) (d :: D ++ [e]) := hl.tail
      refine ⟨hp.perm_ends (List.perm_append_singleton e (d :: D)).symm hl', d, D ++ [e], rfl, ?_⟩
      have := Linked.glue (l := d :: D) (m := [d]) hl' (.cons hl.rel (.single d))
      simpa using this

/-- **Rotating an alternating cycle.** -/
theorem AltCycle.rotate {red blue : List (V × V)} :
    ∀ {l₁ l₂ : List (V × V)}, AltCycle red blue (l₁ ++ l₂) → AltCycle red blue (l₂ ++ l₁)
  | [], l₂, h => by simpa using h
  | a :: l₁, l₂, h => by
      have h₁ := AltCycle.rotate_one (e := a) (D := l₁ ++ l₂) h
      rw [List.append_assoc] at h₁
      have := AltCycle.rotate (l₁ := l₁) (l₂ := l₂ ++ [a]) h₁
      simpa using this

/-- **Reversing an alternating cycle**, each red edge reoriented. -/
theorem AltCycle.reverse {red blue : List (V × V)} {e : V × V} {D : List (V × V)}
    (h : AltCycle red blue (e :: D)) :
    AltCycle red blue (e.swap :: (D.map Prod.swap).reverse) := by
  obtain ⟨hp, e', D', he, hl⟩ := h
  simp only [List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hl' := hl.revswap
  simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, List.reverse_cons,
    List.reverse_append, List.reverse_nil, List.nil_append] at hl'
  have hl'' : Linked (Step blue) ((e.swap :: (D.map Prod.swap).reverse) ++ [e.swap]) := by
    simpa using hl'
  refine ⟨⟨fun f hf => ?_, ?_, ?_⟩, e.swap, _, rfl, ?_⟩
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact (hp.red e (by simp)).swap
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
      exact (hp.red g (by simp [hg])).swap
  · have := hp.nodup
    rw [ends_cons] at this ⊢
    rw [ends_revswap]
    refine (List.Perm.nodup_iff ?_).mp this
    exact (List.Perm.swap _ _ _).trans ((List.reverse_perm _).symm.cons _ |>.cons _)
  · exact hl''.left
  · exact hl''

theorem ends_subset_of_redMem {red P : List (V × V)} (h : ∀ e ∈ P, RedMem red e) {v : V}
    (hv : v ∈ ends P) : v ∈ ends red := by
  obtain ⟨e, he, hve⟩ := mem_ends.mp hv
  rcases h e he with h' | h'
  · exact mem_ends.mpr ⟨e, h', hve⟩
  · exact mem_ends.mpr ⟨e.swap, h', by simpa [or_comm] using hve⟩

theorem Linked.imp_dropLast {α : Type} {R S : α → α → Prop} :
    ∀ {l : List α}, (∀ a ∈ l.dropLast, ∀ b ∈ l, R a b → S a b) → Linked R l → Linked S l
  | [], _, _ => .nil
  | [a], _, _ => .single a
  | a :: b :: l, hRS, h => .cons (hRS a (by simp) b (by simp) h.rel)
      (imp_dropLast (fun x hx y hy => hRS x (by
        simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hx)
        y (List.mem_cons_of_mem _ hy)) h.tail)

/-! ## Paths that cannot be extended at their first vertex -/

theorem countP_lt {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) →
    (∃ x ∈ l, q x = true ∧ p x = false) → l.countP p < l.countP q
  | [], _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | a :: l, hpq, ⟨x, hx, hqx, hpx⟩ => by
      have hle : l.countP p ≤ l.countP q :=
        List.countP_mono_left fun y hy => hpq y (List.mem_cons_of_mem _ hy)
      rw [List.countP_cons, List.countP_cons]
      rcases List.mem_cons.mp hx with hxa | hx
      · subst hxa
        simp only [hqx, hpx, ↓reduceIte, Bool.false_eq_true]
        omega
      · have := countP_lt (fun y hy => hpq y (List.mem_cons_of_mem _ hy)) ⟨x, hx, hqx, hpx⟩
        by_cases ha : p a = true
        · have hqa := hpq a List.mem_cons_self ha
          simp only [ha, hqa, ↓reduceIte]
          omega
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          split <;> omega

section Contraction

variable [DecidableEq V] {red blue : List (V × V)}

/-- **Every matched blue neighbour of the first vertex of `P` lies on `P`.** -/
def FrontMaximal (red blue P : List (V × V)) : Prop :=
  ∀ q₀ ∈ P.head?, ∀ y, BlueAdj blue q₀.1 y → y ∈ ends red → y ∈ ends P

/-- **An alternating path extends, at its first vertex, to one that cannot be extended there**: a
matched blue neighbour `y` off the path brings its red edge, ending at `y`, in front. -/
theorem exists_front_maximal (hm : IsMatching red) :
    ∀ (k : Nat) (P : List (V × V)), AltPath red blue P → P ≠ [] →
      red.countP (fun e => decide (e.1 ∉ ends P)) ≤ k →
        ∃ Q, AltPath red blue Q ∧ Q ≠ [] ∧ FrontMaximal red blue Q := by
  intro k
  induction k with
  | zero => ?_
  | succ k ih => ?_
  all_goals
    intro P hP hne hk
    by_cases hex : ∃ q₀ ∈ P.head?, ∃ y, BlueAdj blue q₀.1 y ∧ y ∈ ends red ∧ y ∉ ends P
    · obtain ⟨q₀, hq₀, y, hy, hyr, hyP⟩ := hex
      obtain ⟨e, he, hye⟩ := mem_ends.mp hyr
      have : ∃ p, RedMem red p ∧ p.2 = y ∧ (p = e ∨ p = e.swap) := by
        rcases hye with rfl | rfl
        · exact ⟨e.swap, .inr (by simpa using he), rfl, .inr rfl⟩
        · exact ⟨e, .inl he, rfl, .inl rfl⟩
      obtain ⟨p, hp, hp2, hpe⟩ := this
      have hp12 : p.1 ≠ p.2 := by
        rcases hpe with rfl | rfl
        · exact hm.ne he
        · exact fun h => hm.ne he h.symm
      have hzP : p.1 ∉ ends P := fun hz => by
        obtain ⟨c, hc, hzc⟩ := mem_ends.mp hz
        rcases hm.eq_or_swap hp (hP.red c hc) (.inl rfl) hzc with hcp | hcp
        · exact hyP (mem_ends.mpr ⟨c, hc, .inr (by rw [hcp, hp2])⟩)
        · exact hyP (mem_ends.mpr ⟨c, hc, .inl (by rw [hcp]; simp [hp2])⟩)
      obtain ⟨P', rfl⟩ : ∃ P', P = q₀ :: P' := by
        cases P with
        | nil => simp at hq₀
        | cons a P' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq₀
            exact ⟨P', by rw [hq₀]⟩
      have hP₂ : AltPath red blue (p :: q₀ :: P') :=
        { red := fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hp
            · exact hP.red c hc
          nodup := by
            rw [ends_cons]
            refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by rw [hp2]; exact hyP, hP.nodup⟩⟩
            simp only [List.mem_cons, not_or]
            exact ⟨hp12, hzP⟩
          linked := .cons (show BlueAdj blue p.2 q₀.1 by rw [hp2]; exact hy.symm) hP.linked }
      have hlt : red.countP (fun e => decide (e.1 ∉ ends (p :: q₀ :: P'))) <
          red.countP (fun e => decide (e.1 ∉ ends (q₀ :: P'))) := by
        have he1 : e.1 = p.1 ∨ e.1 = p.2 := by rcases hpe with h | h <;> rw [h] <;> simp
        refine countP_lt (fun x _ hx => ?_) ⟨e, he, ?_, ?_⟩
        · simp only [decide_eq_true_eq] at hx ⊢
          exact fun h => hx (by rw [ends_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        · simp only [decide_eq_true_eq]
          rcases he1 with h | h <;> rw [h]
          · exact hzP
          · rw [hp2]; exact hyP
        · simp only [decide_eq_false_iff_not, Decidable.not_not]
          rw [ends_cons]
          rcases he1 with h | h <;> rw [h]
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
      first
        | exact absurd hk (by omega)
        | exact ih _ hP₂ (List.cons_ne_nil _ _) (by omega)
    · exact ⟨P, hP, hne, fun q₀ hq₀ y hy hyr =>
        Classical.byContradiction fun hyP => hex ⟨q₀, hq₀, y, hy, hyr, hyP⟩⟩

omit [DecidableEq V] in
/-- **The blue neighbours of the first vertex of a path that cannot be extended there**: the vertex
itself, an unmatched vertex, or the first end of a later red edge of the path (a blossom); the second
end of a red edge would close an alternating cycle. -/
theorem neighbour_cases (hna : NoAlt red blue) {q₀ : V × V} {Q : List (V × V)}
    (hQ : AltPath red blue (q₀ :: Q)) (hmax : FrontMaximal red blue (q₀ :: Q)) {y : V}
    (hy : BlueAdj blue q₀.1 y) :
    y = q₀.1 ∨ y ∉ ends red ∨ ∃ A p A', q₀ :: Q = A ++ p :: A' ∧ A ≠ [] ∧ y = p.1 := by
  by_cases hyr : y ∈ ends red
  · obtain ⟨p, hp, hyp⟩ := mem_ends.mp (hmax q₀ rfl y hy hyr)
    obtain ⟨A, A', hAA⟩ := List.append_of_mem hp
    rcases hyp with rfl | rfl
    · by_cases hA : A = []
      · subst hA
        simp only [List.nil_append, List.cons.injEq] at hAA
        exact .inl (by rw [hAA.1])
      · exact .inr (.inr ⟨A, p, A', hAA, hA, rfl⟩)
    · exfalso
      have hpath : AltPath red blue (A ++ [p]) := by
        have : AltPath red blue ((A ++ [p]) ++ A') := by rw [hAA] at hQ; simpa using hQ
        exact this.left
      obtain ⟨R, hR⟩ : ∃ R, A ++ [p] = q₀ :: R := by
        cases A with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hAA
            exact ⟨[], by rw [hAA.1]; rfl⟩
        | cons a A =>
            simp only [List.cons_append, List.cons.injEq] at hAA
            exact ⟨A ++ [p], by rw [hAA.1]; rfl⟩
      refine hna (A ++ [p]) ⟨hpath, q₀, R, hR, ?_⟩
      simpa using Linked.glue (m := [q₀]) hpath.linked
        (.cons (show BlueAdj blue p.2 q₀.1 from hy.symm) (.single _))
  · exact .inr (.inl hyr)

/-- **With no blossom at `x₀`, the red edge at `x₀` is a bridge**: the blue neighbours of `x₀` are
`x₀` or pendant, so `x₀` and its pendant neighbours are joined to nothing else. -/
theorem bridge_of_pendant_neighbours (hm : IsMatching red) (hp : Pendant red blue) {f : V × V}
    (hf : f ∈ red) {x₀ x₁ : V} (hfx : f = (x₀, x₁) ∨ f = (x₁, x₀))
    (hnb : ∀ y, BlueAdj blue x₀ y → y = x₀ ∨ y ∉ ends red) :
    ¬ Conn (Adj red blue f) f.1 f.2 := by
  let I : V → Prop := fun v => v = x₀ ∨ (v ∉ ends red ∧ BlueAdj blue x₀ v)
  have hx₀ : x₀ = f.1 ∨ x₀ = f.2 := by rcases hfx with rfl | rfl <;> simp
  have pend : ∀ {u : V} {w : V × V} {v : V}, u ∉ ends red → (u, v) ∈ blue → (w ∈ blue) → (w.1 = u ∨ w.2 = u) →
      (u, v) = w := fun {u w v} hu h₁ h₂ hw =>
    eq_of_countP_le_one (hp u hu) h₁ h₂ (by simp) (by simpa using hw)
  have pend' : ∀ {u : V} {w : V × V} {v : V}, u ∉ ends red → (v, u) ∈ blue → (w ∈ blue) → (w.1 = u ∨ w.2 = u) →
      (v, u) = w := fun {u w v} hu h₁ h₂ hw =>
    eq_of_countP_le_one (hp u hu) h₁ h₂ (by simp) (by simpa using hw)
  have inv : ∀ u v, Adj red blue f u v → (I u ↔ I v) := by
    intro u v huv
    rcases huv with ⟨hr, hne⟩ | hb
    · have nu : ¬ I u := by
        rintro (rfl | ⟨hu, -⟩)
        · exact hne (hm.eq_of_share hr hf (.inl rfl) hx₀)
        · exact hu (mem_ends.mpr ⟨_, hr, .inl rfl⟩)
      have nv : ¬ I v := by
        rintro (rfl | ⟨hv, -⟩)
        · exact hne (hm.eq_of_share hr hf (.inr rfl) hx₀)
        · exact hv (mem_ends.mpr ⟨_, hr, .inr rfl⟩)
      exact ⟨fun h => (nu h).elim, fun h => (nv h).elim⟩
    · constructor
      · rintro (rfl | ⟨hu, hadj⟩)
        · rcases hnb v (.inl hb) with h | h
          · exact .inl h
          · exact .inr ⟨h, .inl hb⟩
        · rcases hadj with h | h
          · have := pend hu hb h (.inr rfl)
            simp only [Prod.mk.injEq] at this
            exact .inl (this.2.trans this.1)
          · have := pend hu hb h (.inl rfl)
            simp only [Prod.mk.injEq] at this
            exact .inl this.2
      · rintro (rfl | ⟨hv, hadj⟩)
        · rcases hnb u (.inr hb) with h | h
          · exact .inl h
          · exact .inr ⟨h, .inr hb⟩
        · rcases hadj with h | h
          · have := pend' hv hb h (.inr rfl)
            simp only [Prod.mk.injEq] at this
            exact .inl this.1
          · have := pend' hv hb h (.inl rfl)
            simp only [Prod.mk.injEq] at this
            exact .inl (by rw [this.1, this.2])
  have hx₁ : x₁ ∈ ends red := mem_ends.mpr ⟨f, hf, by rcases hfx with rfl | rfl <;> simp⟩
  have hne : x₁ ≠ x₀ := by
    have := hm.ne hf
    rcases hfx with rfl | rfl
    · exact fun h => this h.symm
    · exact this
  have key : ¬ Conn (Adj red blue f) x₀ x₁ := fun hc => by
    rcases hc.invariant inv (.inl rfl) with h | ⟨h, -⟩
    · exact hne h
    · exact h hx₁
  rcases hfx with rfl | rfl
  · exact key
  · exact fun hc => key hc.symm

/-! ## Blossoms and their contraction -/

/-- **A blossom**: an alternating path `Q₁` followed by a red edge `q`, the first vertex of `Q₁`
blue-adjacent to the first end `q.1` of `q`, the base. -/
structure Blossom (red blue : List (V × V)) (Q₁ : List (V × V)) (q : V × V) : Prop where
  ne : Q₁ ≠ []
  path : AltPath red blue (Q₁ ++ [q])
  edge : ∀ h ∈ Q₁.head?, BlueAdj blue h.1 q.1

namespace Blossom

/-- **The contraction map**: the vertices of `Q₁` go to the base `b`. -/
def proj (Q₁ : List (V × V)) (b : V) (v : V) : V := if v ∈ ends Q₁ then b else v

/-- **The red edges of the contraction**: those off `Q₁`. -/
def cRed (red Q₁ : List (V × V)) : List (V × V) := red.filter fun e => decide (e.1 ∉ ends Q₁)

/-- **The blue edges of the contraction**: the images under `proj`. -/
def cBlue (blue Q₁ : List (V × V)) (b : V) : List (V × V) :=
  blue.map fun e => (proj Q₁ b e.1, proj Q₁ b e.2)

variable {Q₁ : List (V × V)} {q : V × V}

theorem proj_of_not_mem {b v : V} (h : v ∉ ends Q₁) : proj Q₁ b v = v := by simp [proj, h]

theorem proj_of_mem {b v : V} (h : v ∈ ends Q₁) : proj Q₁ b v = b := by simp [proj, h]

theorem eq_of_proj_eq {b v u : V} (hub : u ≠ b) (h : proj Q₁ b v = u) :
    v = u := by
  by_cases hv : v ∈ ends Q₁
  · rw [proj_of_mem hv] at h; exact absurd h.symm hub
  · rwa [proj_of_not_mem hv] at h

theorem mem_or_eq_of_proj_eq {b v : V} (h : proj Q₁ b v = b) : v ∈ ends Q₁ ∨ v = b := by
  by_cases hv : v ∈ ends Q₁
  · exact .inl hv
  · rw [proj_of_not_mem hv] at h; exact .inr h

variable (hm : IsMatching red) (hB : Blossom red blue Q₁ q)
include hm hB

omit [DecidableEq V] hm in
theorem base_not_mem : q.1 ∉ ends Q₁ ∧ q.2 ∉ ends Q₁ ∧ q.1 ≠ q.2 := by
  have := hB.path.nodup
  rw [ends_append, ends_cons] at this
  obtain ⟨-, h₂, h₃⟩ := List.nodup_append.mp this
  simp only [ends, List.flatMap_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_false_eq_true, List.nodup_nil, and_true] at h₂
  exact ⟨fun h => h₃ _ h _ (by simp) rfl, fun h => h₃ _ h _ (by simp) rfl, h₂⟩

omit [DecidableEq V] hm in
theorem red_of_mem_Q₁ {p : V × V} (hp : p ∈ Q₁) : RedMem red p :=
  hB.path.red p (List.mem_append_left _ hp)

omit [DecidableEq V] in
/-- **A red edge touching `Q₁` lies on it.** -/
theorem both_mem {e : V × V} (he : e ∈ red) {x : V} (hx : x = e.1 ∨ x = e.2)
    (hxQ : x ∈ ends Q₁) : e.1 ∈ ends Q₁ ∧ e.2 ∈ ends Q₁ := by
  obtain ⟨p, hp, hxp⟩ := mem_ends.mp hxQ
  rcases hm.eq_or_swap (hB.red_of_mem_Q₁ hp) (.inl he) hxp hx with h | h <;> subst h
  · exact ⟨mem_ends.mpr ⟨_, hp, .inl rfl⟩, mem_ends.mpr ⟨_, hp, .inr rfl⟩⟩
  · exact ⟨mem_ends.mpr ⟨_, hp, .inr rfl⟩, mem_ends.mpr ⟨_, hp, .inl rfl⟩⟩

theorem not_mem_of_cRed {v : V} (hv : v ∈ ends (cRed red Q₁)) : v ∉ ends Q₁ := fun hvQ => by
  obtain ⟨e, he, hve⟩ := mem_ends.mp hv
  obtain ⟨he, he1⟩ := List.mem_filter.mp he
  simp only [decide_eq_true_eq] at he1
  exact he1 (hB.both_mem hm he hve hvQ).1

theorem mem_cRed_or {v : V} (hv : v ∈ ends red) : v ∈ ends (cRed red Q₁) ∨ v ∈ ends Q₁ := by
  obtain ⟨e, he, hve⟩ := mem_ends.mp hv
  by_cases h1 : e.1 ∈ ends Q₁
  · have := hB.both_mem hm he (.inl rfl) h1
    rcases hve with rfl | rfl
    · exact .inr this.1
    · exact .inr this.2
  · exact .inl (mem_ends.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using h1⟩, hve⟩)

theorem redMem_cRed {e : V × V} (he : RedMem red e) (h₁ : e.1 ∉ ends Q₁) :
    RedMem (cRed red Q₁) e := by
  rcases he with he | he
  · exact .inl (List.mem_filter.mpr ⟨he, by simpa using h₁⟩)
  · refine .inr (List.mem_filter.mpr ⟨he, ?_⟩)
    have h₂ : e.2 ∉ ends Q₁ := fun h => h₁ (by
      have := hB.both_mem hm he (.inl rfl) (by simpa using h)
      simpa using this.2)
    simpa using h₂

theorem redMem_q : RedMem (cRed red Q₁) q :=
  hB.redMem_cRed hm (hB.path.red q (by simp)) (hB.base_not_mem).1

theorem base_mem : q.1 ∈ ends (cRed red Q₁) :=
  ends_subset_of_redMem (fun e he => by rw [List.mem_singleton.mp he]; exact hB.redMem_q hm)
    (show q.1 ∈ ends [q] by simp [ends])

omit hB in
theorem isMatching_cRed : IsMatching (cRed red Q₁) := hm.sublist List.filter_sublist

theorem length_cRed : (cRed red Q₁).length < red.length := by
  refine List.length_filter_lt_length_iff_exists.mpr ?_
  obtain ⟨p, Q', hQ⟩ := List.exists_cons_of_ne_nil hB.ne
  have hp : p ∈ Q₁ := by rw [hQ]; exact List.mem_cons_self
  have hp1 : p.1 ∈ ends Q₁ := mem_ends.mpr ⟨p, hp, .inl rfl⟩
  rcases hB.red_of_mem_Q₁ hp with h | h
  · exact ⟨p, h, by simpa using hp1⟩
  · refine ⟨p.swap, h, ?_⟩
    have := hB.both_mem hm h (.inr rfl) (by simpa using hp1)
    simpa using this.1

theorem pendant_c (hp : Pendant red blue) : Pendant (cRed red Q₁) (cBlue blue Q₁ q.1) := by
  intro v hv
  rw [cBlue, List.countP_map]
  by_cases hvQ : v ∈ ends Q₁
  · have : List.countP ((fun e => decide (e.1 = v ∨ e.2 = v)) ∘
        fun e => (proj Q₁ q.1 e.1, proj Q₁ q.1 e.2)) blue = 0 := by
      refine List.countP_eq_zero.mpr fun a _ ha => ?_
      simp only [Function.comp_apply, decide_eq_true_eq] at ha
      have key : ∀ x, proj Q₁ q.1 x ≠ v := fun x hx => by
        by_cases hxQ : x ∈ ends Q₁
        · rw [proj_of_mem hxQ] at hx; exact (hB.base_not_mem).1 (hx ▸ hvQ)
        · rw [proj_of_not_mem hxQ] at hx; exact hxQ (hx ▸ hvQ)
      rcases ha with h | h
      · exact key _ h
      · exact key _ h
    omega
  · have hvb : v ≠ q.1 := fun h => hv (h ▸ hB.base_mem hm)
    have hvr : v ∉ ends red := fun h => by
      rcases hB.mem_cRed_or hm h with h | h
      · exact hv h
      · exact hvQ h
    rw [List.countP_congr (q := fun e => decide (e.1 = v ∨ e.2 = v)) fun a _ => by
      simp only [Function.comp_apply, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact .inl (eq_of_proj_eq hvb h)
        · exact .inr (eq_of_proj_eq hvb h)
      · rintro (h | h)
        · exact .inl (by rw [h, proj_of_not_mem hvQ])
        · exact .inr (by rw [h, proj_of_not_mem hvQ])]
    exact hp v hvr

omit hm hB in
theorem blueAdj_of_c {u v : V} (h : BlueAdj (cBlue blue Q₁ q.1) u v) (hub : u ≠ q.1)
    (hvb : v ≠ q.1) : BlueAdj blue u v := by
  rcases h with h | h <;> obtain ⟨a, ha, hae⟩ := List.mem_map.mp h <;>
    simp only [Prod.mk.injEq] at hae
  · left
    rw [← eq_of_proj_eq hub hae.1, ← eq_of_proj_eq hvb hae.2]
    exact ha
  · right
    rw [← eq_of_proj_eq hvb hae.1, ← eq_of_proj_eq hub hae.2]
    exact ha

omit hm hB in
theorem exists_of_base_adj {z : V} (h : BlueAdj (cBlue blue Q₁ q.1) q.1 z) (hzb : z ≠ q.1) : ∃ x, (x ∈ ends Q₁ ∨ x = q.1) ∧ BlueAdj blue x z := by
  rcases h with h | h <;> obtain ⟨a, ha, hae⟩ := List.mem_map.mp h <;>
    simp only [Prod.mk.injEq] at hae
  · refine ⟨a.1, mem_or_eq_of_proj_eq hae.1, .inl ?_⟩
    rw [← eq_of_proj_eq hzb hae.2]
    exact ha
  · refine ⟨a.2, mem_or_eq_of_proj_eq hae.2, .inr ?_⟩
    rw [← eq_of_proj_eq hzb hae.1]
    exact ha

omit [DecidableEq V] hm in
/-- **Inside the blossom**, from the base `b = q.1` to any of its vertices `x`: an alternating path
`R` on the vertices of `Q₁`, entered from `q` reversed by a blue edge at `b` and left at `x`. -/
theorem inner {x : V} (hx : x ∈ ends Q₁ ∨ x = q.1) :
    ∃ R : List (V × V), (∀ e ∈ R, RedMem red e) ∧ (ends R).Nodup ∧ (∀ v ∈ ends R, v ∈ ends Q₁) ∧
      ∀ h : V × V, BlueAdj blue x h.1 → Linked (Step blue) (q.swap :: R ++ [h]) := by
  rcases hx with hx | rfl
  · obtain ⟨p, hp, hxp⟩ := mem_ends.mp hx
    obtain ⟨A, A', hAA⟩ := List.append_of_mem hp
    have hpath : AltPath red blue (A ++ p :: (A' ++ [q])) := by
      have := hB.path; rw [hAA] at this; simpa using this
    rcases hxp with rfl | rfl
    · -- leave at the first end of `p`: walk back from `b` to `p`, reversed
      have hr := hpath.right
      have hR : AltPath red blue (p :: A') :=
        (show AltPath red blue ((p :: A') ++ [q]) by simpa using hr).left
      refine ⟨(A'.map Prod.swap).reverse ++ [p.swap], fun e he => ?_, ?_, fun v hv => ?_,
        fun h hxh => ?_⟩
      · rcases List.mem_append.mp he with he | he
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
          exact (hR.red g (List.mem_cons_of_mem _ hg)).swap
        · rw [List.mem_singleton.mp he]; exact (hR.red p List.mem_cons_self).swap
      · have := hR.nodup
        have e : (A'.map Prod.swap).reverse ++ [p.swap] = ((p :: A').map Prod.swap).reverse := by
          simp
        rw [e, ends_revswap]
        exact (List.reverse_perm _).nodup_iff.mpr this
      · have e : (A'.map Prod.swap).reverse ++ [p.swap] = ((p :: A').map Prod.swap).reverse := by
          simp
        rw [e, ends_revswap, List.mem_reverse] at hv
        rw [hAA, ends_append]
        exact List.mem_append_right _ hv
      · have hl := (hr.linked).revswap
        simp only [List.map_cons, List.map_append, List.map_nil, List.reverse_cons,
          List.reverse_append, List.reverse_nil, List.nil_append, List.cons_append] at hl
        have hl' : Linked (Step blue) (q.swap :: ((A'.map Prod.swap).reverse ++ [p.swap])) := by
          simpa using hl
        have := Linked.glue (l := q.swap :: ((A'.map Prod.swap).reverse)) (m := [h])
          (by simpa using hl') (.cons (show BlueAdj blue p.swap.2 h.1 by simpa using hxh) (.single h))
        simpa using this
    · -- leave at the second end of `p`: from `b` to the start of `Q₁`, then forward to `p`
      have hR : AltPath red blue (A ++ [p]) :=
        (show AltPath red blue ((A ++ [p]) ++ (A' ++ [q])) by simpa using hpath).left
      obtain ⟨q₁, R', hR', hq₁⟩ : ∃ q₁ R', A ++ [p] = q₁ :: R' ∧ Q₁.head? = some q₁ := by
        cases A with
        | nil => exact ⟨p, [], rfl, by rw [hAA]; rfl⟩
        | cons a A => exact ⟨a, A ++ [p], rfl, by rw [hAA]; rfl⟩
      refine ⟨A ++ [p], fun e he => hR.red e he, hR.nodup, fun v hv => ?_, fun h hxh => ?_⟩
      · rw [hAA, ends_append, ends_cons]
        rw [ends_append] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact List.mem_append_left _ hv
        · simp only [ends, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> simp
      · have h₁ : Linked (Step blue) (A ++ [p] ++ [h]) := by
          simpa using Linked.glue (m := [h]) hR.linked
            (.cons (show BlueAdj blue p.2 h.1 from hxh) (.single h))
        rw [hR'] at h₁
        rw [List.cons_append, hR', List.cons_append]
        exact .cons (show BlueAdj blue q.swap.2 q₁.1 by simpa using (hB.edge q₁ hq₁).symm) h₁
  · exact ⟨[], fun e he => absurd he List.not_mem_nil, List.nodup_nil,
      fun v hv => absurd hv List.not_mem_nil, fun h hxh => .cons hxh (.single h)⟩

/-- **An alternating cycle of the contraction ending at the base, reversed**, lifts to one of the
original graph: the blue edge out of the base comes from a vertex `x` of the blossom, and the path
inside the blossom from the base to `x` is spliced in. -/
theorem lift_core (hna : NoAlt red blue) {D : List (V × V)}
    (hC : AltCycle (cRed red Q₁) (cBlue blue Q₁ q.1) (D ++ [q.swap])) : False := by
  obtain ⟨hP, h, T, hhT, hl⟩ := hC
  have hb := hB.base_not_mem
  have notQ : ∀ v ∈ ends (D ++ [q.swap]), v ∉ ends Q₁ := fun v hv =>
    hB.not_mem_of_cRed hm (ends_subset_of_redMem hP.red hv)
  have hnd := hP.nodup
  rw [ends_append] at hnd
  obtain ⟨hndD, -, hdisj⟩ := List.nodup_append.mp hnd
  have bD : q.1 ∉ ends D := fun h => hdisj _ h q.1 (by simp [ends]) rfl
  -- the step from `q` reversed to the first red edge `h`
  have hstep : BlueAdj (cBlue blue Q₁ q.1) q.1 h.1 := by
    have := (Linked.right (l₁ := D) (show Linked _ (D ++ [q.swap, h]) by simpa using hl)).rel
    simpa [Step] using this
  have hh : h ∈ D ++ [q.swap] := by rw [hhT]; exact List.mem_cons_self
  have hh1 : h.1 ∈ ends (D ++ [q.swap]) := mem_ends.mpr ⟨h, hh, .inl rfl⟩
  have hhb : h.1 ≠ q.1 := by
    cases D with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hhT
        rw [← hhT.1]; exact fun e => hb.2.2 e.symm
    | cons d D =>
        simp only [List.cons_append, List.cons.injEq] at hhT
        rw [← hhT.1]; exact fun e => bD (e ▸ mem_ends.mpr ⟨d, List.mem_cons_self, .inl rfl⟩)
  obtain ⟨x, hx, hxh⟩ := exists_of_base_adj hstep hhb
  obtain ⟨R, hRr, hRn, hRQ, hRl⟩ := hB.inner hx
  -- the steps of `D` followed by `q` reversed, in the original blue edges
  have hlD : Linked (Step blue) (D ++ [q.swap]) := by
    refine hP.linked.imp_dropLast fun a ha c hc hac => ?_
    rw [List.dropLast_concat] at ha
    have ha2 : a.2 ∈ ends D := mem_ends.mpr ⟨a, ha, .inr rfl⟩
    have hc1 : c.1 ∈ ends (D ++ [q.swap]) := mem_ends.mpr ⟨c, hc, .inl rfl⟩
    refine blueAdj_of_c hac (fun e => bD (e ▸ ha2)) fun e => ?_
    rcases List.mem_append.mp hc with hc | hc
    · exact bD (e ▸ mem_ends.mpr ⟨c, hc, .inl rfl⟩)
    · rw [List.mem_singleton.mp hc] at e; exact hb.2.2 (by simpa using e.symm)
  have hCe : D ++ q.swap :: R = h :: (T ++ R) := by
    rw [← List.singleton_append, ← List.append_assoc, hhT]; rfl
  have hlk : Linked (Step blue) ((D ++ q.swap :: R) ++ [h]) := by
    have := Linked.glue (l := D) (m := R ++ [h]) hlD (hRl h hxh)
    simpa using this
  have hcyc : AltCycle red blue (D ++ q.swap :: R) := by
    refine ⟨⟨fun e he => ?_, ?_, hlk.left⟩, h, T ++ R, hCe, hlk⟩
    · rcases List.mem_append.mp he with he | he
      · exact (hP.red e (List.mem_append_left _ he)).elim
          (fun h => .inl (List.mem_filter.mp h).1) (fun h => .inr (List.mem_filter.mp h).1)
      · rcases List.mem_cons.mp he with rfl | he
        · exact (hB.path.red q (by simp)).swap
        · exact hRr e he
    · rw [← List.singleton_append, ← List.append_assoc, ends_append]
      refine List.nodup_append.mpr ⟨hP.nodup, hRn, fun a ha b hb' e => ?_⟩
      exact notQ a ha (e ▸ hRQ b hb')
  exact hna _ hcyc

/-- **The contraction of a blossom has no alternating cycle**, when the original graph has none. -/
theorem noAlt (hna : NoAlt red blue) : NoAlt (cRed red Q₁) (cBlue blue Q₁ q.1) := by
  intro C hC
  have hb := hB.base_not_mem
  by_cases hbC : q.1 ∈ ends C
  · obtain ⟨c, hc, hbc⟩ := mem_ends.mp hbC
    have hcq := (isMatching_cRed (Q₁ := Q₁) hm).eq_or_swap (hB.redMem_q hm) (hC.1.red c hc)
      (.inl rfl) hbc
    -- a cycle of the contraction through `q` reversed
    have : ∃ C₂, AltCycle (cRed red Q₁) (cBlue blue Q₁ q.1) C₂ ∧ q.swap ∈ C₂ := by
      rcases hcq with rfl | rfl
      · obtain ⟨e, D, hCD, -⟩ := hC.2
        subst hCD
        refine ⟨_, hC.reverse, ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩))
      · exact ⟨C, hC, hc⟩
    obtain ⟨C₂, hC₂, hq⟩ := this
    obtain ⟨D₁, D₂, rfl⟩ := List.append_of_mem hq
    have := AltCycle.rotate (l₁ := D₁ ++ [q.swap]) (l₂ := D₂)
      (show AltCycle _ _ ((D₁ ++ [q.swap]) ++ D₂) by simpa using hC₂)
    exact hB.lift_core hm hna (D := D₂ ++ D₁) (by simpa using this)
  · obtain ⟨⟨hred, hnd, hlk⟩, e, D, hCD, hl⟩ := hC
    have conv : ∀ a ∈ C, ∀ c ∈ C, Step (cBlue blue Q₁ q.1) a c → Step blue a c :=
      fun a ha c hc hac => blueAdj_of_c hac (fun h => hbC (h ▸ mem_ends.mpr ⟨a, ha, .inr rfl⟩))
        (fun h => hbC (h ▸ mem_ends.mpr ⟨c, hc, .inl rfl⟩))
    refine hna C ⟨⟨fun f hf => (hred f hf).elim (fun h => .inl (List.mem_filter.mp h).1)
      (fun h => .inr (List.mem_filter.mp h).1), hnd, hlk.imp_mem conv⟩, e, D, hCD, ?_⟩
    refine hl.imp_mem fun a ha c hc => conv a ?_ c ?_ <;> rw [hCD] at * <;>
      simp only [List.mem_append, List.mem_singleton] at ha hc
    · rcases ha with ha | rfl
      · exact ha
      · exact List.mem_cons_self
    · rcases hc with hc | rfl
      · exact hc
      · exact List.mem_cons_self

/-- **A red bridge of the contraction is one of the original graph**: a path of the original,
mapped by `proj`, is a path of the contraction. -/
theorem bridge {f : V × V} (hf : f ∈ cRed red Q₁)
    (h : ¬ Conn (Adj (cRed red Q₁) (cBlue blue Q₁ q.1) f) f.1 f.2) :
    ¬ Conn (Adj red blue f) f.1 f.2 := fun hc => by
  have hf₁ : f.1 ∉ ends Q₁ := hB.not_mem_of_cRed hm (mem_ends.mpr ⟨f, hf, .inl rfl⟩)
  have hf₂ : f.2 ∉ ends Q₁ := hB.not_mem_of_cRed hm (mem_ends.mpr ⟨f, hf, .inr rfl⟩)
  have := hc.map (r := proj Q₁ q.1) (E' := Adj (cRed red Q₁) (cBlue blue Q₁ q.1) f)
    fun x y hxy => by
      rcases hxy with ⟨hr, hne⟩ | hb
      · by_cases hx : x ∈ ends Q₁
        · have := hB.both_mem hm hr (.inl rfl) hx
          exact .inr (by rw [proj_of_mem hx, proj_of_mem this.2])
        · have hy : y ∉ ends Q₁ := fun hy => hx (hB.both_mem hm hr (.inr rfl) hy).1
          left; left
          rw [proj_of_not_mem hx, proj_of_not_mem hy]
          exact ⟨List.mem_filter.mpr ⟨hr, by simpa using hx⟩, hne⟩
      · exact .inl (.inr (List.mem_map.mpr ⟨(x, y), hb, rfl⟩))
  rw [proj_of_not_mem hf₁, proj_of_not_mem hf₂] at this
  exact h this

end Blossom

/-- **A matching with no alternating cycle has a bridge in it** (Kotzig's theorem, with pendant
unmatched vertices): if the red edges form a matching, every unmatched vertex has at most one
blue edge, no alternating cycle exists and some red edge does, then some red edge `f` is a bridge:
no path of the other red edges and the blue edges joins its ends. -/
theorem exists_bridge : ∀ (n : Nat) {red blue : List (V × V)}, red.length ≤ n → IsMatching red →
    Pendant red blue → NoAlt red blue → red ≠ [] → ∃ f ∈ red, ¬ Conn (Adj red blue f) f.1 f.2
  | 0, red, _, hn, _, _, _, hne => absurd hn (by
      have := List.length_pos_iff.mpr hne; omega)
  | n + 1, red, blue, hn, hm, hp, hna, hne => by
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil red hne
      have hP₀ : AltPath red blue [e] :=
        { red := fun f hf => .inl (List.mem_singleton.mp hf ▸ he)
          nodup := by
            simp only [ends, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
              not_false_eq_true, and_true]
            exact hm.ne he
          linked := .single e }
      obtain ⟨Q, hQ, hQne, hmax⟩ := exists_front_maximal hm _ [e] hP₀ (List.cons_ne_nil _ _)
        (Nat.le_refl _)
      obtain ⟨q₀, Q', rfl⟩ := List.exists_cons_of_ne_nil hQne
      by_cases hbl : ∃ A p A', q₀ :: Q' = A ++ p :: A' ∧ A ≠ [] ∧ BlueAdj blue q₀.1 p.1
      · obtain ⟨A, p, A', hAA, hA, hadj⟩ := hbl
        have hB : Blossom red blue A p :=
          { ne := hA
            path := (show AltPath red blue ((A ++ [p]) ++ A') by rw [hAA] at hQ; simpa using hQ).left
            edge := fun h hh => by
              obtain ⟨a, A₀, rfl⟩ := List.exists_cons_of_ne_nil hA
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
              simp only [List.cons_append, List.cons.injEq] at hAA
              rw [← hh, ← hAA.1]
              exact hadj }
        have hlen := hB.length_cRed hm
        have hne' : Blossom.cRed red A ≠ [] := by
          rcases hB.redMem_q hm with h | h
          · exact List.ne_nil_of_mem h
          · exact List.ne_nil_of_mem h
        obtain ⟨f, hf, hbr⟩ := exists_bridge n (by omega) (Blossom.isMatching_cRed (Q₁ := A) hm)
          (hB.pendant_c hm hp) (hB.noAlt hm hna)
          hne'
        exact ⟨f, (List.mem_filter.mp hf).1, hB.bridge hm hf hbr⟩
      · have hnb : ∀ y, BlueAdj blue q₀.1 y → y = q₀.1 ∨ y ∉ ends red := fun y hy => by
          rcases neighbour_cases hna hQ hmax hy with h | h | ⟨A, p, A', hAA, hA, rfl⟩
          · exact .inl h
          · exact .inr h
          · exact absurd ⟨A, p, A', hAA, hA, hy⟩ hbl
        rcases hQ.red q₀ List.mem_cons_self with h | h
        · exact ⟨q₀, h, bridge_of_pendant_neighbours hm hp h (.inl rfl) hnb⟩
        · exact ⟨q₀.swap, h, bridge_of_pendant_neighbours hm hp h (.inr rfl) hnb⟩

end Contraction

/-! ## The blue steps of an alternating cycle -/

/-- **The blue steps of a list of red edges**: from the second end of each to the first end of the
next. -/
def steps : List (V × V) → List (V × V)
  | a :: d :: l => (a.2, d.1) :: steps (d :: l)
  | _ => []

theorem steps_blue {blue : List (V × V)} :
    ∀ {l : List (V × V)}, Linked (Step blue) l → ∀ s ∈ steps l, BlueAdj blue s.1 s.2
  | [], _, _, hs => absurd hs List.not_mem_nil
  | [_], _, _, hs => absurd hs List.not_mem_nil
  | _ :: _ :: _, h, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h.rel
      · exact steps_blue h.tail s hs

theorem Linked.with_steps {R : V × V → V × V → Prop} :
    ∀ {l : List (V × V)}, Linked R l → Linked (fun a d => R a d ∧ (a.2, d.1) ∈ steps l) l
  | [], _ => .nil
  | [a], _ => .single a
  | _ :: _ :: _, h => .cons ⟨h.rel, List.mem_cons_self⟩
      ((with_steps h.tail).imp_mem fun _ _ _ _ hr => ⟨hr.1, List.mem_cons_of_mem _ hr.2⟩)

theorem ends_steps : ∀ (a : V × V) (l : List (V × V)) (z : V × V),
    ends (a :: l ++ [z]) = a.1 :: (ends (steps (a :: l ++ [z])) ++ [z.2])
  | _, [], _ => rfl
  | a, d :: l, z => by
      have ih := ends_steps d l z
      rw [List.cons_append] at ih
      rw [List.cons_append, List.cons_append, ends_cons, ih]
      simp [steps, ends_cons]

/-- **The blue steps around an alternating cycle meet each of its vertices once.** -/
theorem AltCycle.steps_nodup {red blue : List (V × V)} {c : V × V} {D : List (V × V)}
    (h : AltPath red blue (c :: D)) :
    (ends (steps (c :: D ++ [c]))).Nodup ∧ ∀ v ∈ ends (steps (c :: D ++ [c])), v ∈ ends (c :: D) := by
  have e := ends_steps c D c
  have e' : ends (c :: D ++ [c]) = c.1 :: (c.2 :: ends D ++ [c.1]) ++ [c.2] := by
    rw [List.cons_append, ends_cons, ends_append]; simp [ends]
  rw [e'] at e
  have e2 : c.2 :: ends D ++ [c.1] = ends (steps (c :: D ++ [c])) := by
    have := (List.cons.inj e).2
    exact List.append_cancel_right this
  rw [← e2]
  have hp : (c.2 :: (ends D ++ [c.1])).Perm (ends (c :: D)) := by
    rw [ends_cons]
    exact ((List.perm_append_singleton c.1 (ends D)).cons c.2).trans (List.Perm.swap _ _ _)
  exact ⟨hp.nodup_iff.mpr h.nodup, fun v hv => hp.mem_iff.mp (by simpa using hv)⟩

/-- **Values assigned to the ends of pairwise disjoint pairs** by a single function. -/
theorem exists_assign {β : Type} (g : V × V → β × β) :
    ∀ S : List (V × V), (ends S).Nodup → ∃ τ : V → β, ∀ s ∈ S, τ s.1 = (g s).1 ∧ τ s.2 = (g s).2
  | [], _ => ⟨fun a => (g (a, a)).1, fun _ hs => absurd hs List.not_mem_nil⟩
  | s :: S, h => by
      classical
      rw [ends_cons] at h
      simp only [List.nodup_cons, List.mem_cons, not_or] at h
      obtain ⟨⟨h₁₂, h₁⟩, h₂, hS⟩ := h
      obtain ⟨τ, hτ⟩ := exists_assign g S hS
      refine ⟨fun a => if a = s.1 then (g s).1 else if a = s.2 then (g s).2 else τ a, ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp [Ne.symm h₁₂]
      · have ht₁ : t.1 ∈ ends S := mem_ends.mpr ⟨t, ht, .inl rfl⟩
        have ht₂ : t.2 ∈ ends S := mem_ends.mpr ⟨t, ht, .inr rfl⟩
        have a₁ : t.1 ≠ s.1 := fun e => h₁ (e ▸ ht₁)
        have a₂ : t.1 ≠ s.2 := fun e => h₂ (e ▸ ht₁)
        have b₁ : t.2 ≠ s.1 := fun e => h₁ (e ▸ ht₂)
        have b₂ : t.2 ≠ s.2 := fun e => h₂ (e ▸ ht₂)
        simp only [a₁, a₂, b₁, b₂, ↓reduceIte]
        exact hτ t ht

/-- **A walk around the red edges of a list**, given a walk along each blue step and across each
inner red edge. -/
theorem conn_walk {W : Type} {R : W → W → Prop} {f : V × V → W × W} :
    ∀ (a d : V × V) (m : List (V × V)), Linked (fun a d => Conn R (f a).2 (f d).1) (a :: m ++ [d]) →
      (∀ c ∈ m, Conn R (f c).1 (f c).2) → Conn R (f a).2 (f d).1
  | _, _, [], h, _ => h.rel
  | _, d, c :: m, h, hm => (h.rel.trans (hm c List.mem_cons_self)).trans
      (conn_walk c d m h.tail fun c' hc' => hm c' (List.mem_cons_of_mem _ hc'))

end UniqueMatching

end TranscendentalSyntax.MLL
