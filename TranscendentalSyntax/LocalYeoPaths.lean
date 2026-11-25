import TranscendentalSyntax.LocalYeoGraphs

/-!
# Paths in locally coloured graphs

The path toolkit of Di Guardia, Laurent, Tortora de Falco and Vaux Auclair, *Yeo's Theorem for
Locally Colored Graphs: the Path to Sequentialization in Linear Logic*, arXiv:2603.03262v1
(DLTV below), §§2.1–2.2 and Remark 3.2, for the graphs of `LocalYeoGraphs`. `LocalYeoCusps`
uses it for DLTV's cusp minimisation and §3.

- **Walks with their ends** (`IsWalk a p b`), their vertices (`vlist`), and paths (`IsPath`):
  walks through distinct vertices. A path may be empty; DLTV's simple open paths are the
  non-empty ones (`simpleOpen_iff`).
- **Reversal** (`back`, `reversePath`), which keeps paths, cycles and the number of cusps.
- **Concatenation**: DLTV's Lemma 2.2 (`IsPath.append`) and Lemma 2.1 (`isCycleAt_append`).
- **Cutting a walk** at a vertex (`IsWalk.split_at_head`, `IsWalk.split_at_vlist`), at the first
  vertex of a set (`IsWalk.first_hit`), and down to a path (`IsWalk.exists_path`).
- **Cycles with a source** (`IsCycleAt`), their reversal and rotation, and the interface's
  `IsCycle` read through them (`isCycle_iff`).
- **Counting cusps** (`cusps`, `junc`, `closedCusps`), with the interface's `CuspFree`,
  `CuspFreeCycle` and `ReachesVia` read through them.

**Sources and labels.** Quotations are from DLTV, arXiv:2603.03262v1.
- [text] "the concatenation of two paths p1 = (v0 , e1 , . . . , ek , vk ) and p2 = (vk , ek+1 ,
  . . . , en , vn ) is the path p1 · p2"; "the reverse of a path p = (v0 , e1 , v1 , . . . , ek ,
  vk ) is the path p = (vk , ek , vk−1 , . . . , e1 , v0 )" (§2.1). A walk here is DLTV's path
  without its vertices, which the traversals determine; `vlist` lists them.
- [text] Lemma 2.1: "If p1 and p2 are two simple open paths and their unique common vertices are
  the target of p1 and the source of p2 , and possibly the target of p2 and the source of p1 ,
  and if the last edge of p1 is different from the first edge of p2 , then p1 · p2 is simple."
  `isCycleAt_append` is the case where the target of `p2` is the source of `p1`, the one used.
- [text] Lemma 2.2: "If p1 and p2 are two simple open or empty paths such that the target of p1
  is the source of p2 and this is their unique common vertex, then p1 · p2 is simple and open or
  empty." (`IsPath.append`.) DLTV give no proofs of Lemmas 2.1 and 2.2; the proofs here are
  [derived]. In particular, a walk through distinct vertices has distinct edges
  (`IsPath.edges_nodup`), since there are no loops.
- [text] "Remark that the reverse of a path contains the same number of cusps as this path."
  (§2.2, without proof.) Here `cusps_reversePath` and `junc_reversePath` [derived].
- [text] Remark 3.2: "If (v, α) ↱ (u, β) and p′ is a non-empty prefix of p, then (v, α) ↱ (x, τ )
  where x is the target of p′ and τ its ending color." The prefix lemmas `IsPath.prefix`,
  `cusps_prefix` and `startColour_append` give it [derived].
- [derived] Everything else: the bookkeeping of ends, vertices and colours of lists of
  traversals.
-/

namespace TranscendentalSyntax.MLL.LocalYeo

namespace CGraph

variable {V : Type} (G : CGraph V)

/-! ## Definitions -/

/-- **The traversal back**: the same edge, in the other direction. -/
def back (d : G.Dart) : G.Dart := (d.1, !d.2)

/-- **A walk from `a` to `b`**: each traversal leaves where the one before it arrived. The empty
walk goes from `a` to `a`. -/
def IsWalk : V → List G.Dart → V → Prop
  | a, [], b => a = b
  | a, d :: p, b => G.tail d = a ∧ IsWalk (G.head d) p b

/-- **The vertices of a walk from `a`**: `a`, then where each traversal arrives. -/
def vlist (a : V) (p : List G.Dart) : List V := a :: p.map G.head

/-- **A path from `a` to `b`**: a walk through pairwise distinct vertices. It is empty exactly
when `a = b`. -/
def IsPath (a : V) (p : List G.Dart) (b : V) : Prop := G.IsWalk a p b ∧ (G.vlist a p).Nodup

/-- **The reverse of a walk** (DLTV §2.1). -/
def reversePath (p : List G.Dart) : List G.Dart := (p.map G.back).reverse

/-- **A cycle with source `v`**: a non-empty closed walk from `v`, with distinct edges and
distinct vertices. -/
def IsCycleAt (v : V) (p : List G.Dart) : Prop :=
  p ≠ [] ∧ G.IsWalk v p v ∧ (p.map Prod.fst).Nodup ∧ (p.map G.head).Nodup

/-- **The starting colour** of a walk (DLTV §2.2), `none` for the empty walk. -/
def startColour (p : List G.Dart) : Option Nat := p.head?.map G.tailColour

/-- **The ending colour** of a walk (DLTV §2.2), `none` for the empty walk. -/
def endColour (p : List G.Dart) : Option Nat := p.getLast?.map G.headColour

instance (d d' : G.Dart) : Decidable (G.Cusp d d') :=
  inferInstanceAs (Decidable (d.1 ≠ d'.1 ∧ G.headColour d = G.tailColour d'))

/-- `1` when `d'` after `d` makes a cusp, `0` otherwise. -/
def cuspNum (d d' : G.Dart) : Nat := if G.Cusp d d' then 1 else 0

/-- **The number of cusps between consecutive traversals** of a walk: DLTV's internal cusps. -/
def cusps : List G.Dart → Nat
  | d :: d' :: p => G.cuspNum d d' + cusps (d' :: p)
  | _ => 0

/-- **The cusp where `q` follows `p`**: `1` when the last traversal of `p` and the first of `q`
make a cusp, `0` otherwise. -/
def junc (p q : List G.Dart) : Nat :=
  match p.getLast?, q.head? with
  | some d, some d' => G.cuspNum d d'
  | _, _ => 0

/-- **The number of cusps of a closed walk**, the one between its last and first traversals
included (DLTV §2.2). -/
def closedCusps (p : List G.Dart) : Nat := G.cusps p + G.junc p p

variable {G}

/-! ## Traversals -/

@[simp] theorem back_fst (d : G.Dart) : (G.back d).1 = d.1 := rfl

@[simp] theorem tail_back (d : G.Dart) : G.tail (G.back d) = G.head d := by
  obtain ⟨i, b⟩ := d
  cases b <;> rfl

@[simp] theorem head_back (d : G.Dart) : G.head (G.back d) = G.tail d := by
  obtain ⟨i, b⟩ := d
  cases b <;> rfl

@[simp] theorem tailColour_back (d : G.Dart) : G.tailColour (G.back d) = G.headColour d := by
  obtain ⟨i, b⟩ := d
  cases b <;> rfl

@[simp] theorem headColour_back (d : G.Dart) : G.headColour (G.back d) = G.tailColour d := by
  obtain ⟨i, b⟩ := d
  cases b <;> rfl

@[simp] theorem back_back (d : G.Dart) : G.back (G.back d) = d := by
  obtain ⟨i, b⟩ := d
  simp [back]

theorem back_injective {d d' : G.Dart} (h : G.back d = G.back d') : d = d' := by
  rw [← back_back d, h, back_back]

/-- There are no loops: a traversal leaves and reaches different vertices. -/
theorem tail_ne_head (d : G.Dart) : G.tail d ≠ G.head d := by
  obtain ⟨i, b⟩ := d
  cases b
  · exact G[i].ne
  · exact G[i].ne.symm

/-- Two traversals of one edge are equal or each other's backs. -/
theorem eq_or_eq_back {d d' : G.Dart} (h : d.1 = d'.1) : d' = d ∨ d' = G.back d := by
  obtain ⟨i, b⟩ := d
  obtain ⟨i', b'⟩ := d'
  simp only at h
  subst h
  cases b <;> cases b' <;> simp [back]

/-- A traversal is fixed by its edge and the vertex it leaves. -/
theorem eq_of_fst_eq_of_tail_eq {d d' : G.Dart} (h : d.1 = d'.1) (ht : G.tail d = G.tail d') :
    d = d' := by
  rcases eq_or_eq_back h with h' | h'
  · exact h'.symm
  · subst h'
    exact absurd ht.symm (by rw [tail_back]; exact (tail_ne_head d).symm)

/-- A traversal is fixed by its edge and the vertex it reaches. -/
theorem eq_of_fst_eq_of_head_eq {d d' : G.Dart} (h : d.1 = d'.1) (ht : G.head d = G.head d') :
    d = d' := by
  rcases eq_or_eq_back h with h' | h'
  · exact h'.symm
  · subst h'
    exact absurd ht.symm (by rw [head_back]; exact tail_ne_head d)

/-- Two traversals of one edge have the same ends. -/
theorem ends_of_fst_eq {d d' : G.Dart} (h : d.1 = d'.1) {y : V}
    (hy : G.tail d' = y ∨ G.head d' = y) : G.tail d = y ∨ G.head d = y := by
  rcases eq_or_eq_back h with h' | h'
  · subst h'
    exact hy
  · subst h'
    rw [tail_back, head_back] at hy
    exact hy.symm

/-! ## Walks -/

@[simp] theorem isWalk_nil {a b : V} : G.IsWalk a [] b ↔ a = b := Iff.rfl

@[simp] theorem isWalk_cons {a b : V} {d : G.Dart} {p : List G.Dart} :
    G.IsWalk a (d :: p) b ↔ G.tail d = a ∧ G.IsWalk (G.head d) p b := Iff.rfl

theorem isWalk_append : ∀ {a c : V} {p q : List G.Dart},
    G.IsWalk a (p ++ q) c ↔ ∃ b, G.IsWalk a p b ∧ G.IsWalk b q c
  | a, c, [], q => by simp
  | a, c, d :: p, q => by
      simp only [List.cons_append, isWalk_cons, isWalk_append (p := p)]
      constructor
      · rintro ⟨rfl, b, hp, hq⟩
        exact ⟨b, ⟨rfl, hp⟩, hq⟩
      · rintro ⟨b, ⟨rfl, hp⟩, hq⟩
        exact ⟨rfl, b, hp, hq⟩

theorem IsWalk.append {a b c : V} {p q : List G.Dart} (hp : G.IsWalk a p b) (hq : G.IsWalk b q c) :
    G.IsWalk a (p ++ q) c :=
  isWalk_append.mpr ⟨b, hp, hq⟩

theorem IsWalk.unique : ∀ {a b b' : V} {p : List G.Dart},
    G.IsWalk a p b → G.IsWalk a p b' → b = b'
  | _, _, _, [], h, h' => h.symm.trans h'
  | _, _, _, _ :: _, h, h' => IsWalk.unique h.2 h'.2

theorem IsWalk.start : ∀ {a b : V} {d : G.Dart} {p : List G.Dart},
    G.IsWalk a (d :: p) b → G.tail d = a
  | _, _, _, _, h => h.1

@[simp] theorem vlist_nil (a : V) : G.vlist a [] = [a] := rfl

@[simp] theorem vlist_cons (a : V) (d : G.Dart) (p : List G.Dart) :
    G.vlist a (d :: p) = a :: G.vlist (G.head d) p := rfl

theorem vlist_append (a : V) (p q : List G.Dart) :
    G.vlist a (p ++ q) = G.vlist a p ++ q.map G.head := by
  simp [vlist]

theorem mem_vlist {a y : V} {p : List G.Dart} : y ∈ G.vlist a p ↔ y = a ∨ y ∈ p.map G.head := by
  simp [vlist]

theorem start_mem_vlist (a : V) (p : List G.Dart) : a ∈ G.vlist a p := List.mem_cons_self

theorem head_mem_vlist {a : V} {p : List G.Dart} {d : G.Dart} (hd : d ∈ p) :
    G.head d ∈ G.vlist a p :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem hd)

/-- The vertices of a walk are its tails, then its end. -/
theorem IsWalk.vlist_eq : ∀ {a b : V} {p : List G.Dart},
    G.IsWalk a p b → G.vlist a p = p.map G.tail ++ [b]
  | _, _, [], h => by
      rw [isWalk_nil] at h
      subst h
      rfl
  | _, _, d :: p, ⟨h1, h2⟩ => by
      rw [vlist_cons, IsWalk.vlist_eq h2, List.map_cons, h1]
      rfl

theorem IsWalk.end_mem {a b : V} {p : List G.Dart} (h : G.IsWalk a p b) : b ∈ G.vlist a p := by
  rw [h.vlist_eq]
  simp

theorem IsWalk.tail_mem {a b : V} {p : List G.Dart} (h : G.IsWalk a p b) {d : G.Dart}
    (hd : d ∈ p) : G.tail d ∈ G.vlist a p := by
  rw [h.vlist_eq]
  exact List.mem_append_left _ (List.mem_map_of_mem hd)

/-- A non-empty walk arrives, with its last traversal, at its end. -/
theorem IsWalk.head_getLast : ∀ {a b : V} {p : List G.Dart} {d : G.Dart},
    G.IsWalk a p b → p.getLast? = some d → G.head d = b
  | _, _, [], _, _, h => by simp at h
  | _, _, [d'], _, ⟨_, h2⟩, h => by
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      exact h2
  | _, _, _ :: d' :: p, _, ⟨_, h2⟩, h => by
      rw [List.getLast?_cons_cons] at h
      exact IsWalk.head_getLast (p := d' :: p) h2 h

theorem IsWalk.end_mem_map_head {a b : V} {p : List G.Dart} (h : G.IsWalk a p b) (hp : p ≠ []) :
    b ∈ p.map G.head := by
  obtain ⟨d, hd⟩ : ∃ d, p.getLast? = some d := Option.isSome_iff_exists.mp (by simpa using hp)
  rw [← h.head_getLast hd]
  exact List.mem_map_of_mem (List.mem_of_mem_getLast? hd)

/-! ## Reversal -/

@[simp] theorem reversePath_nil : G.reversePath [] = [] := rfl

@[simp] theorem reversePath_cons (d : G.Dart) (p : List G.Dart) :
    G.reversePath (d :: p) = G.reversePath p ++ [G.back d] := by
  simp [reversePath]

@[simp] theorem reversePath_append (p q : List G.Dart) :
    G.reversePath (p ++ q) = G.reversePath q ++ G.reversePath p := by
  simp [reversePath]

@[simp] theorem reversePath_reversePath (p : List G.Dart) :
    G.reversePath (G.reversePath p) = p := by
  simp [reversePath, Function.comp_def]

@[simp] theorem reversePath_eq_nil {p : List G.Dart} : G.reversePath p = [] ↔ p = [] := by
  simp [reversePath]

@[simp] theorem map_fst_reversePath (p : List G.Dart) :
    (G.reversePath p).map Prod.fst = (p.map Prod.fst).reverse := by
  simp [reversePath, Function.comp_def]

@[simp] theorem map_head_reversePath (p : List G.Dart) :
    (G.reversePath p).map G.head = (p.map G.tail).reverse := by
  simp [reversePath, Function.comp_def]

@[simp] theorem map_tail_reversePath (p : List G.Dart) :
    (G.reversePath p).map G.tail = (p.map G.head).reverse := by
  simp [reversePath, Function.comp_def]

theorem mem_reversePath {d : G.Dart} {p : List G.Dart} :
    d ∈ G.reversePath p ↔ G.back d ∈ p := by
  simp only [reversePath, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨d', hd', rfl⟩
    simpa using hd'
  · intro h
    exact ⟨G.back d, h, back_back d⟩

@[simp] theorem head?_reversePath (p : List G.Dart) :
    (G.reversePath p).head? = p.getLast?.map G.back := by
  simp [reversePath]

@[simp] theorem getLast?_reversePath (p : List G.Dart) :
    (G.reversePath p).getLast? = p.head?.map G.back := by
  simp [reversePath]

theorem IsWalk.reverse : ∀ {a b : V} {p : List G.Dart},
    G.IsWalk a p b → G.IsWalk b (G.reversePath p) a
  | _, _, [], h => h.symm
  | _, _, d :: p, ⟨h1, h2⟩ => by
      rw [reversePath_cons]
      exact IsWalk.append (IsWalk.reverse h2) ⟨tail_back d, by simpa using h1⟩

theorem IsWalk.vlist_reverse {a b : V} {p : List G.Dart} (h : G.IsWalk a p b) :
    G.vlist b (G.reversePath p) = (G.vlist a p).reverse := by
  rw [h.vlist_eq]
  simp [vlist]

theorem mem_vlist_reverse {a b y : V} {p : List G.Dart} (h : G.IsWalk a p b) :
    y ∈ G.vlist b (G.reversePath p) ↔ y ∈ G.vlist a p := by
  rw [h.vlist_reverse, List.mem_reverse]

/-! ## Paths -/

theorem IsPath.walk {a b : V} {p : List G.Dart} (h : G.IsPath a p b) : G.IsWalk a p b := h.1

theorem IsPath.nodup {a b : V} {p : List G.Dart} (h : G.IsPath a p b) : (G.vlist a p).Nodup :=
  h.2

theorem isPath_nil (a : V) : G.IsPath a [] a := ⟨rfl, by simp⟩

theorem IsPath.reverse {a b : V} {p : List G.Dart} (h : G.IsPath a p b) :
    G.IsPath b (G.reversePath p) a :=
  ⟨h.1.reverse, by rw [h.1.vlist_reverse]; exact (List.reverse_perm _).symm.nodup h.2⟩

theorem IsPath.cons_iff {a b : V} {d : G.Dart} {p : List G.Dart} :
    G.IsPath a (d :: p) b ↔
      G.tail d = a ∧ G.IsPath (G.head d) p b ∧ a ∉ G.vlist (G.head d) p := by
  simp only [IsPath, isWalk_cons, vlist_cons, List.nodup_cons]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, ⟨h2, h4⟩, h3⟩
  · rintro ⟨h1, ⟨h2, h4⟩, h3⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- A non-empty path is open: its ends differ. -/
theorem IsPath.ne {a b : V} {p : List G.Dart} (h : G.IsPath a p b) (hp : p ≠ []) : a ≠ b := by
  intro hab
  subst hab
  have hmem := h.1.end_mem_map_head hp
  have := h.2
  simp only [vlist, List.nodup_cons] at this
  exact this.1 hmem

/-- **A path has distinct edges**, since an edge seen twice would visit one of its ends twice
[derived]. -/
theorem IsPath.edges_nodup : ∀ {a b : V} {p : List G.Dart},
    G.IsPath a p b → (p.map Prod.fst).Nodup
  | _, _, [], _ => List.nodup_nil
  | a, b, d :: p, h => by
      obtain ⟨h1, h2, h3⟩ := IsPath.cons_iff.mp h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, IsPath.edges_nodup h2⟩
      intro hmem
      obtain ⟨d', hd', he⟩ := List.mem_map.mp hmem
      rcases ends_of_fst_eq he (y := a) (Or.inl h1) with h' | h'
      · exact h3 (h' ▸ h2.1.tail_mem hd')
      · exact h3 (h' ▸ head_mem_vlist hd')

/-- **Lemma 2.2** (DLTV): two paths meeting only where the first ends and the second starts
concatenate to a path [derived]. -/
theorem IsPath.append {a b c : V} {p q : List G.Dart} (hp : G.IsPath a p b) (hq : G.IsPath b q c)
    (hpq : ∀ y ∈ G.vlist a p, y ∈ G.vlist b q → y = b) : G.IsPath a (p ++ q) c := by
  refine ⟨hp.1.append hq.1, ?_⟩
  rw [vlist_append, List.nodup_append]
  have hq2 := hq.2
  simp only [vlist, List.nodup_cons] at hq2
  refine ⟨hp.2, hq2.2, ?_⟩
  intro y hy z hz hyz
  subst hyz
  have := hpq y hy (List.mem_cons_of_mem _ hz)
  subst this
  exact hq2.1 hz

/-- The traversals of a path that touch its start: only the first, which leaves it. -/
theorem IsPath.touch_start {a b : V} {p : List G.Dart} (h : G.IsPath a p b) {d : G.Dart}
    (hd : d ∈ p) (ht : G.tail d = a ∨ G.head d = a) : p.head? = some d ∧ G.tail d = a := by
  match p, h, hd with
  | d₀ :: p, h, hd =>
      obtain ⟨h1, h2, h3⟩ := IsPath.cons_iff.mp h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨rfl, h1⟩
      · rcases ht with ht | ht
        · exact absurd (ht ▸ h2.1.tail_mem hd) h3
        · exact absurd (ht ▸ head_mem_vlist hd) h3

/-- The traversals of a path that touch its end: only the last, which reaches it. -/
theorem IsPath.touch_end {a b : V} {p : List G.Dart} (h : G.IsPath a p b) {d : G.Dart}
    (hd : d ∈ p) (ht : G.tail d = b ∨ G.head d = b) : p.getLast? = some d ∧ G.head d = b := by
  have hd' : G.back d ∈ G.reversePath p := mem_reversePath.mpr (by rwa [back_back])
  obtain ⟨h1, h2⟩ := h.reverse.touch_start hd' (by rw [tail_back, head_back]; exact ht.symm)
  rw [head?_reversePath] at h1
  rw [tail_back] at h2
  refine ⟨?_, h2⟩
  cases hl : p.getLast? with
  | none => simp [hl] at h1
  | some l =>
      rw [hl] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      rw [back_injective h1]

/-! ## Cutting walks -/

/-- **Cutting a walk where it arrives at `y`.** -/
theorem IsWalk.split_at_head : ∀ {a b y : V} {p : List G.Dart},
    G.IsWalk a p b → y ∈ p.map G.head →
      ∃ p₁ p₂, p = p₁ ++ p₂ ∧ p₁ ≠ [] ∧ G.IsWalk a p₁ y ∧ G.IsWalk y p₂ b
  | _, _, _, [], _, hy => by simp at hy
  | a, b, y, d :: p, ⟨h1, h2⟩, hy => by
      by_cases hdy : G.head d = y
      · exact ⟨[d], p, rfl, List.cons_ne_nil _ _, ⟨h1, hdy⟩, hdy ▸ h2⟩
      · have hy' : y ∈ p.map G.head := by
          rcases List.mem_cons.mp (List.map_cons (f := G.head) ▸ hy) with h | h
          · exact absurd h.symm hdy
          · exact h
        obtain ⟨p₁, p₂, rfl, -, hp₁, hp₂⟩ := IsWalk.split_at_head h2 hy'
        exact ⟨d :: p₁, p₂, rfl, List.cons_ne_nil _ _, ⟨h1, hp₁⟩, hp₂⟩

/-- **Cutting a walk at a vertex it visits.** -/
theorem IsWalk.split_at_vlist {a b y : V} {p : List G.Dart} (h : G.IsWalk a p b)
    (hy : y ∈ G.vlist a p) : ∃ p₁ p₂, p = p₁ ++ p₂ ∧ G.IsWalk a p₁ y ∧ G.IsWalk y p₂ b := by
  rcases mem_vlist.mp hy with rfl | hy
  · exact ⟨[], p, rfl, rfl, h⟩
  · obtain ⟨p₁, p₂, h', -, h₁, h₂⟩ := h.split_at_head hy
    exact ⟨p₁, p₂, h', h₁, h₂⟩

/-- **The first visit to a set of vertices**: a walk that arrives somewhere in `S` has a non-empty
prefix that ends in `S` and visits `S` nowhere else, except perhaps at its start. -/
theorem IsWalk.first_hit (S : V → Prop) : ∀ {a b : V} {p : List G.Dart},
    G.IsWalk a p b → (∃ y ∈ p.map G.head, S y) →
      ∃ p₁ p₂ y, p = p₁ ++ p₂ ∧ p₁ ≠ [] ∧ G.IsWalk a p₁ y ∧ G.IsWalk y p₂ b ∧ S y ∧
        ∀ z ∈ G.vlist a p₁, S z → z = a ∨ z = y
  | _, _, [], _, ⟨_, hy, _⟩ => by simp at hy
  | a, b, d :: p, ⟨h1, h2⟩, ⟨y, hy, hS⟩ => by
      by_cases hd : S (G.head d)
      · refine ⟨[d], p, G.head d, rfl, List.cons_ne_nil _ _, ⟨h1, rfl⟩, h2, hd, ?_⟩
        intro z hz _
        simp only [vlist_cons, vlist_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz
      · have hy' : ∃ y ∈ p.map G.head, S y := by
          rcases List.mem_cons.mp (List.map_cons (f := G.head) ▸ hy) with h | h
          · exact absurd (h ▸ hS) hd
          · exact ⟨y, h, hS⟩
        obtain ⟨p₁, p₂, y', rfl, -, hp₁, hp₂, hy'S, hfirst⟩ := IsWalk.first_hit S h2 hy'
        refine ⟨d :: p₁, p₂, y', rfl, List.cons_ne_nil _ _, ⟨h1, hp₁⟩, hp₂, hy'S, ?_⟩
        intro z hz hzS
        rw [vlist_cons] at hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl rfl
        · rcases hfirst z hz hzS with rfl | rfl
          · exact absurd hzS hd
          · exact Or.inr rfl

/-- A prefix of a path is a path. -/
theorem IsPath.prefix {a b y : V} {p₁ p₂ : List G.Dart} (h : G.IsPath a (p₁ ++ p₂) b)
    (h₁ : G.IsWalk a p₁ y) : G.IsPath a p₁ y := by
  refine ⟨h₁, ?_⟩
  have := h.2
  rw [vlist_append] at this
  exact (List.nodup_append.mp this).1

/-- A suffix of a path is a path. -/
theorem IsPath.suffix {a b y : V} {p₁ p₂ : List G.Dart} (h : G.IsPath a (p₁ ++ p₂) b)
    (h₁ : G.IsWalk a p₁ y) (h₂ : G.IsWalk y p₂ b) : G.IsPath y p₂ b := by
  refine ⟨h₂, ?_⟩
  have := h.2
  rw [vlist_append, List.nodup_append] at this
  obtain ⟨-, hnd, hdisj⟩ := this
  simp only [vlist, List.nodup_cons]
  exact ⟨fun hy => hdisj y h₁.end_mem y hy rfl, hnd⟩

/-- **A walk can be cut down to a path** between the same ends, through some of its vertices. -/
theorem IsWalk.exists_path : ∀ {a b : V} {p : List G.Dart}, G.IsWalk a p b →
    ∃ q, G.IsPath a q b ∧ ∀ y ∈ G.vlist a q, y ∈ G.vlist a p
  | a, _, [], h => ⟨[], h ▸ isPath_nil a, fun _ hy => hy⟩
  | a, b, d :: p, ⟨h1, h2⟩ => by
      obtain ⟨q, hq, hsub⟩ := IsWalk.exists_path h2
      by_cases ha : a ∈ G.vlist (G.head d) q
      · obtain ⟨q₁, q₂, rfl, hq₁, hq₂⟩ := hq.1.split_at_vlist ha
        refine ⟨q₂, hq.suffix hq₁ hq₂, fun y hy => ?_⟩
        have hy' : y ∈ G.vlist (G.head d) (q₁ ++ q₂) := by
          rw [vlist_append]
          rcases mem_vlist.mp hy with rfl | hy
          · exact List.mem_append_left _ hq₁.end_mem
          · exact List.mem_append_right _ hy
        exact List.mem_cons_of_mem _ (hsub y hy')
      · refine ⟨d :: q, IsPath.cons_iff.mpr ⟨h1, hq, ha⟩, fun y hy => ?_⟩
        rw [vlist_cons] at hy ⊢
        rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub y hy)

/-! ## Cycles -/

section Cycles

variable {v : V} {p : List G.Dart}

theorem IsCycleAt.ne_nil (h : G.IsCycleAt v p) : p ≠ [] := h.1

theorem IsCycleAt.walk (h : G.IsCycleAt v p) : G.IsWalk v p v := h.2.1

theorem IsCycleAt.edges (h : G.IsCycleAt v p) : (p.map Prod.fst).Nodup := h.2.2.1

theorem IsCycleAt.heads (h : G.IsCycleAt v p) : (p.map G.head).Nodup := h.2.2.2

/-- On a closed walk, the tails are the heads, rotated. -/
theorem IsWalk.perm_tail_head (h : G.IsWalk v p v) : (p.map G.tail).Perm (p.map G.head) := by
  have e := h.vlist_eq
  simp only [vlist] at e
  have : (v :: p.map G.tail).Perm (v :: p.map G.head) := by
    rw [e]
    exact (List.perm_append_singleton v _).symm
  exact (List.perm_cons v).mp this

theorem IsCycleAt.tails (h : G.IsCycleAt v p) : (p.map G.tail).Nodup :=
  h.walk.perm_tail_head.symm.nodup h.heads

/-- A cycle visits its source last. -/
theorem IsCycleAt.source_mem_heads (h : G.IsCycleAt v p) : v ∈ p.map G.head :=
  h.walk.end_mem_map_head h.ne_nil

/-- A cycle has at least two traversals, since there are no loops. -/
theorem IsCycleAt.exists_cons_cons (h : G.IsCycleAt v p) :
    ∃ d d' r, p = d :: d' :: r := by
  match p, h with
  | [], h => exact absurd rfl h.ne_nil
  | [d], h =>
      obtain ⟨h1, h2⟩ := h.walk
      exact absurd (h1.trans h2.symm) (tail_ne_head d)
  | d :: d' :: r, _ => exact ⟨d, d', r, rfl⟩

/-- **Lemma 2.1** (DLTV), the closed case: a path from `a` to `b` and one back from `b` to `a`,
meeting only at `a` and `b`, the first's last edge not being the second's first, make a cycle
[derived]. -/
theorem isCycleAt_append {a b : V} {p q : List G.Dart} (hp : G.IsPath a p b)
    (hq : G.IsPath b q a) (hne : p ≠ [])
    (hpq : ∀ y ∈ G.vlist a p, y ∈ G.vlist b q → y = a ∨ y = b)
    (hedge : ∀ d ∈ p.getLast?, ∀ d' ∈ q.head?, d.1 ≠ d'.1) : G.IsCycleAt a (p ++ q) := by
  refine ⟨by simp [hne], hp.1.append hq.1, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hp.edges_nodup, hq.edges_nodup, ?_⟩
    rintro _ hx _ hy rfl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d', hd', he⟩ := List.mem_map.mp hy
    -- `d` and `d'` traverse one edge, so both ends of `d` are in both paths
    have hin : ∀ y, G.tail d = y ∨ G.head d = y → y = a ∨ y = b := by
      intro y hy
      have hy1 : y ∈ G.vlist a p := by
        rcases hy with rfl | rfl
        · exact hp.1.tail_mem hd
        · exact head_mem_vlist hd
      have hy2 : y ∈ G.vlist b q := by
        rcases ends_of_fst_eq he (y := y) hy with h | h
        · exact h ▸ hq.1.tail_mem hd'
        · exact h ▸ head_mem_vlist hd'
      exact hpq y hy1 hy2
    have hta := hin _ (Or.inl rfl)
    have hha := hin _ (Or.inr rfl)
    have hne' := tail_ne_head d
    have touch : ∀ y, y = a ∨ y = b → G.tail d = y ∨ G.head d = y := by
      intro y hy
      rcases hy with rfl | rfl <;> rcases hta with h1 | h1 <;> rcases hha with h2 | h2 <;>
        first
        | exact Or.inl h1
        | exact Or.inr h2
        | exact absurd (h1.trans h2.symm) hne'
    obtain ⟨hl, -⟩ := hp.touch_end hd (touch b (Or.inr rfl))
    obtain ⟨hh, -⟩ := hq.touch_start hd' (ends_of_fst_eq he (touch b (Or.inr rfl)))
    exact hedge d hl d' hh he.symm
  · rw [List.map_append, List.nodup_append]
    have hp2 := hp.2
    have hq2 := hq.2
    simp only [vlist, List.nodup_cons] at hp2 hq2
    refine ⟨hp2.2, hq2.2, ?_⟩
    rintro y hy _ hy' rfl
    rcases hpq y (List.mem_cons_of_mem _ hy) (List.mem_cons_of_mem _ hy') with rfl | rfl
    · exact hp2.1 hy
    · exact hq2.1 hy'

theorem IsCycleAt.reverse (h : G.IsCycleAt v p) : G.IsCycleAt v (G.reversePath p) := by
  refine ⟨by simpa using h.ne_nil, h.walk.reverse, ?_, ?_⟩
  · rw [map_fst_reversePath]
    exact (List.reverse_perm _).symm.nodup h.edges
  · rw [map_head_reversePath]
    exact (List.reverse_perm _).symm.nodup h.tails

/-- **Rotating a cycle** to start where its prefix `A` ends. -/
theorem IsCycleAt.rotate {u : V} {A B : List G.Dart} (h : G.IsCycleAt v (A ++ B))
    (hA : G.IsWalk v A u) : G.IsCycleAt u (B ++ A) := by
  obtain ⟨b, hA', hB⟩ := isWalk_append.mp h.walk
  have hb := hA'.unique hA
  subst hb
  refine ⟨?_, hB.append hA, ?_, ?_⟩
  · intro hBA
    exact h.ne_nil (by simp_all)
  · exact (List.perm_append_comm.map _).nodup (by simpa using h.edges)
  · exact (List.perm_append_comm.map _).nodup (by simpa using h.heads)

end Cycles

/-! ## Colours at the ends of walks -/

section Colours

variable {p q : List G.Dart}

@[simp] theorem startColour_nil : G.startColour [] = none := rfl

@[simp] theorem endColour_nil : G.endColour [] = none := rfl

@[simp] theorem startColour_cons (d : G.Dart) (p : List G.Dart) :
    G.startColour (d :: p) = some (G.tailColour d) := rfl

theorem startColour_append (hp : p ≠ []) : G.startColour (p ++ q) = G.startColour p := by
  obtain ⟨d, p', rfl⟩ := List.exists_cons_of_ne_nil hp
  rfl

theorem endColour_append (hq : q ≠ []) : G.endColour (p ++ q) = G.endColour q := by
  unfold endColour
  rw [List.getLast?_append]
  obtain ⟨d, hd⟩ : ∃ d, q.getLast? = some d := Option.isSome_iff_exists.mp (by simpa using hq)
  rw [hd]
  rfl

@[simp] theorem startColour_reversePath (p : List G.Dart) :
    G.startColour (G.reversePath p) = G.endColour p := by
  simp [startColour, endColour, Option.map_map, Function.comp_def]

@[simp] theorem endColour_reversePath (p : List G.Dart) :
    G.endColour (G.reversePath p) = G.startColour p := by
  simp [startColour, endColour, Option.map_map, Function.comp_def]

theorem startColour_eq {d : G.Dart} (h : p.head? = some d) :
    G.startColour p = some (G.tailColour d) := by
  simp [startColour, h]

theorem endColour_eq {d : G.Dart} (h : p.getLast? = some d) :
    G.endColour p = some (G.headColour d) := by
  simp [endColour, h]

end Colours

/-! ## Counting cusps -/

section Counting

variable {p q r : List G.Dart} {d d' : G.Dart}

theorem cuspNum_le_one : G.cuspNum d d' ≤ 1 := by
  unfold cuspNum
  split <;> omega

theorem cuspNum_eq_zero_iff : G.cuspNum d d' = 0 ↔ ¬ G.Cusp d d' := by
  unfold cuspNum
  split <;> simp_all

theorem cuspNum_eq_one_iff : G.cuspNum d d' = 1 ↔ G.Cusp d d' := by
  unfold cuspNum
  split <;> simp_all

theorem cuspNum_back : G.cuspNum (G.back d') (G.back d) = G.cuspNum d d' := by
  have : G.Cusp (G.back d') (G.back d) ↔ G.Cusp d d' := by
    simp only [Cusp, back_fst, headColour_back, tailColour_back]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Ne.symm h1, h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Ne.symm h1, h2.symm⟩
  unfold cuspNum
  simp only [this]

@[simp] theorem cusps_nil : G.cusps [] = 0 := rfl

@[simp] theorem cusps_singleton (d : G.Dart) : G.cusps [d] = 0 := rfl

theorem cusps_cons_cons (d d' : G.Dart) (p : List G.Dart) :
    G.cusps (d :: d' :: p) = G.cuspNum d d' + G.cusps (d' :: p) := rfl

theorem junc_eq (hp : p.getLast? = some d) (hq : q.head? = some d') :
    G.junc p q = G.cuspNum d d' := by
  unfold junc
  rw [hp, hq]

@[simp] theorem junc_nil_left (q : List G.Dart) : G.junc [] q = 0 := rfl

@[simp] theorem junc_nil_right (p : List G.Dart) : G.junc p [] = 0 := by
  unfold junc
  split <;> simp_all

theorem junc_le_one : G.junc p q ≤ 1 := by
  unfold junc
  split
  · exact cuspNum_le_one
  · omega

theorem junc_append_left (hq : q ≠ []) : G.junc (p ++ q) r = G.junc q r := by
  unfold junc
  rw [List.getLast?_append]
  obtain ⟨d, hd⟩ : ∃ d, q.getLast? = some d := Option.isSome_iff_exists.mp (by simpa using hq)
  rw [hd]
  rfl

theorem junc_append_right (hq : q ≠ []) : G.junc p (q ++ r) = G.junc p q := by
  obtain ⟨d, q', rfl⟩ := List.exists_cons_of_ne_nil hq
  rfl

theorem junc_cons_left_of_ne_nil (hp : p ≠ []) : G.junc (d :: p) q = G.junc p q := by
  have := junc_append_left (p := [d]) (q := p) (r := q) hp
  simpa using this

theorem junc_reversePath (p q : List G.Dart) :
    G.junc (G.reversePath q) (G.reversePath p) = G.junc p q := by
  unfold junc
  rw [getLast?_reversePath, head?_reversePath]
  cases q.head? <;> cases p.getLast? <;> simp [cuspNum_back]

theorem junc_eq_zero_of_colour (h : G.endColour p ≠ G.startColour q) : G.junc p q = 0 := by
  unfold junc
  split
  · next d d' hp hq =>
      rw [cuspNum_eq_zero_iff]
      rintro ⟨-, hc⟩
      exact h (by rw [endColour_eq hp, startColour_eq hq, hc])
  · rfl

theorem colour_eq_of_junc_eq_one (h : G.junc p q = 1) : G.endColour p = G.startColour q := by
  by_cases hne : G.endColour p = G.startColour q
  · exact hne
  · rw [junc_eq_zero_of_colour hne] at h
    exact absurd h (by decide)

theorem junc_eq_one_iff :
    G.junc p q = 1 ↔ ∃ d d', p.getLast? = some d ∧ q.head? = some d' ∧ G.Cusp d d' := by
  unfold junc
  split
  · next d d' hp hq =>
      rw [cuspNum_eq_one_iff]
      constructor
      · intro h
        exact ⟨d, d', hp, hq, h⟩
      · rintro ⟨e, e', he, he', h⟩
        rw [hp, Option.some.injEq] at he
        rw [hq, Option.some.injEq] at he'
        subst he he'
        exact h
  · next hn =>
      simp only [Nat.zero_ne_one, false_iff, not_exists, not_and]
      intro e e' he he' _
      exact hn e e' he he'

/-- Where two walks join along distinct edges, no cusp means different colours. -/
theorem colour_ne_of_junc_eq_zero (h : G.junc p q = 0) (hp : p ≠ []) (hq : q ≠ [])
    (hne : ∀ d ∈ p.getLast?, ∀ d' ∈ q.head?, d.1 ≠ d'.1) :
    G.endColour p ≠ G.startColour q := by
  obtain ⟨d, hd⟩ : ∃ d, p.getLast? = some d := Option.isSome_iff_exists.mp (by simpa using hp)
  obtain ⟨d', hd'⟩ : ∃ d', q.head? = some d' := Option.isSome_iff_exists.mp (by simpa using hq)
  rw [junc_eq hd hd', cuspNum_eq_zero_iff] at h
  rw [endColour_eq hd, startColour_eq hd']
  intro hc
  exact h ⟨hne d hd d' hd', Option.some.inj hc⟩

theorem cusps_append : ∀ (p q : List G.Dart),
    G.cusps (p ++ q) = G.cusps p + G.junc p q + G.cusps q
  | [], q => by simp
  | [d], [] => by simp
  | [d], d' :: q => by
      rw [List.singleton_append, cusps_cons_cons, junc_eq (d := d) (d' := d') rfl rfl]
      simp
  | d :: d' :: p, q => by
      rw [List.cons_append, List.cons_append, cusps_cons_cons, ← List.cons_append,
        cusps_append (d' :: p) q, cusps_cons_cons, junc_cons_left_of_ne_nil (List.cons_ne_nil _ _)]
      omega

theorem cusps_reversePath : ∀ p : List G.Dart, G.cusps (G.reversePath p) = G.cusps p
  | [] => rfl
  | [d] => by simp
  | d :: d' :: p => by
      rw [reversePath_cons, cusps_append, cusps_reversePath (d' :: p), cusps_cons_cons,
        junc_eq (d := G.back d') (d' := G.back d) (by simp) rfl, cuspNum_back]
      simp
      omega

theorem closedCusps_reversePath (p : List G.Dart) :
    G.closedCusps (G.reversePath p) = G.closedCusps p := by
  unfold closedCusps
  rw [cusps_reversePath, junc_reversePath]

theorem cusps_le_append_left (p q : List G.Dart) : G.cusps p ≤ G.cusps (p ++ q) := by
  rw [cusps_append]
  omega

/-- **The first cusp** of a walk with a cusp: a cusp-free prefix, then the cusp. -/
theorem exists_first_cusp : ∀ {p : List G.Dart}, G.cusps p ≠ 0 →
    ∃ A B, p = A ++ B ∧ A ≠ [] ∧ B ≠ [] ∧ G.cusps A = 0 ∧ G.junc A B = 1
  | [], h => absurd rfl h
  | [_], h => absurd rfl h
  | d :: d' :: p, h => by
      rw [cusps_cons_cons] at h
      by_cases hc : G.cuspNum d d' = 1
      · exact ⟨[d], d' :: p, rfl, List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl,
          by rw [junc_eq rfl rfl]; exact hc⟩
      · have hc0 : G.cuspNum d d' = 0 := by
          have := cuspNum_le_one (G := G) (d := d) (d' := d')
          omega
        obtain ⟨A, B, hAB, hA, hB, hA0, hj⟩ := exists_first_cusp (p := d' :: p) (by omega)
        refine ⟨d :: A, B, by rw [hAB]; rfl, List.cons_ne_nil _ _, hB, ?_, ?_⟩
        · obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hA
          have ha : d' = a := by
            rw [List.cons_append] at hAB
            exact (List.cons.inj hAB).1
          subst ha
          rw [cusps_cons_cons, hc0, hA0]
        · rw [junc_cons_left_of_ne_nil hA]
          exact hj

end Counting

/-! ## The interface's paths, read through walks -/

section Interface

variable {p : List G.Dart}

theorem dartChain_false_iff : ∀ {d : G.Dart} {p : List G.Dart},
    DartChain G.tail G.head (fun _ _ => False) (d :: p) ↔ ∃ b, G.IsWalk (G.tail d) (d :: p) b
  | d, [] => ⟨fun _ => ⟨G.head d, rfl, rfl⟩, fun _ => .single d⟩
  | d, d' :: p => by
      constructor
      · intro h
        cases h with
        | cons chain _ rest =>
            obtain ⟨b, -, hb⟩ := dartChain_false_iff.mp rest
            exact ⟨b, rfl, chain, hb⟩
      · rintro ⟨b, -, hd', hb⟩
        exact .cons hd' (fun h => h) (dartChain_false_iff.mpr ⟨b, rfl, hb⟩)

theorem dartChain_cusp_iff : ∀ {d : G.Dart} {p : List G.Dart},
    DartChain G.tail G.head G.Cusp (d :: p) ↔
      (∃ b, G.IsWalk (G.tail d) (d :: p) b) ∧ G.cusps (d :: p) = 0
  | d, [] => ⟨fun _ => ⟨⟨G.head d, rfl, rfl⟩, rfl⟩, fun _ => .single d⟩
  | d, d' :: p => by
      rw [cusps_cons_cons]
      constructor
      · intro h
        cases h with
        | cons chain forward rest =>
            obtain ⟨⟨b, -, hb⟩, h0⟩ := dartChain_cusp_iff.mp rest
            exact ⟨⟨b, rfl, chain, hb⟩, by rw [cuspNum_eq_zero_iff.mpr forward, h0]⟩
      · rintro ⟨⟨b, -, hd', hb⟩, h0⟩
        have h1 : G.cuspNum d d' = 0 := by omega
        have h2 : G.cusps (d' :: p) = 0 := by omega
        exact .cons hd' (cuspNum_eq_zero_iff.mp h1) (dartChain_cusp_iff.mpr ⟨⟨b, rfl, hb⟩, h2⟩)

/-- The interface's vertices of a non-empty walk are its `vlist`. -/
theorem verts_eq {a b : V} (h : G.IsWalk a p b) (hp : p ≠ []) : G.verts p = G.vlist a p := by
  obtain ⟨l, hl⟩ : ∃ l, p.getLast? = some l := Option.isSome_iff_exists.mp (by simpa using hp)
  rw [h.vlist_eq, verts, hl, Option.map_some, h.head_getLast hl]
  rfl

theorem isCycle_iff : G.IsCycle p ↔ ∃ v, G.IsCycleAt v p := by
  constructor
  · rintro ⟨hne, ⟨hc, he⟩, ht, hcl⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨b, hb⟩ := dartChain_false_iff.mp hc
    have hlast := hb.head_getLast (List.getLast?_eq_some_getLast hne)
    have hbv : b = G.tail d := hlast.symm.trans hcl
    subst hbv
    exact ⟨G.tail d, hne, hb, he, hb.perm_tail_head.nodup ht⟩
  · rintro ⟨v, h⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil h.ne_nil
    have hv : G.tail d = v := h.walk.1
    subst hv
    refine ⟨h.ne_nil, ⟨dartChain_false_iff.mpr ⟨_, h.walk⟩, h.edges⟩, h.tails, ?_⟩
    exact h.walk.head_getLast (List.getLast?_eq_some_getLast _)

theorem cuspFreeCycle_iff : G.CuspFreeCycle p ↔ ∃ v, G.IsCycleAt v p ∧ G.closedCusps p = 0 := by
  rw [CuspFreeCycle, isCycle_iff]
  constructor
  · rintro ⟨⟨v, hv⟩, hne, hc, -, hcl⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨v, hv, ?_⟩
    have hcl' : ¬ G.Cusp ((d :: r).getLast hne) d := hcl
    rw [closedCusps, (dartChain_cusp_iff.mp hc).2,
      junc_eq (List.getLast?_eq_some_getLast hne) rfl, cuspNum_eq_zero_iff.mpr hcl']
  · rintro ⟨v, hv, h0⟩
    have hc0 : G.cusps p = 0 := by unfold closedCusps at h0; omega
    have hj0 : G.junc p p = 0 := by unfold closedCusps at h0; omega
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hv.ne_nil
    have htd : G.tail d = v := hv.walk.1
    subst htd
    refine ⟨⟨_, hv⟩, hv.ne_nil, dartChain_cusp_iff.mpr ⟨⟨_, hv.walk⟩, hc0⟩, ?_, ?_⟩
    · exact hv.walk.head_getLast (List.getLast?_eq_some_getLast _)
    · rw [junc_eq (List.getLast?_eq_some_getLast hv.ne_nil) rfl, cuspNum_eq_zero_iff] at hj0
      exact hj0

/-- A cycle with no cusp, the closing one included, is the interface's cusp-free cycle. -/
theorem IsCycleAt.cuspFreeCycle {v : V} (h : G.IsCycleAt v p) (h0 : G.closedCusps p = 0) :
    G.CuspFreeCycle p :=
  cuspFreeCycle_iff.mpr ⟨v, h, h0⟩

theorem simpleOpen_iff : G.SimpleOpen p ↔ ∃ a b, p ≠ [] ∧ G.IsPath a p b := by
  constructor
  · rintro ⟨hne, ⟨hc, -⟩, hnd⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨b, hb⟩ := dartChain_false_iff.mp hc
    exact ⟨_, b, hne, hb, by rwa [← verts_eq hb hne]⟩
  · rintro ⟨a, b, hne, hp⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    have htd : G.tail d = a := hp.1.1
    subst htd
    exact ⟨hne, ⟨dartChain_false_iff.mpr ⟨b, hp.1⟩, hp.edges_nodup⟩, by rw [verts_eq hp.1 hne]; exact hp.2⟩

/-- **The interface's `↱`**, read through paths: a non-empty cusp-free path from `x.1` to `y.1`,
with starting colour not `x.2` and ending colour `y.2`. -/
theorem reachesVia_iff {x y : V × Nat} :
    G.ReachesVia x y p ↔ p ≠ [] ∧ G.IsPath x.1 p y.1 ∧ G.cusps p = 0 ∧
      G.startColour p ≠ some x.2 ∧ G.endColour p = some y.2 := by
  constructor
  · rintro ⟨hne, ⟨-, -, hnd⟩, hcf, hx, hxc, hy, hyc⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨⟨b, hb⟩, h0⟩ := dartChain_cusp_iff.mp hcf
    have hlast := List.getLast?_eq_some_getLast hne
    have hby : b = y.1 := (hb.head_getLast hlast).symm.trans hy
    subst hby
    simp only [List.head_cons] at hx hxc
    rw [hx] at hb
    refine ⟨hne, ⟨hb, by rwa [← verts_eq hb hne]⟩, h0, ?_, ?_⟩
    · simpa using hxc
    · rw [endColour_eq hlast, hyc]
  · rintro ⟨hne, hp, h0, hxc, hyc⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    have htd : G.tail d = x.1 := hp.1.1
    have hlast := List.getLast?_eq_some_getLast hne
    refine ⟨hne, simpleOpen_iff.mpr ⟨_, _, hne, hp⟩, ?_, htd, ?_, ?_, ?_⟩
    · rw [← htd] at hp
      exact dartChain_cusp_iff.mpr ⟨⟨_, hp.1⟩, h0⟩
    · intro h
      apply hxc
      simp only [List.head_cons] at h
      rw [startColour_cons, h]
    · exact hp.1.head_getLast hlast
    · rw [endColour_eq hlast] at hyc
      exact Option.some.inj hyc

end Interface

end CGraph

end TranscendentalSyntax.MLL.LocalYeo
