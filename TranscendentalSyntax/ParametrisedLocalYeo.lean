import TranscendentalSyntax.CuspCounting

/-!
# The parametrised Local Yeo theorem

DLTV's §2.3 and §3, where DLTV is Di Guardia, Laurent, Tortora de Falco and Vaux Auclair, *Yeo's
Theorem for Locally Colored Graphs: the Path to Sequentialization in Linear Logic*,
arXiv:2603.03262v1. It is stated for the graphs of `LocallyColouredGraphs`, with DLTV's proofs
step by step.

- **Fact 2.3** (`IsCycleAt.fact_2_3`).
- **Lemma 2.5, cusp minimisation** (`cuspMinimisation`). It is proved from its oriented case
  (`cuspMinimisation_oriented`), which names Remark 2.6's two cycles.
- **`M_v`** (`MinCycle`), and "the set Mv is empty if and only if v is splitting"
  (`exists_minCycle_iff`). Splitting vertices are in DLTV's own form, by cycles (`Splitting`,
  `HasCuspAt`), and also in their form on cycles with a source (`splitting_iff`).
- **Corollary 2.7, cusp cycling** (`MinCycle.cuspCycling`).
- **Lemma 3.3** (`reachesVia_append`), and **Lemma 3.4**: `◁` is a strict order (`before_irrefl`,
  `before_trans`).
- **Proposition 3.5** (`exists_cuspPoint_before`), and **Theorem 3.6, the parametrised Local Yeo
  theorem** (`splitting_of_maximal`).
- **Lemma 3.7, terminality**, in DLTV's form (`lemma_3_7`), and under the global hypothesis that
  there is no cusp-free cycle (`before_along`).

All are stated for `LocallyColouredGraph`, under the scope that `LocalYeoPrinciple`'s header
sets out: edge-supported, with total edges and no loops.

**Its place.** Public theory (role P) in the main library, for its own mathematical content. The
parametrised Local Yeo theorem finds splitting vertices in locally coloured graphs with no
alternating cycle. DLTV §4 derives Yeo's theorem and its classical variants from it, among them
Kotzig's theorem on unique perfect matchings. Its form with a parameter `P` is what makes
sequentialisation follow: a `◁`-maximal element of a well-chosen `P` gives a splitting terminal
vertex (#58, C3; promotion package 5).

**Sources.** Quotations are from DLTV, with the page of the arXiv PDF.
- Fact 2.3, §2.2, p. 7: "Let ω be a cycle with no cusp at its source, and α a color. Then α is not
  the starting color of ω or α is not the starting color of ω." The second ω is the reverse of ω,
  barred in the PDF.
- §2.2, p. 7: "We call splitting a vertex v such that any cycle containing it has a cusp at v."
  (`Splitting`.)
- Lemma 2.5, §2.3, pp. 7–8: "Fix a partial graph G with a local coloring. Assume ω is a cycle
  starting from a vertex v, with no cusp at v but containing a cusp of vertex u and color α.
  Suppose there exists a simple open cusp-free path q starting from u not with color α, and ending
  on a vertex x of ω (and with no other vertex in common with ω than u and x). Then either there
  exists a cusp-free cycle having q as a sub-path or there exists a cycle with source v, with no
  cusp at v and with strictly less cusps than ω." The cusp-free cycle found has `q` as a prefix.
- Remark 2.6, §2.3, p. 8: "changing if necessary the orientation of ω, the cycles we are looking
  for are q · ω (x,u) and ω(v1 ,u) · q · ω(x,v2)."
- §2.3, p. 8: "Observe that the set Mv is empty if and only if v is splitting." DLTV give no proof;
  `splitting_iff` rotates a cycle through `v` to start at `v` [derived].
- Corollary 2.7, §2.3, p. 8: "Fix a partial graph G with a local coloring, v a vertex of G, and
  ω ∈ Mv . Assume ω contains a cusp (f1 , κ, f2 ) of color α, and that there is a simple open
  cusp-free path q starting from κ not with color α, and ending on a vertex u of ω. Then there
  exists a cusp-free cycle containing κ in G." The cycle found has source κ.
- Lemma 3.3, §3.1, p. 11: "If (v, α) ◁ (u, β) and (u, β) ↱ (x, τ ) then (v, α) ↱ (x, τ )", along
  `p · q`.
- Lemma 3.4, §3.1, p. 11: "The relation ◁ is a strict partial order on vertex-color pairs."
- Proposition 3.5, §3.1, p. 11: "Let v be a non-splitting vertex of a locally colored partial
  graph with no cusp-free cycle. For any color α there exists a cusp-point (u, β) such that
  (v, α) ◁ (u, β)."
- Theorem 3.6, §3.1, p. 11. `LocalYeoPrinciple` quotes it, with Lemma 3.7 (§3.2, p. 12).
  - `P` is any predicate on vertex-colour pairs; no finiteness is used, as in DLTV's proof.
  - That the maximal pair is in `P` is not used either [derived]: `splitting_of_maximal` keeps the
    hypothesis, as `_hx`.

The bookkeeping of lists that DLTV leave to their figures is our own: where `x` lies on `ω`, why
the three cycles are cycles, and the arithmetic of cusps.

**Changes from the research proofs.** The research module `TranscendentalSyntax/LocalYeoCusps.lean`
of branch `research/c3-cell-nets` at 59f08f1, whole. It is unchanged but for the names of #413:
`LocalYeo.CGraph` is `LocallyColouredGraph`, in namespace `TranscendentalSyntax.MLL`. Its role
moves from S on the research branch to P, for the reason above.
-/

namespace TranscendentalSyntax.MLL

namespace LocallyColouredGraph

variable {V : Type} {G : LocallyColouredGraph V}

/-! ## Cycles: their ends -/

section CycleEnds

variable {v : V} {ω : List G.Dart}

/-- The last and first traversals of a cycle are on different edges. -/
theorem IsCycleAt.last_ne_first (h : G.IsCycleAt v ω) :
    ∀ d ∈ ω.getLast?, ∀ d' ∈ ω.head?, d.1 ≠ d'.1 := by
  obtain ⟨a, b, r, rfl⟩ := h.exists_cons_cons
  intro d hd d' hd' he
  have hd'a : d' = a := by simpa using hd'.symm
  subst hd'a
  have hmem : d ∈ b :: r := by
    rw [List.getLast?_cons_cons] at hd
    exact List.mem_of_mem_getLast? hd
  have hnd := h.edges
  rw [List.map_cons, List.nodup_cons] at hnd
  exact hnd.1 (he ▸ List.mem_map_of_mem hmem)

/-- With no cusp at its source, a cycle's ending colour is not its starting colour. -/
theorem IsCycleAt.endColour_ne (h : G.IsCycleAt v ω) (hv : G.junc ω ω = 0) :
    G.endColour ω ≠ G.startColour ω :=
  colour_ne_of_junc_eq_zero hv h.ne_nil h.ne_nil h.last_ne_first

/-- **Fact 2.3** (DLTV): at the source of a cycle with no cusp there, a colour is not the starting
colour of the cycle, or not that of its reverse. -/
theorem IsCycleAt.fact_2_3 (h : G.IsCycleAt v ω) (hv : G.junc ω ω = 0) (α : Nat) :
    G.startColour ω ≠ some α ∨ G.startColour (G.reversePath ω) ≠ some α := by
  rw [startColour_reversePath]
  by_cases hs : G.startColour ω = some α
  · exact Or.inr (fun he => h.endColour_ne hv (he.trans hs.symm))
  · exact Or.inl hs

/-- A prefix of a cycle that stops before the source is a path. -/
theorem IsCycleAt.prefix_path {u : V} {A B : List G.Dart} (h : G.IsCycleAt v (A ++ B))
    (hA : G.IsWalk v A u) (hBne : B ≠ []) : G.IsPath v A u := by
  refine ⟨hA, ?_⟩
  obtain ⟨b, hA', hB⟩ := isWalk_append.mp h.walk
  have hb := hA'.unique hA
  subst hb
  have hH := h.heads
  rw [List.map_append, List.nodup_append] at hH
  simp only [vlist, List.nodup_cons]
  exact ⟨fun hv => hH.2.2 v hv v (hB.end_mem_map_head hBne) rfl, hH.1⟩

end CycleEnds

/-! ## Lemma 2.5: cusp minimisation -/

/-- **Lemma 2.5, oriented, with Remark 2.6's cycles** (DLTV). The cycle `ω = A ++ B ++ C` has
source `v` and no cusp there, and a cusp at `u`, where `A` ends and `B` starts. The cusp-free path
`q` goes from `u`, not with the cusp's colour, to `x`, where `B` ends, and meets `ω` only at `u`
and `x`; if `x = v` (`C = []`), `q`'s ending colour is not `ω`'s starting colour. Then
`q · ω̄(x,u)` is a cusp-free cycle, or `ω(v,u) · q · ω(x,v)` is a cycle with source `v`, no cusp
there, and fewer cusps than `ω`. -/
theorem cuspMinimisation_oriented {v u x : V} {A B C q : List G.Dart}
    (hω : G.IsCycleAt v (A ++ B ++ C))
    (hA : G.IsWalk v A u) (hB : G.IsWalk u B x) (hC : G.IsWalk x C v)
    (hAne : A ≠ []) (hBne : B ≠ [])
    (hcusp : G.junc A B = 1) (hv : G.junc (A ++ B ++ C) (A ++ B ++ C) = 0)
    (hq : G.IsPath u q x) (hqne : q ≠ []) (hq0 : G.cusps q = 0)
    (hqα : G.startColour q ≠ G.endColour A)
    (hqω : ∀ y ∈ G.vlist u q, y ∈ G.vlist v (A ++ B ++ C) → y = u ∨ y = x)
    (hx : C = [] → G.junc q A = 0) :
    (G.IsCycleAt u (q ++ G.reversePath B) ∧ G.closedCusps (q ++ G.reversePath B) = 0) ∨
      (G.IsCycleAt v (A ++ q ++ C) ∧ G.junc (A ++ q ++ C) (A ++ q ++ C) = 0 ∧
        G.closedCusps (A ++ q ++ C) < G.closedCusps (A ++ B ++ C)) := by
  -- the vertices of `ω`, part by part
  have hH := hω.heads
  rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hH
  obtain ⟨⟨hHA, hHB, dAB⟩, hHC, dABC⟩ := hH
  have dAC : ∀ a ∈ A.map G.head, ∀ c ∈ C.map G.head, a ≠ c :=
    fun a ha c hc => dABC a (List.mem_append_left _ ha) c hc
  have dBC : ∀ b ∈ B.map G.head, ∀ c ∈ C.map G.head, b ≠ c :=
    fun b hb c hc => dABC b (List.mem_append_right _ hb) c hc
  -- the edges of `ω`, part by part
  have hE := hω.edges
  rw [List.map_append, List.map_append, List.nodup_append] at hE
  obtain ⟨-, -, eABC⟩ := hE
  have eBC : ∀ b ∈ B, ∀ c ∈ C, b.1 ≠ c.1 := fun b hb c hc =>
    eABC b.1 (List.mem_append_right _ (List.mem_map_of_mem hb)) c.1 (List.mem_map_of_mem hc)
  have huA : u ∈ A.map G.head := hA.end_mem_map_head hAne
  have hxB : x ∈ B.map G.head := hB.end_mem_map_head hBne
  have hux : u ≠ x := hq.ne hqne
  have hvBC : v ∈ B.map G.head ∨ v ∈ C.map G.head := by
    by_cases hCn : C = []
    · subst hCn
      have : x = v := hC
      subst this
      exact Or.inl hxB
    · exact Or.inr (hC.end_mem_map_head hCn)
  have hvA : v ∉ A.map G.head := by
    intro hv'
    rcases hvBC with h | h
    · exact dAB v hv' v h rfl
    · exact dAC v hv' v h rfl
  have hω_mem : ∀ y, y ∈ G.vlist v (A ++ B ++ C) ↔
      y = v ∨ y ∈ A.map G.head ∨ y ∈ B.map G.head ∨ y ∈ C.map G.head := by
    intro y
    simp only [vlist, List.map_append, List.mem_cons, List.mem_append, or_assoc]
  -- the three parts are paths
  have pA : G.IsPath v A u := ⟨hA, by
    simp only [vlist, List.nodup_cons]
    exact ⟨hvA, hHA⟩⟩
  have pB : G.IsPath u B x := ⟨hB, by
    simp only [vlist, List.nodup_cons]
    exact ⟨fun h => dAB u huA u h rfl, hHB⟩⟩
  have pC : G.IsPath x C v := ⟨hC, by
    simp only [vlist, List.nodup_cons]
    exact ⟨fun h => dBC x hxB x h rfl, hHC⟩⟩
  have huq : u ∉ q.map G.head := by
    have := hq.2
    simp only [vlist, List.nodup_cons] at this
    exact this.1
  have hcol : G.endColour A = G.startColour B := colour_eq_of_junc_eq_one hcusp
  -- the parts' vertices are vertices of `ω`
  have hAω : ∀ y ∈ G.vlist v A, y ∈ G.vlist v (A ++ B ++ C) := by
    intro y hy
    rw [hω_mem]
    rcases mem_vlist.mp hy with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hBω : ∀ y ∈ G.vlist u B, y ∈ G.vlist v (A ++ B ++ C) := by
    intro y hy
    rw [hω_mem]
    rcases mem_vlist.mp hy with h | h
    · exact Or.inr (Or.inl (h ▸ huA))
    · exact Or.inr (Or.inr (Or.inl h))
  have hCω : ∀ y ∈ G.vlist x C, y ∈ G.vlist v (A ++ B ++ C) := by
    intro y hy
    rw [hω_mem]
    rcases mem_vlist.mp hy with h | h
    · exact Or.inr (Or.inr (Or.inl (h ▸ hxB)))
    · exact Or.inr (Or.inr (Or.inr h))
  -- **`q` shares no edge with `ω`**: such an edge would join `u` to `x`, and leave `u` with the
  -- cusp's colour
  have key : ∀ e ∈ q, ∀ f ∈ A ++ B ++ C, e.1 ≠ f.1 := by
    intro e he f hf hef
    have hends : ∀ y, G.tail e = y ∨ G.head e = y → y = u ∨ y = x := by
      intro y hy
      apply hqω y
      · rcases hy with rfl | rfl
        · exact hq.1.tail_mem he
        · exact head_mem_vlist he
      · rcases ends_of_fst_eq hef.symm hy with h | h
        · exact h ▸ hω.walk.tail_mem hf
        · exact h ▸ head_mem_vlist hf
    have htouch : G.tail e = u ∨ G.head e = u := by
      rcases hends _ (Or.inl rfl) with h | h
      · exact Or.inl h
      · rcases hends _ (Or.inr rfl) with h' | h'
        · exact Or.inr h'
        · exact absurd (h.trans h'.symm) (tail_ne_head e)
    obtain ⟨hqe, hte⟩ := hq.touch_start he htouch
    have hstart : G.startColour q = some (G.tailColour e) := startColour_eq hqe
    have hfu : G.tail f = u ∨ G.head f = u := ends_of_fst_eq hef.symm htouch
    rcases List.mem_append.mp hf with hf | hf
    · rcases List.mem_append.mp hf with hf | hf
      · -- `f` is the last edge of `A`, so `e` is its back
        obtain ⟨hAf, hhf⟩ := pA.touch_end hf hfu
        have hfb : f = G.back e :=
          eq_of_fst_eq_of_head_eq (by rw [back_fst]; exact hef.symm)
            (by rw [head_back, hte, hhf])
        apply hqα
        rw [hstart, endColour_eq hAf, hfb, headColour_back]
      · -- `f` is the first edge of `B`, so it is `e`
        obtain ⟨hBf, htf⟩ := pB.touch_start hf hfu
        have hfe : e = f := eq_of_fst_eq_of_tail_eq hef (hte.trans htf.symm)
        apply hqα
        rw [hstart, hcol, startColour_eq hBf, hfe]
    · -- `C` does not visit `u`
      have huC : u ∈ G.vlist x C := by
        rcases hfu with h | h
        · exact h ▸ hC.tail_mem hf
        · exact h ▸ head_mem_vlist hf
      rcases mem_vlist.mp huC with h | h
      · exact hux h
      · exact dAC u huA u h rfl
  have keyLast : ∀ l ∈ q.getLast?, ∀ f ∈ A ++ B ++ C, l.1 ≠ f.1 :=
    fun l hl f hf => key l (List.mem_of_mem_getLast? hl) f hf
  have keyHead : ∀ l ∈ q.head?, ∀ f ∈ A ++ B ++ C, l.1 ≠ f.1 :=
    fun l hl f hf => key l (List.mem_of_mem_head? hl) f hf
  -- **the cycle `q · ω̄(x,u)`**
  have hd : G.IsCycleAt u (q ++ G.reversePath B) := by
    refine isCycleAt_append hq pB.reverse hqne ?_ ?_
    · intro y hy hy'
      rw [mem_vlist_reverse hB] at hy'
      exact hqω y hy (hBω y hy')
    · intro e he f hf
      rw [head?_reversePath, Option.mem_def, Option.map_eq_some_iff] at hf
      obtain ⟨l, hl, rfl⟩ := hf
      rw [back_fst]
      exact keyLast e he l
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_getLast? hl)))
  -- **the cycle `ω(v,u) · q · ω(x,v)`**
  have hω' : G.IsCycleAt v (A ++ q ++ C) := by
    by_cases hCn : C = []
    · subst hCn
      have hxv : x = v := hC
      subst hxv
      rw [List.append_nil]
      refine isCycleAt_append pA hq hAne ?_ ?_
      · intro y hy hy'
        rcases hqω y hy' (hAω y hy) with h | h
        · exact Or.inr h
        · exact Or.inl h
      · intro f hf e he h
        exact keyHead e he f
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hf))) h.symm
    · have hvC : v ∈ C.map G.head := hC.end_mem_map_head hCn
      have hxv : x ≠ v := fun hxv' => dBC x hxB x (hxv' ▸ hvC) rfl
      have pAq : G.IsPath v (A ++ q) x := by
        refine pA.append hq ?_
        intro y hy hy'
        rcases hqω y hy' (hAω y hy) with h | h
        · exact h
        · subst h
          rcases mem_vlist.mp hy with h | h
          · exact absurd h hxv
          · exact absurd rfl (dAB y h y hxB)
      refine isCycleAt_append pAq pC (by simp [hAne]) ?_ ?_
      · intro y hy hy'
        rw [vlist_append, List.mem_append] at hy
        rcases hy with hy | hy
        · rcases mem_vlist.mp hy with h | h
          · exact Or.inl h
          · rcases mem_vlist.mp hy' with h' | h'
            · subst h'
              exact absurd rfl (dAB y h y hxB)
            · exact absurd rfl (dAC y h y h')
        · rcases hqω y (List.mem_cons_of_mem _ hy) (hCω y hy') with h | h
          · subst h
            exact absurd hy huq
          · exact Or.inr h
      · intro e he f hf
        rw [List.getLast?_append] at he
        obtain ⟨l, hl⟩ : ∃ l, q.getLast? = some l :=
          Option.isSome_iff_exists.mp (by simpa using hqne)
        rw [hl] at he
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at he
        have hl' : q.getLast? = some e := by rw [hl, he]
        exact keyLast e hl' f (List.mem_append_right _ (List.mem_of_mem_head? hf))
  -- no cusp at `v` on the new cycle
  have hj' : G.junc (A ++ q ++ C) (A ++ q ++ C) = 0 := by
    by_cases hCn : C = []
    · subst hCn
      rw [List.append_nil, junc_append_left hqne, junc_append_right hAne]
      exact hx rfl
    · rw [junc_append_left hCn, List.append_assoc, junc_append_right hAne]
      rw [junc_append_left hCn, List.append_assoc, junc_append_right hAne] at hv
      exact hv
  -- counting cusps
  have hAq : G.junc A q = 0 := junc_eq_zero_of_colour (Ne.symm hqα)
  have cω : G.closedCusps (A ++ B ++ C) =
      G.cusps A + 1 + G.cusps B + G.junc B C + G.cusps C := by
    unfold closedCusps
    rw [hv, cusps_append, cusps_append, junc_append_left hBne, hcusp]
    omega
  have cω' : G.closedCusps (A ++ q ++ C) = G.cusps A + G.junc q C + G.cusps C := by
    unfold closedCusps
    rw [hj', cusps_append, cusps_append, junc_append_left hqne, hAq, hq0]
    omega
  have cd : G.closedCusps (q ++ G.reversePath B) =
      G.junc q (G.reversePath B) + G.cusps B := by
    unfold closedCusps
    have hrB : G.reversePath B ≠ [] := by simpa using hBne
    rw [cusps_append, hq0, cusps_reversePath, junc_append_left hrB, junc_append_right hqne,
      junc_eq_zero_of_colour (p := G.reversePath B) (q := q)
        (by rw [endColour_reversePath, ← hcol]; exact Ne.symm hqα)]
    omega
  by_cases hlt : G.closedCusps (A ++ q ++ C) < G.closedCusps (A ++ B ++ C)
  · exact Or.inr ⟨hω', hj', hlt⟩
  · left
    refine ⟨hd, ?_⟩
    have hCn : C ≠ [] := by
      intro hCn
      subst hCn
      apply hlt
      rw [cω, cω']
      simp only [junc_nil_right, cusps_nil]
      omega
    have hqC1 : G.junc q C = 1 := by
      have := junc_le_one (G := G) (p := q) (q := C)
      omega
    have hB0 : G.cusps B = 0 := by
      have := junc_le_one (G := G) (p := q) (q := C)
      omega
    have hBC0 : G.junc B C = 0 := by
      have := junc_le_one (G := G) (p := q) (q := C)
      omega
    have hqB : G.junc q (G.reversePath B) = 0 := by
      apply junc_eq_zero_of_colour
      rw [startColour_reversePath, colour_eq_of_junc_eq_one hqC1]
      intro h
      apply colour_ne_of_junc_eq_zero hBC0 hBne hCn
        (fun b hb c hc => eBC b (List.mem_of_mem_getLast? hb) c (List.mem_of_mem_head? hc))
      exact h.symm
    rw [cd, hqB, hB0]

/-- **Lemma 2.5, cusp minimisation** (DLTV). On a cycle `ω` with source `v` and no cusp there,
take a cusp at `u`, where `A` ends and `B` starts, and a cusp-free path `q` from `u`, not with the
cusp's colour, to a vertex `x` of `ω`, meeting `ω` only at `u` and `x`. Then there is a cusp-free
cycle with `q` as a prefix, or a cycle with source `v`, no cusp at `v`, and fewer cusps than
`ω`. -/
theorem cuspMinimisation {v u x : V} {A B q : List G.Dart}
    (hω : G.IsCycleAt v (A ++ B)) (hv : G.junc (A ++ B) (A ++ B) = 0)
    (hA : G.IsWalk v A u) (hAne : A ≠ []) (hBne : B ≠ [])
    (hcusp : G.junc A B = 1)
    (hq : G.IsPath u q x) (hqne : q ≠ []) (hq0 : G.cusps q = 0)
    (hqα : G.startColour q ≠ G.endColour A)
    (hqω : ∀ y ∈ G.vlist u q, y ∈ G.vlist v (A ++ B) → y = u ∨ y = x)
    (hx : x ∈ G.vlist v (A ++ B)) :
    (∃ r, G.IsCycleAt u (q ++ r) ∧ G.closedCusps (q ++ r) = 0) ∨
      ∃ ω', G.IsCycleAt v ω' ∧ G.junc ω' ω' = 0 ∧ G.closedCusps ω' < G.closedCusps (A ++ B) := by
  obtain ⟨b, hA', hB⟩ := isWalk_append.mp hω.walk
  have hb := hA.unique hA'
  subst hb
  have hux : u ≠ x := hq.ne hqne
  have hcol : G.endColour A = G.startColour B := colour_eq_of_junc_eq_one hcusp
  have hrev : G.reversePath (A ++ B) = G.reversePath B ++ G.reversePath A := reversePath_append A B
  have hωr : G.IsCycleAt v (G.reversePath (A ++ B)) := hω.reverse
  have hvr : G.junc (G.reversePath (A ++ B)) (G.reversePath (A ++ B)) = 0 := by
    rw [junc_reversePath]
    exact hv
  have hqαr : G.startColour q ≠ G.endColour (G.reversePath B) := by
    rw [endColour_reversePath, ← hcol]
    exact hqα
  have hqωr : ∀ y ∈ G.vlist u q, y ∈ G.vlist v (G.reversePath (A ++ B)) → y = u ∨ y = x := by
    intro y hy hy'
    rw [mem_vlist_reverse hω.walk] at hy'
    exact hqω y hy hy'
  have hcount : G.closedCusps (G.reversePath (A ++ B)) = G.closedCusps (A ++ B) :=
    closedCusps_reversePath _
  rw [vlist_append, List.mem_append] at hx
  by_cases hxB : x ∈ B.map G.head
  · -- `x` lies on `B`: cut `B` there
    obtain ⟨B₁, C, rfl, hB₁ne, hB₁, hC⟩ := hB.split_at_head hxB
    by_cases hflip : C = [] ∧ G.junc q A ≠ 0
    · -- `x = v`, and `q`'s ending colour is `ω`'s starting colour: reverse `ω`
      obtain ⟨rfl, hqA⟩ := hflip
      have hxv : x = v := hC
      subst hxv
      rw [List.append_nil] at hω hv hrev hωr hvr hqωr hcount hcusp hqαr ⊢
      have hqA1 : G.junc q A = 1 := by
        have := junc_le_one (G := G) (p := q) (q := A)
        omega
      have hfact : G.endColour B₁ ≠ G.startColour A := by
        have := hω.endColour_ne hv
        rwa [endColour_append hB₁ne, startColour_append hAne] at this
      rcases cuspMinimisation_oriented (A := G.reversePath B₁) (B := G.reversePath A) (C := [])
          (by rw [List.append_nil, ← hrev]; exact hωr) hB₁.reverse hA.reverse rfl
          (by simpa using hB₁ne) (by simpa using hAne)
          (by rw [junc_reversePath]; exact hcusp)
          (by rw [List.append_nil, ← hrev]; exact hvr)
          hq hqne hq0 hqαr (by rw [List.append_nil, ← hrev]; exact hqωr)
          (fun _ => junc_eq_zero_of_colour (by
            rw [startColour_reversePath, colour_eq_of_junc_eq_one hqA1]
            exact Ne.symm hfact)) with h | h
      · exact Or.inl ⟨_, h⟩
      · refine Or.inr ⟨_, h.1, h.2.1, ?_⟩
        rw [List.append_nil, ← hcount, hrev]
        simpa using h.2.2
    · have hx' : C = [] → G.junc q A = 0 := fun hC0 => by
        by_cases h0 : G.junc q A = 0
        · exact h0
        · exact absurd ⟨hC0, h0⟩ hflip
      rw [← List.append_assoc] at hω hv hqω ⊢
      rcases cuspMinimisation_oriented hω hA hB₁ hC hAne hB₁ne
        (by rwa [junc_append_right hB₁ne] at hcusp) hv hq hqne hq0 hqα hqω hx' with h | h
      · exact Or.inl ⟨_, h⟩
      · exact Or.inr ⟨_, h⟩
  · -- `x` lies on `A`, strictly between `v` and `u`: reverse `ω`
    have hxA : x ∈ A.map G.head := by
      rcases hx with hx | hx
      · rcases mem_vlist.mp hx with h | h
        · subst h
          exact absurd (hB.end_mem_map_head hBne) hxB
        · exact h
      · exact absurd hx hxB
    obtain ⟨A₀, A₁, rfl, hA₀ne, hA₀, hA₁⟩ := hA.split_at_head hxA
    have hA₁ne : A₁ ≠ [] := by
      intro h
      subst h
      exact hux hA₁.symm
    have hrev' : G.reversePath (A₀ ++ A₁ ++ B) =
        G.reversePath B ++ G.reversePath A₁ ++ G.reversePath A₀ := by
      simp [List.append_assoc]
    rw [hrev'] at hωr hvr hqωr
    rcases cuspMinimisation_oriented (A := G.reversePath B) (B := G.reversePath A₁)
        (C := G.reversePath A₀) hωr hB.reverse hA₁.reverse hA₀.reverse
        (by simpa using hBne) (by simpa using hA₁ne)
        (by rw [junc_reversePath, ← junc_append_left (p := A₀) hA₁ne]; exact hcusp)
        hvr hq hqne hq0 hqαr hqωr (fun h => absurd (by simpa using h) hA₀ne) with h | h
    · exact Or.inl ⟨_, h⟩
    · refine Or.inr ⟨_, h.1, h.2.1, ?_⟩
      rw [← hcount, hrev']
      exact h.2.2

/-! ## `M_v`, and splitting vertices -/

/-- **`M_v`** (DLTV §2.3): `ω` is a cycle with source `v`, its last and first edges make no cusp
at `v`, and no such cycle has fewer cusps. -/
def MinCycle (G : LocallyColouredGraph V) (v : V) (ω : List G.Dart) : Prop :=
  G.IsCycleAt v ω ∧ G.junc ω ω = 0 ∧
    ∀ ω', G.IsCycleAt v ω' → G.junc ω' ω' = 0 → G.closedCusps ω ≤ G.closedCusps ω'

/-- `ω`, read as a closed path, **has a cusp at `v`**: two consecutive traversals, the last and the
first included, meet at `v` and make a cusp. -/
def HasCuspAt (G : LocallyColouredGraph V) (ω : List G.Dart) (v : V) : Prop :=
  ∃ A B, ω = A ++ B ∧ (∃ d ∈ A.getLast?, G.head d = v) ∧ G.junc (B ++ A) (B ++ A) = 1

/-- **A splitting vertex** (DLTV §2.2): "any cycle containing it has a cusp at v". -/
def Splitting (G : LocallyColouredGraph V) (v : V) : Prop :=
  ∀ ω, G.IsCycle ω → v ∈ G.verts ω → G.HasCuspAt ω v

/-- **Splitting, on cycles with a source**: every cycle with source `v` has a cusp at `v`. Cycles
through `v` are rotated to start there. -/
theorem splitting_iff {v : V} : G.Splitting v ↔ ∀ ω, G.IsCycleAt v ω → G.junc ω ω ≠ 0 := by
  constructor
  · intro h ω hω
    obtain ⟨A, B, rfl, ⟨d, hd, hdv⟩, hj⟩ := h _ (isCycle_iff.mpr ⟨v, hω⟩)
      (by rw [verts_eq hω.walk hω.ne_nil]; exact start_mem_vlist v _)
    by_cases hB : B = []
    · subst hB
      rw [List.nil_append] at hj
      rw [List.append_nil, hj]
      decide
    · exfalso
      obtain ⟨b, hA, hB'⟩ := isWalk_append.mp hω.walk
      have hdb : b = v := (hA.head_getLast hd).symm.trans hdv
      subst hdb
      have hH := hω.heads
      rw [List.map_append, List.nodup_append] at hH
      exact hH.2.2 b (hdv ▸ List.mem_map_of_mem (List.mem_of_mem_getLast? hd)) b
        (hB'.end_mem_map_head hB) rfl
  · intro h ω hω hvω
    obtain ⟨w, hw⟩ := isCycle_iff.mp hω
    rw [verts_eq hw.walk hw.ne_nil] at hvω
    obtain ⟨A, B, rfl, hA, hB⟩ := hw.walk.split_at_vlist hvω
    have hrot := hw.rotate hA
    have hj : G.junc (B ++ A) (B ++ A) = 1 := by
      have := h _ hrot
      have := junc_le_one (G := G) (p := B ++ A) (q := B ++ A)
      omega
    by_cases hAn : A = []
    · subst hAn
      have hwv : w = v := hA
      subst hwv
      refine ⟨B, [], by simp, ?_, by simpa using hj⟩
      obtain ⟨l, hl⟩ : ∃ l, B.getLast? = some l :=
        Option.isSome_iff_exists.mp (by simpa using hw.ne_nil)
      exact ⟨l, hl, hB.head_getLast hl⟩
    · obtain ⟨l, hl⟩ : ∃ l, A.getLast? = some l :=
        Option.isSome_iff_exists.mp (by simpa using hAn)
      exact ⟨A, B, rfl, ⟨l, hl, hA.head_getLast hl⟩, hj⟩

private theorem exists_min_aux {α : Type} (Q : α → Prop) (f : α → Nat) :
    ∀ n, (∃ a, Q a ∧ f a ≤ n) → ∃ a, Q a ∧ ∀ b, Q b → f a ≤ f b
  | 0, ⟨a, ha, h⟩ => ⟨a, ha, fun b _ => by omega⟩
  | n + 1, ⟨a, ha, h⟩ => by
      by_cases h' : ∃ a, Q a ∧ f a ≤ n
      · exact exists_min_aux Q f n h'
      · refine ⟨a, ha, fun b hb => ?_⟩
        by_cases hfb : f b ≤ n
        · exact absurd ⟨b, hb, hfb⟩ h'
        · omega

/-- **"the set Mv is empty if and only if v is splitting"** (DLTV §2.3). -/
theorem exists_minCycle_iff {v : V} : (∃ ω, G.MinCycle v ω) ↔ ¬ G.Splitting v := by
  rw [splitting_iff]
  constructor
  · rintro ⟨ω, hω, hj, -⟩ h
    exact h ω hω hj
  · intro h
    have : ∃ ω, G.IsCycleAt v ω ∧ G.junc ω ω = 0 := by
      by_cases h' : ∃ ω, G.IsCycleAt v ω ∧ G.junc ω ω = 0
      · exact h'
      · exact absurd (fun ω hω hj => h' ⟨ω, hω, hj⟩) h
    obtain ⟨ω₀, hω₀⟩ := this
    obtain ⟨ω, ⟨hω, hj⟩, hmin⟩ := exists_min_aux (fun ω => G.IsCycleAt v ω ∧ G.junc ω ω = 0)
      G.closedCusps _ ⟨ω₀, hω₀, Nat.le_refl _⟩
    exact ⟨ω, hω, hj, fun ω' hω' hj' => hmin ω' ⟨hω', hj'⟩⟩

theorem MinCycle.reverse {v : V} {ω : List G.Dart} (h : G.MinCycle v ω) :
    G.MinCycle v (G.reversePath ω) :=
  ⟨h.1.reverse, by rw [junc_reversePath]; exact h.2.1,
    fun ω' hω' hj' => by rw [closedCusps_reversePath]; exact h.2.2 ω' hω' hj'⟩

/-! ## Corollary 2.7: cusp cycling -/

/-- **Corollary 2.7, cusp cycling** (DLTV). Let `ω ∈ M_v` have a cusp at `κ`, where `A` ends and
`B` starts, and let `ρ` be a cusp-free path from `κ`, not with the cusp's colour, to a vertex of
`ω`. Then there is a cusp-free cycle with source `κ`. -/
theorem MinCycle.cuspCycling {v κ y : V} {A B ρ : List G.Dart} (hm : G.MinCycle v (A ++ B))
    (hA : G.IsWalk v A κ) (hAne : A ≠ []) (hBne : B ≠ []) (hcusp : G.junc A B = 1)
    (hρ : G.IsPath κ ρ y) (hρne : ρ ≠ []) (hρ0 : G.cusps ρ = 0)
    (hρα : G.startColour ρ ≠ G.endColour A) (hy : y ∈ G.vlist v (A ++ B)) :
    ∃ c, G.IsCycleAt κ c ∧ G.closedCusps c = 0 := by
  -- the prefix of `ρ` up to its first vertex on `ω`
  obtain ⟨ρ₁, ρ₂, x, rfl, hρ₁ne, hρ₁, -, hx, hfirst⟩ :=
    hρ.1.first_hit (· ∈ G.vlist v (A ++ B)) ⟨y, hρ.1.end_mem_map_head hρne, hy⟩
  have hp₁ : G.IsPath κ ρ₁ x := hρ.prefix hρ₁
  have h0₁ : G.cusps ρ₁ = 0 := by
    have := cusps_le_append_left (G := G) ρ₁ ρ₂
    omega
  have hα₁ : G.startColour ρ₁ ≠ G.endColour A := by
    rw [← startColour_append (q := ρ₂) hρ₁ne]
    exact hρα
  rcases cuspMinimisation hm.1 hm.2.1 hA hAne hBne hcusp hp₁ hρ₁ne h0₁ hα₁
      (fun z hz hzω => hfirst z hz hzω) hx with ⟨r, h⟩ | ⟨ω', hω', hj', hlt⟩
  · exact ⟨_, h⟩
  · exact absurd (hm.2.2 ω' hω' hj') (Nat.not_le.mpr hlt)

/-! ## Lemmas 3.3 and 3.4: `◁` is a strict order -/

/-- **Lemma 3.3** (DLTV): if `(v, α) ◁ (u, β)` along `p` and `(u, β) ↱ (x, τ)` along `q`, then
`(v, α) ↱ (x, τ)` along `p · q`. -/
theorem reachesVia_append {x y z : V × Nat} {p q : List G.Dart} (hp : G.ReachesVia x y p)
    (hpb : ∀ w r, G.ReachesVia y w r → w.1 ∉ G.verts p) (hq : G.ReachesVia y z q) :
    G.ReachesVia x z (p ++ q) := by
  obtain ⟨hpne, hpp, hp0, hpx, hpy⟩ := reachesVia_iff.mp hp
  obtain ⟨hqne, hqp, hq0, hqy, hqz⟩ := reachesVia_iff.mp hq
  -- `q` meets `p` only where it starts: a later meeting would end a prefix of `q` on `p`
  have hmeet : ∀ w ∈ G.vlist x.1 p, w ∈ G.vlist y.1 q → w = y.1 := by
    intro w hw hw'
    by_cases hwy : w = y.1
    · exact hwy
    · exfalso
      have hwq : w ∈ q.map G.head := by
        rcases mem_vlist.mp hw' with h | h
        · exact absurd h hwy
        · exact h
      obtain ⟨q₁, q₂, hq12, hq₁ne, hq₁, -⟩ := hqp.1.split_at_head hwq
      subst hq12
      obtain ⟨l, hl⟩ : ∃ l, q₁.getLast? = some l :=
        Option.isSome_iff_exists.mp (by simpa using hq₁ne)
      have hr : G.ReachesVia y (w, G.headColour l) q₁ := by
        refine reachesVia_iff.mpr ⟨hq₁ne, hqp.prefix hq₁, ?_, ?_, endColour_eq hl⟩
        · have := cusps_le_append_left (G := G) q₁ q₂
          omega
        · rw [← startColour_append (q := q₂) hq₁ne]
          exact hqy
      exact hpb _ _ hr (by rw [verts_eq hpp.1 hpne]; exact hw)
  refine reachesVia_iff.mpr ⟨by simp [hpne], hpp.append hqp hmeet, ?_, ?_, ?_⟩
  · rw [cusps_append, hp0, hq0, junc_eq_zero_of_colour (by rw [hpy]; exact Ne.symm hqy)]
  · rw [startColour_append hpne]
    exact hpx
  · rw [endColour_append hqne]
    exact hqz

/-- **Lemma 3.4** (DLTV), irreflexivity: a simple open path does not return to its start. -/
theorem before_irrefl (x : V × Nat) : ¬ G.Before x x := by
  rintro ⟨p, hp, -⟩
  obtain ⟨hne, hpp, -⟩ := reachesVia_iff.mp hp
  exact hpp.ne hne rfl

/-- **Lemma 3.4** (DLTV), transitivity, along `p · q`. -/
theorem before_trans {x y z : V × Nat} (hxy : G.Before x y) (hyz : G.Before y z) :
    G.Before x z := by
  obtain ⟨p, hp, hpb⟩ := hxy
  obtain ⟨q, hq, hqb⟩ := hyz
  refine ⟨p ++ q, reachesVia_append hp hpb hq, ?_⟩
  intro w r hr hw
  obtain ⟨hpne, hpp, -⟩ := reachesVia_iff.mp hp
  obtain ⟨hqne, hqp, -⟩ := reachesVia_iff.mp hq
  rw [verts_eq (hpp.1.append hqp.1) (by simp [hpne]), vlist_append, List.mem_append] at hw
  rcases hw with hw | hw
  · exact hpb w (q ++ r) (reachesVia_append hq hqb hr) (by rw [verts_eq hpp.1 hpne]; exact hw)
  · exact hqb w r hr (by rw [verts_eq hqp.1 hqne]; exact List.mem_cons_of_mem _ hw)

/-! ## Proposition 3.5 and Theorem 3.6 -/

/-- **Proposition 3.5** (DLTV): from a vertex that does not split, in a graph with no cusp-free
cycle, every colour is `◁`-below some cusp-point. -/
theorem exists_cuspPoint_before (hcf : G.NoCuspFreeCycle) {v : V} (hv : ¬ G.Splitting v)
    (α : Nat) : ∃ y, G.CuspPoint y ∧ G.Before (v, α) y := by
  obtain ⟨ω₀, hm₀⟩ := exists_minCycle_iff.mpr hv
  -- orient `ω` so that it does not start with colour `α` (Fact 2.3)
  obtain ⟨ω, hm, hα⟩ : ∃ ω, G.MinCycle v ω ∧ G.startColour ω ≠ some α := by
    rcases hm₀.1.fact_2_3 hm₀.2.1 α with h | h
    · exact ⟨ω₀, hm₀, h⟩
    · exact ⟨_, hm₀.reverse, h⟩
  -- `ω` has a cusp, since it is not a cusp-free cycle
  have hc : G.cusps ω ≠ 0 := by
    intro h0
    apply hcf ω
    apply hm.1.cuspFreeCycle
    unfold closedCusps
    rw [h0, hm.2.1]
  obtain ⟨A, B, rfl, hAne, hBne, hA0, hcusp⟩ := exists_first_cusp hc
  obtain ⟨u, hA, hB⟩ := isWalk_append.mp hm.1.walk
  obtain ⟨a, ha⟩ : ∃ a, A.getLast? = some a := Option.isSome_iff_exists.mp (by simpa using hAne)
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hBne
  have hab : G.Cusp a b := by
    rw [junc_eq ha rfl, cuspNum_eq_one_iff] at hcusp
    exact hcusp
  have hau : G.head a = u := hA.head_getLast ha
  refine ⟨(u, G.headColour a), ?_, A, ?_, ?_⟩
  · -- the cusp-point `(u, β)`
    exact ⟨G.back a, b, hab.1, by rw [tail_back]; exact hau, hB.1, tailColour_back a,
      hab.2.symm⟩
  · -- `(v, α) ↱ (u, β)` along `A`
    refine reachesVia_iff.mpr ⟨hAne, hm.1.prefix_path hA hBne, hA0, ?_, endColour_eq ha⟩
    rw [← startColour_append (q := b :: B') hAne]
    exact hα
  · -- no cusp-free path from `(u, β)` returns to `A`: Corollary 2.7
    intro z ρ hρ hz
    obtain ⟨hρne, hρp, hρ0, hρβ, -⟩ := reachesVia_iff.mp hρ
    obtain ⟨c, hc, hc0⟩ := hm.cuspCycling hA hAne hBne hcusp hρp hρne hρ0
      (by rw [endColour_eq ha]; exact hρβ)
      (by
        rw [verts_eq hA hAne] at hz
        rw [vlist_append]
        exact List.mem_append_left _ hz)
    exact hcf c (hc.cuspFreeCycle hc0)

/-- **Theorem 3.6, the parametrised Local Yeo theorem** (DLTV). In a graph with no cusp-free
cycle, let `P` dominate the cusp-points. Then the vertex of any `◁`-maximal element of `P` is
splitting. The proof, DLTV's, uses only that no element of `P` is `◁`-above `x`; that `x` is in
`P` (`_hx`) is not used [derived]. The theorem is conditional on such a maximal `x`. It does not
claim that `P` has one; that is a separate obligation, which a sequentialisation meets by
finiteness. -/
theorem splitting_of_maximal (P : V × Nat → Prop) (hcf : G.NoCuspFreeCycle)
    (hdom : ∀ x, G.CuspPoint x → P x ∨ ∃ y, P y ∧ G.Before x y)
    (x : V × Nat) (_hx : P x) (hmax : ∀ y, P y → ¬ G.Before x y) : G.Splitting x.1 := by
  by_cases hs : G.Splitting x.1
  · exact hs
  · exfalso
    obtain ⟨y, hy, hxy⟩ := exists_cuspPoint_before hcf hs x.2
    rcases hdom y hy with hPy | ⟨z, hPz, hyz⟩
    · exact hmax y hPy hxy
    · exact hmax z hPz (before_trans hxy hyz)

/-! ## Lemma 3.7: terminality -/

/-- **Lemma 3.7** (DLTV): if `(v, c(e, v))` is not a cusp-point, where `e` goes from `v` to `u`,
then `v` is on a cusp-free cycle, or every other colour at `v` is `◁`-below `(u, c(e, u))`, along
`e`. -/
theorem lemma_3_7 (e : G.Dart) (hcp : ¬ G.CuspPoint (G.tail e, G.tailColour e)) :
    (∃ c, G.IsCycleAt (G.tail e) c ∧ G.closedCusps c = 0) ∨
      ∀ α, α ≠ G.tailColour e → G.Before (G.tail e, α) (G.head e, G.headColour e) := by
  have hvu : G.tail e ≠ G.head e := tail_ne_head e
  have pe : G.IsPath (G.tail e) [e] (G.head e) :=
    ⟨⟨rfl, rfl⟩, by simp [vlist, hvu]⟩
  by_cases hback : ∃ z ρ, G.ReachesVia (G.head e, G.headColour e) z ρ ∧ z.1 = G.tail e
  · -- a cusp-free path back to `v` closes a cusp-free cycle through `e`
    left
    obtain ⟨z, ρ, hρ, hz⟩ := hback
    obtain ⟨hρne, hρp, hρ0, hρc, hρz⟩ := reachesVia_iff.mp hρ
    rw [hz] at hρp
    obtain ⟨d, ρ', rfl⟩ := List.exists_cons_of_ne_nil hρne
    have hde : d ≠ G.back e := by
      intro h
      subst h
      exact hρc (by simp)
    have hc : G.IsCycleAt (G.tail e) ([e] ++ d :: ρ') := by
      refine isCycleAt_append pe hρp (List.cons_ne_nil _ _) ?_ ?_
      · intro y hy _
        simp only [vlist_cons, vlist_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
        exact hy
      · intro f hf f' hf' hff'
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hf
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf'
        subst hf hf'
        have htd : G.tail d = G.head e := hρp.1.1
        exact hde (eq_of_fst_eq_of_tail_eq (by rw [back_fst]; exact hff'.symm)
          (by rw [tail_back]; exact htd))
    refine ⟨_, hc, ?_⟩
    unfold closedCusps
    have hj1 : G.junc [e] (d :: ρ') = 0 :=
      junc_eq_zero_of_colour (by rw [endColour_eq rfl]; exact Ne.symm hρc)
    have hj2 : G.junc ([e] ++ d :: ρ') ([e] ++ d :: ρ') = 0 := by
      rw [junc_append_left (List.cons_ne_nil _ _), junc_append_right (List.cons_ne_nil _ _)]
      obtain ⟨l, hl⟩ : ∃ l, (d :: ρ').getLast? = some l :=
        Option.isSome_iff_exists.mp (by simp)
      rw [junc_eq hl rfl, cuspNum_eq_zero_iff]
      rintro ⟨hle, hcol⟩
      exact hcp ⟨G.back l, e, hle, by rw [tail_back]; exact hρp.1.head_getLast hl, rfl,
        by rw [tailColour_back]; exact hcol, rfl⟩
    rw [cusps_append, hρ0, hj1, hj2]
    rfl
  · -- otherwise `(v, α) ◁ (u, c(e, u))` along `[e]`
    right
    intro α hα
    refine ⟨[e], reachesVia_iff.mpr ⟨List.cons_ne_nil _ _, pe, rfl, ?_, endColour_eq rfl⟩, ?_⟩
    · simp only [startColour_cons, ne_eq, Option.some.injEq]
      exact Ne.symm hα
    · intro z ρ hρ hz
      rw [verts_eq pe.1 (List.cons_ne_nil _ _)] at hz
      simp only [vlist_cons, vlist_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz
      · exact hback ⟨z, ρ, hρ, hz⟩
      · obtain ⟨hρne, hρp, -⟩ := reachesVia_iff.mp hρ
        exact hρp.ne hρne hz.symm

/-- **Lemma 3.7, under the global hypothesis** that there is no cusp-free cycle. -/
theorem before_along (e : G.Dart) (α : Nat) (hcf : G.NoCuspFreeCycle)
    (hcp : ¬ G.CuspPoint (G.tail e, G.tailColour e)) (hα : α ≠ G.tailColour e) :
    G.Before (G.tail e, α) (G.head e, G.headColour e) := by
  rcases lemma_3_7 e hcp with ⟨c, hc, hc0⟩ | h
  · exact absurd (hc.cuspFreeCycle hc0) (hcf c)
  · exact h α hα

end LocallyColouredGraph

end TranscendentalSyntax.MLL
