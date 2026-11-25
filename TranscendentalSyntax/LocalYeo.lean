import TranscendentalSyntax.LocalYeoCusps

/-!
# The parametrised Local Yeo principle

`principle` proves `LocalYeo.Principle` (`LocalYeoGraphs`): what a sequentialisation uses from §3
of Di Guardia, Laurent, Tortora de Falco and Vaux Auclair, *Yeo's Theorem for Locally Colored
Graphs: the Path to Sequentialization in Linear Logic*, arXiv:2603.03262v1 (DLTV below).

- **Lemma 3.4**: `◁` is a strict order (`CGraph.before_irrefl`, `CGraph.before_trans`,
  `LocalYeoCusps`).
- **Theorem 3.6**, read through `SplitsAt`: DLTV prove that the vertex of a `◁`-maximal element
  of a family dominating the cusp-points is splitting, "any cycle containing it has a cusp at v"
  (`CGraph.splitting_of_maximal`, `LocalYeoCusps`). `Splitting.splitsAt` turns this into
  `SplitsAt`.
- **Lemma 3.7**, under the global hypothesis that there is no cusp-free cycle
  (`CGraph.before_along`, `LocalYeoCusps`).

**Sources and labels.**
- [text] DLTV, after Theorem 4.1: "a vertex v is splitting if and only if any two edges with
  endpoint v and connected in G \ v have the same color on v." DLTV state this without proof.
  `Splitting.splitsAt` proves the direction from splitting to `SplitsAt`, the one used
  [derived]: if two edges at `v` with different colours there were joined in `G \ v`, cut the
  walk joining them to a path `p` (`ReachAvoid.exists_path`). Then `d · p · d'⁻¹` is a cycle
  through `v`, of length 2 when `p` is empty, and its only possible cusp at `v`, between `d'`
  and `d`, is not one, since their colours there differ. The converse direction is not needed and
  not proved here.
- [derived] Theorem 3.6's proof never uses that the maximal pair `x` is in `P`. If `x.1` did not
  split, Proposition 3.5 would give a cusp-point `◁`-above `x`, and domination, with Lemma 3.4,
  an element of `P` `◁`-above `x`. So the hypothesis `P x` of `splitsAt_of_maximal` is
  redundant; `Principle`'s frozen signature keeps it, as DLTV's statement does.
-/

namespace TranscendentalSyntax.MLL.LocalYeo

namespace CGraph

variable {V : Type} {G : CGraph V}

/-- **A walk in `G \ v` can be cut down to a path in `G \ v`.** -/
theorem ReachAvoid.exists_path {v a b : V} (h : G.ReachAvoid v a b) :
    ∃ p, G.IsPath a p b ∧ v ∉ G.vlist a p := by
  induction h with
  | refl hu =>
      refine ⟨[], isPath_nil _, ?_⟩
      simp only [vlist_nil, List.mem_singleton]
      exact fun h => hu h.symm
  | step d htd _ _ ih =>
      obtain ⟨p, hp, hvp⟩ := ih
      have hw : G.IsWalk (G.tail d) (d :: p) _ := ⟨rfl, hp.1⟩
      obtain ⟨q, hq, hsub⟩ := hw.exists_path
      refine ⟨q, hq, fun hv => ?_⟩
      have := hsub v hv
      rw [vlist_cons] at this
      rcases List.mem_cons.mp this with h | h
      · exact htd h.symm
      · exact hvp h

/-- **A splitting vertex splits in the form `SplitsAt`**: the direction of DLTV's
characterisation after Theorem 4.1 that is used [derived]. -/
theorem Splitting.splitsAt {v : V} (h : G.Splitting v) : G.SplitsAt v := by
  intro d d' htd htd' hne hcol hreach
  obtain ⟨p, hp, hvp⟩ := hreach.exists_path
  have hvd' : G.head d' ≠ v := fun h' => tail_ne_head d' (htd'.trans h'.symm)
  have hP₁ : G.IsPath v (d :: p) (G.head d') := IsPath.cons_iff.mpr ⟨htd, hp, hvp⟩
  have hP₂ : G.IsPath (G.head d') [G.back d'] v := by
    refine ⟨⟨tail_back d', by rw [head_back]; exact htd'⟩, ?_⟩
    simp only [vlist_cons, vlist_nil, head_back, htd', List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact hvd'
  -- the cycle `d · p · d'⁻¹`, with source `v`
  have hc : G.IsCycleAt v (d :: p ++ [G.back d']) := by
    refine isCycleAt_append hP₁ hP₂ (List.cons_ne_nil _ _) ?_ ?_
    · intro y _ hy
      simp only [vlist_cons, vlist_nil, head_back, htd', List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with hy | hy
      · exact Or.inr hy
      · exact Or.inl hy
    · intro l hl f hf hlf
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf
      subst hf
      rw [back_fst] at hlf
      rcases List.mem_cons.mp (List.mem_of_mem_getLast? hl) with hld | hlp
      · subst hld
        exact hne hlf
      · -- an edge of `p` at `v`: impossible, `p` avoids `v`
        rcases ends_of_fst_eq hlf (Or.inl htd') with h' | h'
        · exact hvp (h' ▸ hp.1.tail_mem hlp)
        · exact hvp (h' ▸ head_mem_vlist hlp)
  -- its last and first edges make no cusp at `v`: their colours there differ
  apply (splitting_iff.mp h) _ hc
  apply junc_eq_zero_of_colour
  rw [endColour_append (List.cons_ne_nil _ _), startColour_append (List.cons_ne_nil _ _),
    endColour_eq (d := G.back d') rfl, startColour_cons, headColour_back]
  intro hc'
  exact hcol (Option.some.inj hc').symm

end CGraph

/-- **The parametrised Local Yeo principle** (DLTV §3): Lemma 3.4, Theorem 3.6 read through
`SplitsAt`, and Lemma 3.7 under the global hypothesis that there is no cusp-free cycle. -/
theorem principle : Principle where
  before_irrefl _ x := CGraph.before_irrefl x
  before_trans _ := CGraph.before_trans
  splitsAt_of_maximal _ P hcf hdom x hx hmax :=
    (CGraph.splitting_of_maximal P hcf hdom x hx hmax).splitsAt
  before_along _ e α hcf hcp hα := CGraph.before_along e α hcf hcp hα

end TranscendentalSyntax.MLL.LocalYeo
