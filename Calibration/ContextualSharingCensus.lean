import TranscendentalSyntax.Execution
import TranscendentalSyntax.Orthogonality

/-!
# A shared variable decides a context's execution

A census of the ray-injective execution (`RayInjectiveCorrectSaturatedDiagram`,
`rayInjectiveExecution`) for two constellations that differ only in whether two
rays of one star share a variable:
- the centre `[+p(X), +q(X), c]` or `[+p(X), +q(Y), c]` at index 0;
- the tests `[−p(a)]` at index 1 and `[−q(b)]` at index 2,

with both colours `p` and `q` selected.

- **One saturated class.** Every ray-injective diagram embeds in the full
  diagram, which links the centre's `+p` ray to `−p(a)` and its `+q` ray to
  `−q(b)`, and every ray-injective diagram containing the full one is
  isomorphic to it. So the full diagram's class is the only saturated one
  (`saturated_iff`). The argument: a link always joins a centre's port to a
  test's only ray, so a test meets one link, a connected diagram has at most
  one centre, and labels determine vertices.
- **Shared variable: no class.** The full diagram's links force `X = a` and
  `X = b`, so it is not correct (`full_not_correct_shared`), and the execution
  is empty (`shared_no_class`).
- **Independent variables: one class** (`independent_unique`), with the
  principal solution `X := a`, `Y := b` (`independentPrincipal`). Its entry is
  the star `[c]` (`rayInjectiveExecution_independent`).
- **As ES2022 Def 5.1's `⊥^1`.** Each constellation is the union of the centre
  alone (`centreOnly`) with the tests (`tests`), up to presentation
  (`unionEquiv`). So the centre with the shared variable is not orthogonal to the
  tests for `⊥^1`, and the one with independent variables is
  (`sharing_decides_orthogonalOne`), in both readings of `|Ex|` that
  `Orthogonality` states: counting classes, as thesis §69.4's
  `|AEx_C(Φ₁ ⊎ Φ₂)| = 1` does (`not_orthogonalOneClasses_shared`,
  `orthogonalOneClasses_independent`), and on sets of entries, as ES2022 Def 5.1
  reads with Def 2.27's execution as a set, for every `hMGU`
  (`not_orthogonalOne_shared`, `orthogonalOne_independent`). `⊥^fin` does not
  separate them: both executions are finite (`orthogonalFinClasses_centreOnly`).

So the execution sees whether two rays of a star share a variable, and so does
`⊥^1` against these tests. `Experiments.PortwiseShape` shows that the two
centres are per-ray α-equivalent, so an interface that reads each ray on its own
cannot tell them apart. Hence no predicate of the centre that respects per-ray
α-equivalence says, for both centres, whether it is orthogonal to `tests` for
`⊥^1`: such an interface does not determine `⊥^1` against every test. This is
the negative half of #58's B1.5. The last step is in `Experiments.PortwiseShape`
(`orthogonalOneClasses_not_perRayAlpha`, `orthogonalOne_not_perRayAlpha`), since
`Calibration` does not import `Experiments`.

Source scope: ES2022 Defs 2.16–2.27 and thesis §§49.41–49.42, on the
ray-injective domain (ES2020 Def 18) with ES2022's correctness, as in
`Execution`; ES2022 Def 5.1 and thesis §69.4 as `Orthogonality` states them.
Not claimed: anything about tests other than the one constellation `tests`;
B1.5's positive half; and `⊥^R`, which is not stated here.

Adapted from #69 (Track D, issue #64), which proved this census for its own
class carrier before `Execution` existed. Its census of the template-simple
reading of Def 2.16, its literal template-indexed free rays, and its results on
choices of output index are not taken: `Execution` now fixes the indexing.
-/

namespace TranscendentalSyntax.SourceStellar.ContextualSharingCensus

/-! ## The constellations -/

/-- Two unary colours `p` (symbol 0) and `q` (symbol 1), and three constants
`a`, `b` and `c` (symbols 2, 3 and 4). -/
def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1

/-- Both colours are selected, with either polarity. -/
def C : Bool → Nat → Prop := fun _ f => f = 0 ∨ f = 1

/-- The constant `a`. -/
def a : Term σ := .app (.plain 2) Fin.elim0
/-- The constant `b`. -/
def b : Term σ := .app (.plain 3) Fin.elim0
/-- The constant `c`. -/
def c : Term σ := .app (.plain 4) Fin.elim0

/-- `+p(t)`. -/
def plusP (t : Term σ) : Term σ := .app (.colour true 0 (Or.inl rfl)) (fun _ => t)
/-- `+q(t)`. -/
def plusQ (t : Term σ) : Term σ := .app (.colour true 1 (Or.inr rfl)) (fun _ => t)
/-- `−p(a)`. -/
def minusP : Term σ := .app (.colour false 0 (Or.inl rfl)) (fun _ => a)
/-- `−q(b)`. -/
def minusQ : Term σ := .app (.colour false 1 (Or.inr rfl)) (fun _ => b)

/-- The centre: `[+p(X), +q(X), c]` when `share`, and `[+p(X), +q(Y), c]`
otherwise. -/
def centre (share : Bool) : Star σ 3 := fun i =>
  if i.val = 0 then plusP (.var 0)
  else if i.val = 1 then plusQ (.var (if share then 0 else 1))
  else c

/-- The test `[−p(a)]`. -/
def testP : Star σ 1 := fun _ => minusP
/-- The test `[−q(b)]`. -/
def testQ : Star σ 1 := fun _ => minusQ

/-- The centre at index 0, tested by `[−p(a)]` at index 1 and `[−q(b)]` at
index 2. -/
def Φ (share : Bool) : RawConstellation σ := fun i =>
  if i = 0 then some ⟨3, centre share⟩
  else if i = 1 then some ⟨1, testP⟩
  else if i = 2 then some ⟨1, testQ⟩
  else none

/-! ## The full diagram -/

private theorem pDual : Dual C (plusP (.var 0)) minusP := by
  refine ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl), (fun _ => a), ?_⟩
  simp [plusP, minusP, a, Term.subst, Term.rename, Term.opposite, Head.opposite]
  funext i
  apply congrArg (Term.app (.plain 2))
  funext j
  exact Fin.elim0 j

private theorem qDual (x : Nat) : Dual C (plusQ (.var x)) minusQ := by
  refine ⟨Or.inl (Or.inr rfl), Or.inl (Or.inr rfl), (fun _ => b), ?_⟩
  simp [plusQ, minusQ, b, Term.subst, Term.rename, Term.opposite, Head.opposite]
  funext i
  apply congrArg (Term.app (.plain 3))
  funext j
  exact Fin.elim0 j

private def centreRay (share : Bool) (k : Fin 3) : IndexedRay (Φ share) 0 where
  count := 3
  star := centre share
  found := by simp [Φ]
  index := k

private def testPRay (share : Bool) : IndexedRay (Φ share) 1 where
  count := 1
  star := testP
  found := by simp [Φ]
  index := 0

private def testQRay (share : Bool) : IndexedRay (Φ share) 2 where
  count := 1
  star := testQ
  found := by simp [Φ]
  index := 0

/-- The `p` link: the centre's `+p(X)` with `−p(a)`. -/
private def linkP (share : Bool) : DependencyEdge (Φ share) C where
  source := 0
  target := 1
  left := centreRay share 0
  right := testPRay share
  dual := by simpa [IndexedRay.value, centreRay, centre, testPRay, testP] using pDual

/-- The `q` link: the centre's `+q` ray with `−q(b)`. -/
private def linkQ (share : Bool) : DependencyEdge (Φ share) C where
  source := 0
  target := 2
  left := centreRay share 1
  right := testQRay share
  dual := by
    simpa [IndexedRay.value, centreRay, centre, testQRay, testQ] using
      qDual (if share then 0 else 1)

private abbrev graph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun _ => 0
  target := fun e => if e.val = 0 then 1 else 2

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  by_cases h : x.val = 0
  · exact Or.inl (Fin.ext h)
  · right
    apply Fin.ext
    have hx := x.isLt
    omega

private theorem fin_three_cases (w : Fin 3) : w = 0 ∨ w = 1 ∨ w = 2 := by
  by_cases h0 : w.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : w.val = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · right
      right
      apply Fin.ext
      have hw := w.isLt
      omega

private theorem graph_connected : graph.Connected := by
  refine ⟨by decide, fun u v => ?_⟩
  have fromRoot (w : Fin 3) : FiniteMultigraph.Walk graph 0 w := by
    rcases fin_three_cases w with h | h | h <;> subst w
    · exact .refl _
    · exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  exact (fromRoot u).symm.trans (fromRoot v)

private def graphMap (share : Bool) : GraphHomomorphism (Φ share) C graph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    rcases fin_three_cases v with h | h | h <;> subst v <;> simp [Occurs, Φ]
  edge := fun e => if e.val = 0 then linkP share else linkQ share
  preservesSource := by
    intro e
    rcases fin_two_cases e with h | h <;> subst e <;> rfl
  preservesTarget := by
    intro e
    rcases fin_two_cases e with h | h <;> subst e <;> rfl

private abbrev presentation (share : Bool) : DiagramPresentation (Φ share) C :=
  ⟨graph, graphMap share⟩

private theorem simple (share : Bool) : SimpleRayLinks (presentation share) := by
  cases share <;> (unfold SimpleRayLinks; decide)

/-- **The full diagram**: the centre (vertex 0) linked by its `+p` ray to
`[−p(a)]` (vertex 1) and by its `+q` ray to `[−q(b)]` (vertex 2). -/
def full (share : Bool) : DiagramOver (quotientOfRaw (Φ share)) C :=
  presentedDiagramOver ⟨presentation share, graph_connected, simple share⟩

/-- The full diagram is ray-injective: its four link ends are four ports. -/
theorem full_rayInjective (share : Bool) : DiagramRayInjective (full share) := by
  intro p e f he hf
  rcases fin_two_cases e with h | h <;> rcases fin_two_cases f with h' | h' <;>
    subst e <;> subst f
  · rfl
  · exfalso
    rcases he with he | he <;> rcases hf with hf | hf <;>
      · have := he.trans hf.symm
        cases share <;> exact absurd this (by decide)
  · exfalso
    rcases he with he | he <;> rcases hf with hf | hf <;>
      · have := he.trans hf.symm
        cases share <;> exact absurd this (by decide)
  · rfl


/-! ## Which rays can be linked

Every representative renames the stars of `Φ share`, so its rays are renamings
of `+p(X)`, `+q(·)` and `c` at index 0, of `−p(a)` at index 1 and of `−q(b)` at
index 2. -/

section Links

variable {share : Bool}

private theorem raw_renaming (δ : DiagramOver (quotientOfRaw (Φ share)) C) :
    ∃ ρ : Nat → VariablePermutation, renameRawConstellation ρ (Φ share) = δ.raw := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming (full share) δ
  exact ⟨ρ, by simpa only [full, presentedDiagramOver] using hρ⟩

/-- Every ray of a representative renames a ray of `Φ share`. -/
private theorem ray_renamed (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    {i : Nat} (r : IndexedRay δ.raw i) :
    ∃ ρ : VariablePermutation,
      (i = 0 ∧ ∃ k : Fin 3, r.index.val = k.val ∧
        r.value = Term.rename ρ.forward (centre share k)) ∨
      (i = 1 ∧ r.index.val = 0 ∧ r.value = Term.rename ρ.forward minusP) ∨
      (i = 2 ∧ r.index.val = 0 ∧ r.value = Term.rename ρ.forward minusQ) := by
  obtain ⟨ρ, hraw⟩ := raw_renaming δ
  refine ⟨ρ i, ?_⟩
  by_cases h0 : i = 0
  · subst i
    have hs : δ.raw 0 = some ⟨3, renameStar (ρ 0).forward (centre share)⟩ := by
      rw [← hraw]
      simp [renameRawConstellation, renameRawStar, Φ]
    have hc : r.count = 3 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 3 := by simpa [hc] using r.index.isLt
    let s : IndexedRay δ.raw 0 :=
      { count := 3, star := renameStar (ρ 0).forward (centre share), found := hs,
        index := ⟨r.index.val, hb⟩ }
    exact Or.inl ⟨rfl, ⟨r.index.val, hb⟩, rfl,
      IndexedRay.value_eq_of_position r s rfl⟩
  · by_cases h1 : i = 1
    · subst i
      have hs : δ.raw 1 = some ⟨1, renameStar (ρ 1).forward testP⟩ := by
        rw [← hraw]
        simp [renameRawConstellation, renameRawStar, Φ]
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hb : r.index.val < 1 := by simpa [hc] using r.index.isLt
      let s : IndexedRay δ.raw 1 :=
        { count := 1, star := renameStar (ρ 1).forward testP, found := hs, index := 0 }
      exact Or.inr (Or.inl ⟨rfl, by omega,
        IndexedRay.value_eq_of_position r s (by change r.index.val = 0; omega)⟩)
    · by_cases h2 : i = 2
      · subst i
        have hs : δ.raw 2 = some ⟨1, renameStar (ρ 2).forward testQ⟩ := by
          rw [← hraw]
          simp [renameRawConstellation, renameRawStar, Φ]
        have hc : r.count = 1 :=
          congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
        have hb : r.index.val < 1 := by simpa [hc] using r.index.isLt
        let s : IndexedRay δ.raw 2 :=
          { count := 1, star := renameStar (ρ 2).forward testQ, found := hs, index := 0 }
        exact Or.inr (Or.inr ⟨rfl, by omega,
          IndexedRay.value_eq_of_position r s (by change r.index.val = 0; omega)⟩)
      · exfalso
        have hn : δ.raw i = none := by
          rw [← hraw]
          simp [renameRawConstellation, Φ, h0, h1, h2]
        have hf := r.found
        rw [hn] at hf
        cases hf

/-- A dual pair has opposite heads. -/
private theorem dual_head {h h' : Head σ} {args : Fin h.arity → Term σ}
    {args' : Fin h'.arity → Term σ} (hd : Dual C (.app h args) (.app h' args')) :
    h = h'.opposite := by
  obtain ⟨-, -, θ, heq⟩ := hd
  exact (Term.app.inj heq).1

private theorem c_unselected : ¬ HasSelectedColour C c := by
  rintro ⟨i, -⟩
  exact Fin.elim0 i

private theorem centre_zero : centre share 0 = plusP (.var 0) := rfl
private theorem centre_one : centre share 1 = plusQ (.var (if share then 0 else 1)) := rfl
private theorem centre_two : centre share 2 = c := rfl

/-- The centre's rays dual to `−p(a)`: only its `+p` ray, at position 0. -/
private theorem dual_minusP {k : Fin 3} :
    (Dual C (centre share k) minusP ∨ Dual C minusP (centre share k)) → k = 0 := by
  intro hd
  rcases fin_three_cases k with rfl | rfl | rfl
  · rfl
  · rw [centre_one] at hd
    rcases hd with hd | hd <;> (have := dual_head hd; cases this)
  · rw [centre_two] at hd
    rcases hd with hd | hd
    · exact absurd hd.1 c_unselected
    · exact absurd hd.2.1 c_unselected

/-- The centre's rays dual to `−q(b)`: only its `+q` ray, at position 1. -/
private theorem dual_minusQ {k : Fin 3} :
    (Dual C (centre share k) minusQ ∨ Dual C minusQ (centre share k)) → k = 1 := by
  intro hd
  rcases fin_three_cases k with rfl | rfl | rfl
  · rw [centre_zero] at hd
    rcases hd with hd | hd <;> (have := dual_head hd; cases this)
  · rfl
  · rw [centre_two] at hd
    rcases hd with hd | hd
    · exact absurd hd.1 c_unselected
    · exact absurd hd.2.1 c_unselected

/-- No two rays of the centre are dual. -/
private theorem centre_not_dual (k k' : Fin 3) :
    ¬ Dual C (centre share k) (centre share k') := by
  intro hd
  rcases fin_three_cases k with rfl | rfl | rfl
  · rw [centre_zero] at hd
    rcases fin_three_cases k' with rfl | rfl | rfl
    · rw [centre_zero] at hd; have := dual_head hd; cases this
    · rw [centre_one] at hd; have := dual_head hd; cases this
    · rw [centre_two] at hd; exact c_unselected hd.2.1
  · rw [centre_one] at hd
    rcases fin_three_cases k' with rfl | rfl | rfl
    · rw [centre_zero] at hd; have := dual_head hd; cases this
    · rw [centre_one] at hd; have := dual_head hd; cases this
    · rw [centre_two] at hd; exact c_unselected hd.2.1
  · rw [centre_two] at hd
    exact c_unselected hd.1

/-- No two tests are dual. -/
private theorem tests_not_dual (s s' : Term σ) (hs : s = minusP ∨ s = minusQ)
    (hs' : s' = minusP ∨ s' = minusQ) : ¬ Dual C s s' := by
  intro hd
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    (have := dual_head hd; cases this)

/-- **Every link joins a centre's port `k` (0 for `+p`, 1 for `+q`) to port 0
of a test labelled `k + 1`**, in one orientation or the other. -/
private theorem link_ends (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (e : Fin δ.graph.edgeCount) :
    ∃ (u w : Fin δ.graph.vertexCount) (k : Nat), k < 2 ∧
      δ.diagram.presentation.map.vertex u = 0 ∧
      δ.diagram.presentation.map.vertex w = k + 1 ∧
      SameUndirectedLink (⟨u, k⟩ : RayPort δ.graph) ⟨w, 0⟩
        (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e) := by
  let d := δ.diagram.presentation.map.edge e
  have hsrc : d.source = δ.diagram.presentation.map.vertex
      (δ.graph.source e) := δ.diagram.presentation.map.preservesSource e
  have htgt : d.target = δ.diagram.presentation.map.vertex
      (δ.graph.target e) := δ.diagram.presentation.map.preservesTarget e
  have hl : δ.diagram.presentation.leftPort e =
      ⟨δ.graph.source e, d.left.index.val⟩ := rfl
  have hr : δ.diagram.presentation.rightPort e =
      ⟨δ.graph.target e, d.right.index.val⟩ := rfl
  have hdual := d.dual
  obtain ⟨ρ, hL⟩ := ray_renamed δ d.left
  obtain ⟨τ, hR⟩ := ray_renamed δ d.right
  rcases hL with ⟨hs, k, hk, hv⟩ | ⟨hs, hk, hv⟩ | ⟨hs, hk, hv⟩ <;>
    rcases hR with ⟨ht, k', hk', hv'⟩ | ⟨ht, hk', hv'⟩ | ⟨ht, hk', hv'⟩ <;>
    rw [hv, hv', dual_rename_iff] at hdual
  · exact absurd hdual (centre_not_dual k k')
  · have hk0 := dual_minusP (Or.inl hdual)
    refine ⟨_, _, 0, by decide, hsrc.symm.trans hs, htgt.symm.trans ht, Or.inl ⟨?_, ?_⟩⟩
    · rw [hl, hk, hk0]; rfl
    · rw [hr, hk']
  · have hk1 := dual_minusQ (Or.inl hdual)
    refine ⟨_, _, 1, by decide, hsrc.symm.trans hs, htgt.symm.trans ht, Or.inl ⟨?_, ?_⟩⟩
    · rw [hl, hk, hk1]; rfl
    · rw [hr, hk']
  · have hk0 := dual_minusP (Or.inr hdual)
    refine ⟨_, _, 0, by decide, htgt.symm.trans ht, hsrc.symm.trans hs, Or.inr ⟨?_, ?_⟩⟩
    · rw [hr, hk', hk0]; rfl
    · rw [hl, hk]
  · exact absurd hdual (tests_not_dual _ _ (Or.inl rfl) (Or.inl rfl))
  · exact absurd hdual (tests_not_dual _ _ (Or.inl rfl) (Or.inr rfl))
  · have hk1 := dual_minusQ (Or.inr hdual)
    refine ⟨_, _, 1, by decide, htgt.symm.trans ht, hsrc.symm.trans hs, Or.inr ⟨?_, ?_⟩⟩
    · rw [hr, hk', hk1]; rfl
    · rw [hl, hk]
  · exact absurd hdual (tests_not_dual _ _ (Or.inr rfl) (Or.inl rfl))
  · exact absurd hdual (tests_not_dual _ _ (Or.inr rfl) (Or.inr rfl))

/-- `e` joins `x` and `y`, in either orientation. -/
private def Joins (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (e : Fin δ.graph.edgeCount)
    (x y : Fin δ.graph.vertexCount) : Prop :=
  (δ.graph.source e = x ∧ δ.graph.target e = y) ∨
    (δ.graph.source e = y ∧ δ.graph.target e = x)

private theorem joins_of_link {δ : DiagramOver (quotientOfRaw (Φ share)) C}
    {e : Fin δ.graph.edgeCount}
    {u w : Fin δ.graph.vertexCount} {k : Nat}
    (h : SameUndirectedLink (⟨u, k⟩ : RayPort δ.graph) ⟨w, 0⟩
      (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e)) :
    Joins δ e u w := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(congrArg RayPort.vertex h1).symm, (congrArg RayPort.vertex h2).symm⟩
  · exact Or.inr ⟨(congrArg RayPort.vertex h2).symm, (congrArg RayPort.vertex h1).symm⟩

private theorem used_of_link {δ : DiagramOver (quotientOfRaw (Φ share)) C}
    {e : Fin δ.graph.edgeCount}
    {u w : Fin δ.graph.vertexCount} {k : Nat}
    (h : SameUndirectedLink (⟨u, k⟩ : RayPort δ.graph) ⟨w, 0⟩
      (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e)) :
    PortUsedBy δ ⟨u, k⟩ e ∧ PortUsedBy δ ⟨w, 0⟩ e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1.symm, Or.inr h2.symm⟩
  · exact ⟨Or.inr h1.symm, Or.inl h2.symm⟩

/-- A link is the only link at its test end: a test has one ray. -/
private theorem test_unique_link (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (hi : DiagramRayInjective δ) (w : Fin δ.graph.vertexCount)
    (hw : δ.diagram.presentation.map.vertex w ≠ 0)
    (e f : Fin δ.graph.edgeCount)
    (he : δ.graph.source e = w ∨ δ.graph.target e = w)
    (hf : δ.graph.source f = w ∨ δ.graph.target f = w) :
    e = f := by
  have port0 : ∀ g : Fin δ.graph.edgeCount,
      (δ.graph.source g = w ∨ δ.graph.target g = w) →
      PortUsedBy δ ⟨w, 0⟩ g := by
    intro g hg
    obtain ⟨u, w', k, -, hu, -, hlink⟩ := link_ends δ g
    have hj := joins_of_link hlink
    have hw' : w = w' := by
      rcases hj with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hg with hg | hg
      · exact absurd (hu ▸ hs ▸ hg ▸ rfl) hw
      · exact hg.symm.trans ht
      · exact hg.symm.trans hs
      · exact absurd (hu ▸ ht ▸ hg ▸ rfl) hw
    rw [hw']
    exact (used_of_link hlink).2
  exact hi _ e f (port0 e he) (port0 f hf)

/-- **With a centre `u`, every vertex is `u` or a test linked to `u`.** -/
private theorem around_centre (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (hi : DiagramRayInjective δ) (u : Fin δ.graph.vertexCount)
    (hu : δ.diagram.presentation.map.vertex u = 0)
    (v : Fin δ.graph.vertexCount) :
    v = u ∨ ∃ e, Joins δ e u v := by
  refine δ.diagram.connected.forall_of_closed (fun v => v = u ∨ ∃ e, Joins δ e u v) u
    (Or.inl rfl) (fun e => ?_) v
  obtain ⟨c', w, k, -, hc', hw, hlink⟩ := link_ends δ e
  have hj := joins_of_link hlink
  have hwne : δ.diagram.presentation.map.vertex w ≠ 0 := by rw [hw]; omega
  -- Both ends satisfy the predicate when the centre end is `u`, and neither does otherwise.
  have key : (c' = u → (c' = u ∨ ∃ e, Joins δ e u c') ∧ (w = u ∨ ∃ e, Joins δ e u w)) ∧
      (c' ≠ u → ¬ (c' = u ∨ ∃ e, Joins δ e u c') ∧ ¬ (w = u ∨ ∃ e, Joins δ e u w)) := by
    refine ⟨fun h => ⟨Or.inl h, Or.inr ⟨e, h ▸ hj⟩⟩, fun h => ⟨?_, ?_⟩⟩
    · rintro (h' | ⟨e', hj'⟩)
      · exact h h'
      · obtain ⟨c'', w'', k'', -, hc'', hw'', hlink''⟩ := link_ends δ e'
        have hj'' := joins_of_link hlink''
        have hw''ne : δ.diagram.presentation.map.vertex w'' ≠ 0 := by rw [hw'']; omega
        rcases hj' with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hj'' with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
        · exact hw''ne (ht' ▸ ht ▸ hc')
        · exact hw''ne (hs' ▸ hs ▸ hu)
        · exact hw''ne (ht' ▸ ht ▸ hu)
        · exact hw''ne (hs' ▸ hs ▸ hc')
    · rintro (h' | ⟨e', hj'⟩)
      · exact hwne (h' ▸ hu)
      · have hinc : δ.graph.source e' = w ∨
            δ.graph.target e' = w := by
          rcases hj' with ⟨-, ht⟩ | ⟨hs, -⟩
          · exact Or.inr ht
          · exact Or.inl hs
        have hinc' : δ.graph.source e = w ∨
            δ.graph.target e = w := by
          rcases hj with ⟨-, ht⟩ | ⟨hs, -⟩
          · exact Or.inr ht
          · exact Or.inl hs
        have hee := test_unique_link δ hi w hwne e' e hinc hinc'
        subst hee
        apply h
        rcases hj with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hj' with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
        · exact hs.symm.trans hs'
        · exact absurd ((hs.symm.trans hs') ▸ hc') hwne
        · exact absurd ((hs.symm.trans hs').symm ▸ hu) hwne
        · exact ht.symm.trans ht'
  by_cases hcu : c' = u
  · obtain ⟨h1, h2⟩ := key.1 hcu
    rcases hj with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht]; exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [hs, ht]; exact ⟨fun _ => h1, fun _ => h2⟩
  · obtain ⟨h1, h2⟩ := key.2 hcu
    rcases hj with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht]; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    · rw [hs, ht]; exact ⟨fun h => absurd h h2, fun h => absurd h h1⟩

/-- An edge has one other end. -/
private theorem joins_unique {δ : DiagramOver (quotientOfRaw (Φ share)) C}
    {e : Fin δ.graph.edgeCount}
    {u v w : Fin δ.graph.vertexCount}
    (hv : Joins δ e u v) (hw : Joins δ e u w) : v = w := by
  rcases hv with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hw with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
  · exact ht.symm.trans ht'
  · exact (ht.symm.trans ht').trans (hs.symm.trans hs')
  · exact (hs.symm.trans hs').trans (ht.symm.trans ht')
  · exact hs.symm.trans hs'

/-- A test linked to a centre `u` is labelled `k + 1`, where `k` is the port of
`u` that the link uses. -/
private theorem linked_to_centre (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    {u w : Fin δ.graph.vertexCount}
    (hu : δ.diagram.presentation.map.vertex u = 0)
    {e : Fin δ.graph.edgeCount} (hj : Joins δ e u w) :
    ∃ k, δ.diagram.presentation.map.vertex w = k + 1 ∧ PortUsedBy δ ⟨u, k⟩ e := by
  obtain ⟨c', w', k, -, hc', hw', hlink⟩ := link_ends δ e
  have hj' := joins_of_link hlink
  have hw'ne : δ.diagram.presentation.map.vertex w' ≠ 0 := by rw [hw']; omega
  have hcu : c' = u := by
    rcases hj with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hj' with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
    · exact hs'.symm.trans hs
    · exact absurd ((hs'.symm.trans hs) ▸ hu) hw'ne
    · exact absurd ((ht'.symm.trans ht) ▸ hu) hw'ne
    · exact ht'.symm.trans ht
  subst hcu
  have hww : w' = w := joins_unique hj' hj
  subst hww
  exact ⟨k, hw', (used_of_link hlink).1⟩

/-- **Labels determine vertices**: a ray-injective diagram has at most one
centre, one `[−p(a)]` and one `[−q(b)]`. -/
private theorem label_injective (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (hi : DiagramRayInjective δ) (v w : Fin δ.graph.vertexCount)
    (h : δ.diagram.presentation.map.vertex v = δ.diagram.presentation.map.vertex w) :
    v = w := by
  by_cases hc : ∃ u, δ.diagram.presentation.map.vertex u = 0
  · obtain ⟨u, hu⟩ := hc
    rcases around_centre δ hi u hu v with hv | ⟨ev, hjv⟩ <;>
      rcases around_centre δ hi u hu w with hw | ⟨ew, hjw⟩
    · exact hv.trans hw.symm
    · obtain ⟨k, hk, -⟩ := linked_to_centre δ hu hjw
      rw [hv, hu, hk] at h
      omega
    · obtain ⟨k, hk, -⟩ := linked_to_centre δ hu hjv
      rw [hw, hu, hk] at h
      omega
    · obtain ⟨k, hk, hused⟩ := linked_to_centre δ hu hjv
      obtain ⟨k', hk', hused'⟩ := linked_to_centre δ hu hjw
      have hkk : k = k' := by rw [hk, hk'] at h; omega
      subst hkk
      have hee := hi _ ev ew hused hused'
      subst hee
      exact joins_unique hjv hjw
  · have hz : δ.graph.edgeCount = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      obtain ⟨u, -, -, -, hu, -, -⟩ := link_ends δ ⟨0, hpos⟩
      exact hc ⟨u, hu⟩
    exact δ.diagram.connected.vertex_eq_of_edgeless hz v w

/-- Only the indices 0, 1 and 2 hold stars. -/
private theorem occurs_lt (δ : DiagramOver (quotientOfRaw (Φ share)) C) {i : Nat}
    (h : Occurs δ.raw i) : i < 3 := by
  obtain ⟨ρ, hraw⟩ := raw_renaming δ
  rw [← hraw] at h
  refine Nat.lt_of_not_le fun hge => ?_
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  have h2 : i ≠ 2 := by omega
  simp [Occurs, renameRawConstellation, Φ, h0, h1, h2] at h

/-- Every label is 0, 1 or 2. -/
private theorem label_lt (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (v : Fin δ.graph.vertexCount) :
    δ.diagram.presentation.map.vertex v < 3 :=
  occurs_lt δ (δ.diagram.presentation.map.vertexDefined v)

/-- The port of the centre end of a link: 0 for `p`, 1 for `q`. -/
private def kind (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (e : Fin δ.graph.edgeCount) : Nat :=
  if δ.diagram.presentation.map.vertex (δ.graph.source e) = 0 then
    (δ.diagram.presentation.leftPort e).position
  else (δ.diagram.presentation.rightPort e).position

private theorem kind_spec (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (e : Fin δ.graph.edgeCount) :
    ∃ u w : Fin δ.graph.vertexCount,
      kind δ e < 2 ∧ δ.diagram.presentation.map.vertex u = 0 ∧
      δ.diagram.presentation.map.vertex w = kind δ e + 1 ∧
      SameUndirectedLink (⟨u, kind δ e⟩ : RayPort δ.graph) ⟨w, 0⟩
        (δ.diagram.presentation.leftPort e) (δ.diagram.presentation.rightPort e) := by
  obtain ⟨u, w, k, hk, hu, hw, hlink⟩ := link_ends δ e
  have hkind : kind δ e = k := by
    unfold kind
    rcases hlink with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have hs : δ.graph.source e = u := (congrArg RayPort.vertex h1).symm
      rw [ite_eq_left (by rw [hs]; exact hu), ← h1]
    · have hs : δ.graph.source e = w := (congrArg RayPort.vertex h2).symm
      rw [ite_eq_right (by rw [hs, hw]; omega), ← h1]
  rw [hkind]
  exact ⟨u, w, hk, hu, hw, hlink⟩

private theorem kind_lt (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (e : Fin δ.graph.edgeCount) : kind δ e < 2 :=
  let ⟨_, _, h, _⟩ := kind_spec δ e
  h

/-- The full diagram's ports: link `k` joins port `k` of the centre to port 0
of the test labelled `k + 1`. -/
private theorem full_link (k : Fin 2) :
    (full share).diagram.presentation.leftPort k = ⟨(0 : Fin 3), k.val⟩ ∧
    (full share).diagram.presentation.rightPort k =
      ⟨(⟨k.val + 1, by have := k.isLt; omega⟩ : Fin 3), 0⟩ := by
  rcases fin_two_cases k with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Each vertex goes to the full diagram's vertex with its label. -/
private def fullVertex (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (v : Fin δ.graph.vertexCount) : Fin 3 :=
  ⟨δ.diagram.presentation.map.vertex v, label_lt δ v⟩

/-- Each link goes to the full diagram's link of its kind. -/
private def fullEdge (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (e : Fin δ.graph.edgeCount) : Fin 2 :=
  ⟨kind δ e, kind_lt δ e⟩

private theorem fullEdge_link (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (e : Fin δ.graph.edgeCount) :
    SameUndirectedLink
      (mapPortBy (g := δ.graph)
        (h := (full share).graph) (fullVertex δ)
        (δ.diagram.presentation.leftPort e))
      (mapPortBy (g := δ.graph)
        (h := (full share).graph) (fullVertex δ)
        (δ.diagram.presentation.rightPort e))
      ((full share).diagram.presentation.leftPort (fullEdge δ e))
      ((full share).diagram.presentation.rightPort (fullEdge δ e)) := by
  obtain ⟨u, w, -, hu, hw, hlink⟩ := kind_spec δ e
  obtain ⟨hl, hr⟩ := full_link (share := share) (fullEdge δ e)
  have hmu : fullVertex δ u = 0 := Fin.ext hu
  have hmw : fullVertex δ w = ⟨kind δ e + 1, by have := kind_lt δ e; omega⟩ := Fin.ext hw
  rw [hl, hr]
  rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [← h1]
      show (⟨fullVertex δ u, kind δ e⟩ : RayPort graph) = ⟨0, kind δ e⟩
      rw [hmu]
    · rw [← h2]
      show (⟨fullVertex δ w, 0⟩ : RayPort graph) = _
      rw [hmw]
      rfl
  · refine Or.inr ⟨?_, ?_⟩
    · rw [← h2]
      show (⟨fullVertex δ w, 0⟩ : RayPort graph) = _
      rw [hmw]
      rfl
    · rw [← h1]
      show (⟨fullVertex δ u, kind δ e⟩ : RayPort graph) = ⟨0, kind δ e⟩
      rw [hmu]

/-- **Every ray-injective diagram embeds in the full diagram**, each vertex at
the vertex with its label and each link at the link of its kind. -/
private theorem embeds_in_full (δ : DiagramOver (quotientOfRaw (Φ share)) C)
    (hi : DiagramRayInjective δ) : Nonempty (DiagramEmbedding δ (full share)) := by
  refine ⟨{
    vertex := ⟨fullVertex δ, fun v w h => label_injective δ hi v w (congrArg Fin.val h)⟩
    edge := ⟨fullEdge δ, fun e f h => ?_⟩
    starLabel := fun _ => rfl
    rayLink := fullEdge_link δ }⟩
  obtain ⟨u, w, -, hu, -, hlink⟩ := kind_spec δ e
  obtain ⟨u', w', -, hu', -, hlink'⟩ := kind_spec δ f
  have huu : u = u' := label_injective δ hi u u' (hu.trans hu'.symm)
  subst huu
  have hk : kind δ e = kind δ f := congrArg Fin.val h
  have hf := (used_of_link hlink').1
  rw [← hk] at hf
  exact hi _ e f (used_of_link hlink).1 hf

/-- **An embedding of the full diagram in a ray-injective diagram reaches every
link**: each link is the one of its kind at the only centre. -/
private theorem full_embedding_onto (ε : DiagramOver (quotientOfRaw (Φ share)) C)
    (hi : DiagramRayInjective ε) (f : DiagramEmbedding (full share) ε)
    (e : Fin ε.graph.edgeCount) : ∃ t, f.edge.forward t = e := by
  obtain ⟨u, w, hk, hu, -, hlink⟩ := kind_spec ε e
  let t : Fin 2 := ⟨kind ε e, hk⟩
  refine ⟨t, ?_⟩
  have hcentre : f.vertex.forward (0 : Fin 3) = u :=
    label_injective ε hi _ _ ((f.starLabel (0 : Fin 3)).symm.trans hu.symm)
  have hused : PortUsedBy ε ⟨u, kind ε e⟩ (f.edge.forward t) := by
    obtain ⟨hl, -⟩ := full_link (share := share) t
    have hlink' := f.rayLink t
    rw [hl] at hlink'
    rw [← hcentre]
    rcases hlink' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
  exact hi _ _ e hused (used_of_link hlink).1

private theorem iso_of_full_embedding (ε : DiagramOver (quotientOfRaw (Φ share)) C)
    (hi : DiagramRayInjective ε) (f : DiagramEmbedding (full share) ε) :
    Nonempty (DiagramOverIsomorphism (full share) ε) :=
  incidence_complete_embedding_is_iso f (fun _ e _ => full_embedding_onto ε hi f e)
    (fun _ e _ => full_embedding_onto ε hi f e)

end Links

/-! ## One saturated class -/

/-- The full diagram's class, as a ray-injective diagram. -/
def fullClass (share : Bool) : RayInjectiveDiagram (quotientOfRaw (Φ share)) C :=
  ⟨sourceDiagramOf (full share), full_rayInjective share⟩

/-- **The full diagram is saturated** among ray-injective diagrams: whatever
extends it is isomorphic to it. -/
theorem full_saturated (share : Bool) : RayInjectiveSaturated (fullClass share) := by
  intro e hext
  have hextCopy := hext
  obtain ⟨_, ε, _, he, _⟩ := hext
  obtain ⟨f⟩ := sourceExtension_all_presentations hextCopy (full share) ε rfl he
  have hi : DiagramRayInjective ε := by
    have h : (sourceDiagramOf ε).rayInjective := by
      rw [he]
      exact e.property
    exact h
  obtain ⟨iso⟩ := iso_of_full_embedding ε hi f
  change SourceExtension e.val (sourceDiagramOf (full share))
  rw [← he, ← sourceDiagram_eq_of_iso iso]
  exact sourceExtension_refl _

/-- **It is the only saturated class**: a saturated diagram embeds in the full
one, so the full one embeds back, and they are isomorphic. -/
theorem saturated_iff {share : Bool} (d : RayInjectiveDiagram (quotientOfRaw (Φ share)) C) :
    RayInjectiveSaturated d ↔ d = fullClass share := by
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := d
    induction x using Quotient.inductionOn with
    | _ δ =>
      change DiagramRayInjective δ at hx
      obtain ⟨g⟩ := embeds_in_full δ hx
      have hback := hs (fullClass share) ⟨δ, full share, rfl, rfl, ⟨g⟩⟩
      obtain ⟨f⟩ := sourceExtension_all_presentations hback (full share) δ rfl rfl
      obtain ⟨iso⟩ := iso_of_full_embedding δ hx f
      exact Subtype.ext (sourceDiagram_eq_of_iso iso).symm
  · rintro rfl
    exact full_saturated share

/-! ## Correctness -/

/-- The constants, scoped. -/
private def ca {ι : Type} : ScopedTerm σ ι := .app (.plain 2) Fin.elim0
private def cb {ι : Type} : ScopedTerm σ ι := .app (.plain 3) Fin.elim0
private def cc {ι : Type} : ScopedTerm σ ι := .app (.plain 4) Fin.elim0

private theorem subst_ca {ι : Type} (η : ι → Nat → ScopedTerm σ ι) :
    ScopedTerm.subst η ca = ca :=
  congrArg (ScopedTerm.app (.plain 2)) (funext fun i => Fin.elim0 i)

private theorem subst_cb {ι : Type} (η : ι → Nat → ScopedTerm σ ι) :
    ScopedTerm.subst η cb = cb :=
  congrArg (ScopedTerm.app (.plain 3)) (funext fun i => Fin.elim0 i)

private theorem scoped_a {ι : Type} (η : ι → Nat → ScopedTerm σ ι) (v : ι) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v (Term.underlying a)) = ca :=
  congrArg (ScopedTerm.app (.plain 2)) (funext fun i => Fin.elim0 i)

private theorem scoped_b {ι : Type} (η : ι → Nat → ScopedTerm σ ι) (v : ι) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v (Term.underlying b)) = cb :=
  congrArg (ScopedTerm.app (.plain 3)) (funext fun i => Fin.elim0 i)

/-- One argument of an equation between two unary terms. -/
private theorem arg {ι : Type} {f : Nat} {xs ys : Fin (Head.plain f : Head σ).arity → ScopedTerm σ ι}
    (h : ScopedTerm.app (Head.plain f : Head σ) xs = ScopedTerm.app (Head.plain f : Head σ) ys)
    (j : Fin (Head.plain f : Head σ).arity) : xs j = ys j :=
  congrFun (eq_of_heq (ScopedTerm.app.inj h).2) j

/-- **With a shared variable, the full diagram is not correct**: its links
force `X = a` and `X = b`. -/
theorem full_not_correct_shared : ¬ (full true).correct2022 := by
  rintro ⟨η, hη⟩
  have hp : η (0 : Fin 3) 0 = ca :=
    (arg (hη (0 : Fin 2)) ⟨0, by decide⟩).trans (scoped_a η (1 : Fin 3))
  have hq : η (0 : Fin 3) 0 = cb :=
    (arg (hη (1 : Fin 2)) ⟨0, by decide⟩).trans (scoped_b η (2 : Fin 3))
  have hab := (ScopedTerm.app.inj (hp.symm.trans hq)).1
  cases hab

/-- `X := a` and `Y := b`, and every other variable fixed. -/
private def independentSubstitution :
    Fin (full false).graph.vertexCount → Nat →
      ScopedTerm σ (Fin (full false).graph.vertexCount) := fun v x =>
  if v.val = 0 ∧ x = 0 then ca else if v.val = 0 ∧ x = 1 then cb else .var v x

/-- **With independent variables, the full diagram has a principal solution**:
`X := a`, `Y := b`. -/
def independentPrincipal : (full false).PrincipalProblemSolution where
  substitution := independentSubstitution
  solves := by
    intro e
    rcases fin_two_cases e with rfl | rfl
    · exact congrArg (ScopedTerm.app (.plain 0)) (funext fun _ => (scoped_a _ (1 : Fin 3)).symm)
    · exact congrArg (ScopedTerm.app (.plain 1)) (funext fun _ => (scoped_b _ (2 : Fin 3)).symm)
  principal := by
    intro η hη
    have hp : η (0 : Fin 3) 0 = ca :=
      (arg (hη (0 : Fin 2)) ⟨0, by decide⟩).trans (scoped_a η (1 : Fin 3))
    have hq : η (0 : Fin 3) 1 = cb :=
      (arg (hη (1 : Fin 2)) ⟨0, by decide⟩).trans (scoped_b η (2 : Fin 3))
    refine ⟨η, fun v x => ?_⟩
    change η v x = ScopedTerm.subst η (independentSubstitution v x)
    unfold independentSubstitution
    by_cases h0 : v.val = 0 ∧ x = 0
    · rw [ite_eq_left h0, subst_ca]
      obtain ⟨hv, rfl⟩ := h0
      rw [show v = (0 : Fin 3) from Fin.ext hv]
      exact hp
    · rw [ite_eq_right h0]
      by_cases h1 : v.val = 0 ∧ x = 1
      · rw [ite_eq_left h1, subst_cb]
        obtain ⟨hv, rfl⟩ := h1
        rw [show v = (0 : Fin 3) from Fin.ext hv]
        exact hq
      · rw [ite_eq_right h1]
        rfl

/-- With independent variables, the full diagram is correct. -/
theorem full_correct_independent : (full false).correct2022 :=
  ⟨_, independentPrincipal.solves⟩

/-! ## The output -/

/-- The centre's `c` is free. -/
theorem c_free (share : Bool) : FreePort (full share) ⟨(0 : Fin 3), 2⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨3, centre share⟩ : RawStar σ), rfl, ?_⟩
    change (2 : Nat) < 3
    decide
  · rintro ⟨e, he⟩
    rcases fin_two_cases e with rfl | rfl <;> rcases he with he | he <;>
      (have := congrArg RayPort.position he; cases share <;> exact absurd this (by decide))

/-- **`c` is the only free ray** of the full diagram. -/
theorem only_free (share : Bool) (p : RayPort (full share).graph)
    (hp : FreePort (full share) p) : p = ⟨(0 : Fin 3), 2⟩ := by
  obtain ⟨⟨s, hs, hlt⟩, hnot⟩ := hp
  rcases p with ⟨v, k⟩
  change k < s.1 at hlt
  rcases fin_three_cases v with rfl | rfl | rfl
  · have hn : s.1 = 3 := by
      change (quotientOfRaw (Φ share)) 0 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · exact False.elim (hnot ⟨(0 : Fin 2), Or.inl rfl⟩)
    · exact False.elim (hnot ⟨(1 : Fin 2), Or.inl rfl⟩)
    · rfl
  · have hn : s.1 = 1 := by
      change (quotientOfRaw (Φ share)) 1 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    obtain rfl : k = 0 := by omega
    exact False.elim (hnot ⟨(0 : Fin 2), Or.inr rfl⟩)
  · have hn : s.1 = 1 := by
      change (quotientOfRaw (Φ share)) 2 = some s at hs
      simp [quotientOfRaw, Φ] at hs
      cases hs
      rfl
    rw [hn] at hlt
    obtain rfl : k = 0 := by omega
    exact False.elim (hnot ⟨(1 : Fin 2), Or.inr rfl⟩)

private def freeC (share : Bool) : (full share).FreeRayWitness where
  port := ⟨(0 : Fin 3), 2⟩
  ray := { count := 3, star := centre share, found := rfl, index := 2 }
  position_eq := rfl
  free := c_free share

/-- **Every principal solution actualises the free ray to `c`**: it is ground. -/
theorem actualisation_c (θ : (full false).PrincipalProblemSolution)
    (p : {p : RayPort (full false).graph // FreePort (full false) p}) :
    θ.actualisation p = cc := by
  have hp : p = ⟨(freeC false).port, (freeC false).free⟩ := Subtype.ext (only_free false p.val p.property)
  rw [hp, θ.actualisation_witness (freeC false)]
  exact congrArg (ScopedTerm.app (.plain 4)) (funext fun i => Fin.elim0 i)

/-- The one index of a one-ray star. -/
private def unitOrder : IndexBijection (Fin 1) Unit where
  forward := fun _ => ()
  backward := fun _ => 0
  leftInv := fun i => Fin.ext (by have := i.isLt; show 0 = i.val; omega)
  rightInv := fun _ => rfl

/-- The star `[c]`, as a scoped family. -/
def starC : Unit → ScopedTerm σ (Fin 1) := fun _ => cc

/-- The output is `[c]`, up to mutual instances. -/
private theorem output_equivalent_c (θ : (full false).PrincipalProblemSolution) :
    OutputEquivalent θ.actualisation starC := by
  refine ⟨⟨fun _ => (), fun _ => ⟨(freeC false).port, (freeC false).free⟩,
      fun p => Subtype.ext (only_free false p.val p.property).symm, fun _ => rfl⟩,
    ⟨fun _ _ => .var 0 0, fun p => ?_⟩, ⟨fun _ _ => .var (0 : Fin 3) 0, fun _ => ?_⟩⟩
  · rw [actualisation_c θ p]
    exact congrArg (ScopedTerm.app (.plain 4)) (funext fun i => Fin.elim0 i)
  · rw [actualisation_c θ]
    exact congrArg (ScopedTerm.app (.plain 4)) (funext fun i => Fin.elim0 i)

/-! ## The census -/

/-- **With a shared variable, the execution is empty**: the full diagram's
class is the only saturated one, and it is not correct. -/
theorem shared_no_class (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ true)) C) :
    False := by
  have h := (saturated_iff d.val).mp d.property.1
  have hc := d.property.2
  rw [h] at hc
  exact full_not_correct_shared hc

/-- The independent centre's class. -/
def independentClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ false)) C :=
  ⟨fullClass false, full_saturated false, full_correct_independent⟩

/-- **With independent variables, the execution has exactly one class.** -/
theorem independent_unique (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ false)) C) :
    d = independentClass :=
  Subtype.ext ((saturated_iff d.val).mp d.property.1)

/-- **Its entry is the star `[c]`**, up to α-equivalence and reindexing,
whatever hypothesis supplies the principal unifiers. -/
theorem rayInjectiveExecution_independent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ false)) C) :
    rayInjectiveExecution hMGU d = Quotient.mk _ ⟨1, fun _ => c⟩ := by
  rw [independent_unique d]
  let P : independentClass.Presentation := ⟨full false, rfl, independentPrincipal⟩
  rw [rayInjectiveExecution_eq hMGU P]
  have h1 := (output_equivalent_c independentPrincipal).variant.outputRawStar_variant
    P.diagram.freePortOrder unitOrder (ScopeCode.forFin _) (ScopeCode.forFin 1)
  have h2 : (outputRawStar unitOrder (ScopeCode.forFin 1) starC).Variant ⟨1, fun _ => c⟩ :=
    ⟨IndexBijection.identity _, VariablePermutation.identity, fun _ =>
      (Term.rename_id _).trans (congrArg (Term.app (.plain 4)) (funext fun i => Fin.elim0 i))⟩
  exact Quotient.sound (h1.trans h2)

/-! ## ES2022 Def 5.1's `⊥^1`

`Φ share` is the union of the centre alone with the tests, up to presentation, so
the census says whether the centre is orthogonal to the tests. -/

section Orthogonality

/-- The centre alone, at index 0. -/
def centreOnly (share : Bool) : RawConstellation σ := fun i =>
  if i = 0 then some ⟨3, centre share⟩ else none

/-- The tests: `[−p(a)]` at index 0 and `[−q(b)]` at index 1. -/
def tests : RawConstellation σ := fun i =>
  if i = 0 then some ⟨1, testP⟩ else if i = 1 then some ⟨1, testQ⟩ else none

/-- Exchanging the indices 2 and 3. -/
private def swap23 (k : Nat) : Nat := if k = 2 then 3 else if k = 3 then 2 else k

private theorem swap23_swap23 (k : Nat) : swap23 (swap23 k) = k := by
  unfold swap23
  by_cases h2 : k = 2
  · subst h2; rfl
  · by_cases h3 : k = 3
    · subst h3; rfl
    · simp [h2, h3]

/-- The union has the centre at 0 and the tests at 1 and 3: it is `Φ share` with
the indices 2 and 3 exchanged. -/
private theorem union_eq (share : Bool) (k : Nat) :
    (centreOnly share).disjointUnion tests k = Φ share (swap23 k) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | n + 4 =>
    have h0 : (n + 4) / 2 ≠ 0 := by omega
    have h1 : (n + 4) / 2 ≠ 1 := by omega
    simp [RawConstellation.disjointUnion, centreOnly, tests, Φ, swap23, h0, h1]

/-- **`centreOnly share ⊎ tests` is `Φ share`, up to presentation**: the union
interleaves the indices, so its second test is at index 3, which moves to 2. -/
def unionEquiv (share : Bool) :
    ((centreOnly share).disjointUnion tests).PresentationEquiv (Φ share) :=
  RawConstellation.PresentationEquiv.ofOccurrences
    { forward := fun o => ⟨swap23 o.val, by rw [← union_eq]; exact o.property⟩
      backward := fun o => ⟨swap23 o.val, by rw [union_eq, swap23_swap23]; exact o.property⟩
      leftInv := fun o => Subtype.ext (swap23_swap23 o.val)
      rightInv := fun o => Subtype.ext (swap23_swap23 o.val) }
    fun o => Option.get_of_eq_some _ ((union_eq share o.val).trans (Option.some_get _).symm)

/-- **With the shared variable, the centre is not orthogonal to the tests for `⊥^1`,
counting classes** (thesis §69.4's `|AEx_C(Φ₁ ⊎ Φ₂)| = 1`), on the ray-injective
execution: the union has no ray-injective correct saturated class, since its classes
correspond to those of `Φ true` (`shared_no_class`). -/
theorem not_orthogonalOneClasses_shared : ¬ OrthogonalOneClasses C (centreOnly true) tests := by
  intro h
  obtain ⟨d, -⟩ := RawConstellation.SingleClass.of_presentationEquiv (unionEquiv true) h
  exact shared_no_class d

/-- **With independent variables, it is orthogonal to them for `⊥^1`, counting
classes**: the union has exactly one ray-injective correct saturated class, the one
that corresponds to `independentClass`. -/
theorem orthogonalOneClasses_independent : OrthogonalOneClasses C (centreOnly false) tests :=
  RawConstellation.SingleClass.of_presentationEquiv (unionEquiv false).symm
    ⟨independentClass, independent_unique⟩

/-- **`⊥^fin` does not separate the two centres**, counting classes (thesis §69.4), on
the ray-injective execution: the union has no class with the shared variable and one
with independent variables. So it does not on sets of entries either
(`OrthogonalFinClasses.orthogonalFin`). -/
theorem orthogonalFinClasses_centreOnly (share : Bool) :
    OrthogonalFinClasses C (centreOnly share) tests := by
  cases share
  · exact RawConstellation.FiniteClasses.of_presentationEquiv (unionEquiv false).symm
      ⟨[independentClass], fun d => List.mem_singleton.mpr (independent_unique d)⟩
  · exact ⟨[], fun d => (shared_no_class (d.transport (unionEquiv true))).elim⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **On sets of entries, with the shared variable, the centre is not orthogonal to
the tests for `⊥^1`** (ES2022 Def 5.1, with Def 2.27's execution as a set), on the
ray-injective execution under any `hMGU`: the union has no class, so its execution
has no entry. -/
theorem not_orthogonalOne_shared : ¬ OrthogonalOne hMGU C (centreOnly true) tests := by
  rintro ⟨s, hs⟩
  obtain ⟨d, -⟩ := (hs s).mpr rfl
  exact shared_no_class (d.transport (unionEquiv true))

/-- **With independent variables, it is**: the union's one class gives one entry. -/
theorem orthogonalOne_independent : OrthogonalOne hMGU C (centreOnly false) tests :=
  OrthogonalOneClasses.orthogonalOne hMGU C orthogonalOneClasses_independent

/-- **Sharing a variable decides `⊥^1` against `[−p(a)] + [−q(b)]`** (ES2022 Def 5.1,
thesis §69.4), on the ray-injective execution: the centre with the shared variable is
not orthogonal to the tests and the one with independent variables is, counting
classes and, for every `hMGU`, on sets of entries. -/
theorem sharing_decides_orthogonalOne :
    ¬ OrthogonalOneClasses C (centreOnly true) tests ∧
      OrthogonalOneClasses C (centreOnly false) tests ∧
      ¬ OrthogonalOne hMGU C (centreOnly true) tests ∧
      OrthogonalOne hMGU C (centreOnly false) tests :=
  ⟨not_orthogonalOneClasses_shared, orthogonalOneClasses_independent,
    not_orthogonalOne_shared hMGU, orthogonalOne_independent hMGU⟩

end Orthogonality

end TranscendentalSyntax.SourceStellar.ContextualSharingCensus
