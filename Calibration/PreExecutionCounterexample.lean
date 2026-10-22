import TranscendentalSyntax.DiagramDecomposition
import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.PartialExecutionFragment

/-!
# ES2022 Lemma 3.17 and Thm 3.18 fail inside the head-coloured fragment

ES2022 Lemma 3.17 (p. 28) states `Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′) = Ex_{A∪B}(Φ ⊎ Φ′)` when
`Φ ⋒_{A∪B} Φ′ = ∅`, and Thm 3.18 (p. 29) takes `Φ′ := ∅` to conclude
`Ex_B(Ex_A(Φ)) = Ex_{A∪B}(Φ) = Ex_A(Ex_B(Φ))`. Eng's thesis (*An exegesis of
transcendental syntax*, tel-04179276v2) states them again as Lemma 64.9 and
Thm 64.10, in Chapter 9 on objective constellations, with a condition on shared
rays that also holds trivially for `Φ′ = ∅`.

This module refutes both with `Φ′ = ∅`, inside the fragment both sources use:
every ray is a colour applied to uncoloured arguments (ES2022 p. 9, after
Def 2.2; the thesis's objective rays, §48.7), and the selections are sets of
colour names, closed under `op` (`selections_opClosed`), as ES2022 Example 2.13
writes `⋈_{c}` and the thesis `Ex_{c}`. With selections of colour names, both
polarities included, the library's `Dual`, a common colour name and the thesis's
§49.10 select the same links on these rays, so, unlike `ConfluenceCounterexample`
(#175), it does not turn on that choice. Read with one signed colour common to
both rays, Def 2.11 would select none of the three links, as their heads have
opposite signs, and the example would not apply.

The constellation is `Φ = [+a(X), +b(X)] + [−b(0)] + [−a(Y), +c(Y)] + [−c(1)]`,
with `A = {a}` and `B = {b, c}`, disjoint (`SA_SB_disjoint`):
- **For `A ∪ B`, no class is correct** (`no_class`), so `Ex_{A∪B}(Φ)` has no
  occurrence (`executionAB_empty`). Every ray has a partner, so a saturated
  diagram uses every ray (`not_rayInjectiveSaturated_of_linkable`): from a vertex
  on `[+a(X), +b(X)]`, the `b`-link gives `X = 0`, the `a`-link `X = Y` for a
  vertex on `[−a(Y), +c(Y)]`, and its `c`-link `Y = 1`.
- **For `B`, the stars are committed separately.** `[+a(X), +b(X)]` linked to
  `[−b(0)]` is a correct saturated class (`pairClass`), and every ray of
  `Ex_B(Φ)` is `+a(0)` or `−a(1)` (`executionB_ray`). These do not unify, so
  `Ex_B(Φ)` has no link for any selection (`executionB_no_link`), and executing
  it again, for `A ∪ B` or for `A`, leaves an occurrence
  (`execution_after_B_nonempty`).
- Hence, for every `hMGU`, `Ex_{A∪B}(Ex_B(Φ))` is not an equivalent presentation
  of `Ex_{A∪B}(Φ)` (`lemma3_17_fails`), and nor is `Ex_A(Ex_B(Φ))`
  (`theorem3_18_fails`). Equal constellations are equivalent presentations, so
  they differ as constellations too.
- **The hypotheses of the repair proposed on #135.** The example is in the
  fragment (`objective`, `selections_opClosed`) but not separated
  (`not_separated`): `X` occurs in `+a(X)` and in `+b(X)`. With `+b(Y)` instead,
  `[+a(X), +b(Y)] + [−b(0)]` is separated (`separated`).

Where the printed proofs break: the proof of Lemma 3.17 (and of the thesis's
Lemma 64.9) expands each star of `Ex_B(Φ)` back into its producing diagram
(ES2022's "blow-up", the thesis's "star expansion") and asserts that the result
is saturated; the proof of Thm 3.18 applies Lemma 3.17 with `Φ′ = ∅`. Expanding `[+a(0)]` gives `[+a(X), +b(X)]` linked
to `[−b(0)]`, whose `+a(X)` can still be linked to `[−a(Y), +c(Y)]` in `Φ`:
executing for `B` erased that link, but `Φ` still has it, so the expanded diagram
is not saturated. The condition on shared variables or rays only concerns `Φ′`,
and is vacuous for `Φ′ = ∅`.

Scope: ES2022's execution (Def 2.27) on ray-injective diagrams (ES2020 Def 18),
with ES2022's correctness (Def 2.23) and structural saturation (Def 2.19), as in
`Execution`, placed in a constellation by `rayInjectiveExecutionRaw` (#135,
gate 4). This is the library's reconstruction of the intended execution, not the
literal ES2022 Def 2.16, which asks only for a simple ray-link graph (a
discrepancy recorded on #30): there, the used `b`-ray of the `B`-pair could take a
second `[−b(0)]`, so the pair would not be saturated, and the failure is not
proved for that domain. Not formalised here: that executing for `A` first gives no occurrence
either, so that the order of execution matters; by hand, `Ex_A(Φ)` is
`[+b(X), +c(X)] + [−b(0)] + [−c(1)]`, and its only saturated diagram for `B`
needs `X = 0` and `X = 1`. A calibration for #135's gate 5.

The path is also glued from its two `B`-pairs (`pathGluing`, `DiagramGluing`), and
decomposes for `B` back into them, two parts and one link (`path_decomposition`,
`DiagramDecomposition`).
-/

namespace TranscendentalSyntax.SourceStellar.PreExecutionCounterexample

/-! ## The constellation -/

/-- Two constants, `0` (`0`) and `1` (`1`), and three unary colours, `a` (`2`),
`b` (`3`) and `c` (`4`). -/
def σ : Signature where
  arity := fun f => if f < 2 then 0 else 1
  colourable := fun f => f = 2 ∨ f = 3 ∨ f = 4

/-- `0`. -/
def zero : Term σ := .app (.plain 0) Fin.elim0

/-- `1`. -/
def one : Term σ := .app (.plain 1) Fin.elim0

/-- `±a(t)`. -/
def colA (p : Bool) (t : Term σ) : Term σ := .app (.colour p 2 (Or.inl rfl)) (fun _ => t)

/-- `±b(t)`. -/
def colB (p : Bool) (t : Term σ) : Term σ := .app (.colour p 3 (Or.inr (Or.inl rfl))) (fun _ => t)

/-- `±c(t)`. -/
def colC (p : Bool) (t : Term σ) : Term σ := .app (.colour p 4 (Or.inr (Or.inr rfl))) (fun _ => t)

/-- `[+a(X), +b(X)]`. -/
def starAB : Star σ 2 := fun j => if j.val = 0 then colA true (.var 0) else colB true (.var 0)

/-- `[−b(0)]`. -/
def starB : Star σ 1 := fun _ => colB false zero

/-- `[−a(Y), +c(Y)]`. -/
def starAC : Star σ 2 := fun j => if j.val = 0 then colA false (.var 0) else colC true (.var 0)

/-- `[−c(1)]`. -/
def starC : Star σ 1 := fun _ => colC false one

/-- `Φ = [+a(X), +b(X)] + [−b(0)] + [−a(Y), +c(Y)] + [−c(1)]`. Every ray is a colour
applied to an uncoloured argument. -/
def Φ : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starAB⟩ else if i = 1 then some ⟨1, starB⟩
  else if i = 2 then some ⟨2, starAC⟩ else if i = 3 then some ⟨1, starC⟩ else none

/-- The colour `a`, with either polarity. -/
def SA : Bool → Nat → Prop := fun _ f => f = 2

/-- The colours `b` and `c`, with either polarity. -/
def SB : Bool → Nat → Prop := fun _ f => f = 3 ∨ f = 4

/-- The three colours. -/
def SAB : Bool → Nat → Prop := fun _ f => f = 2 ∨ f = 3 ∨ f = 4

/-- `A` and `B` are disjoint. -/
theorem SA_SB_disjoint (p : Bool) (f : Nat) : SA p f → ¬ SB p f := by
  intro ha hb
  change f = 2 at ha
  change f = 3 ∨ f = 4 at hb
  omega

/-- `A ∪ B`. -/
theorem SAB_eq_union : SAB = fun p f => SA p f ∨ SB p f :=
  rfl

/-- **The selections are sets of names**: closed under `op`, which flips the
polarity. -/
theorem selections_opClosed (p : Bool) (f : Nat) :
    (SA p f ↔ SA (!p) f) ∧ (SB p f ↔ SB (!p) f) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-! ## The rays of every representative -/

/-- The ray at a star index and position. -/
def baseRay : Nat → Nat → Term σ
  | 0, 0 => colA true (.var 0)
  | 0, _ => colB true (.var 0)
  | 1, _ => colB false zero
  | 2, 0 => colA false (.var 0)
  | 2, _ => colC true (.var 0)
  | _, _ => colC false one

/-- The six rays. -/
def RayKind (i k : Nat) : Prop :=
  (i = 0 ∧ k = 0) ∨ (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) ∨ (i = 2 ∧ k = 0) ∨ (i = 2 ∧ k = 1) ∨
    (i = 3 ∧ k = 0)

private theorem raw_renaming {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S) :
    ∃ ρ : Nat → VariablePermutation, renameRawConstellation ρ Φ = ε.raw :=
  (quotientOfRaw_eq_iff_renaming Φ ε.raw).mp ε.identifies.symm

/-- Every ray of a representative is one of the six, renamed. -/
private theorem ray_cases {R : RawConstellation σ} {ρ : Nat → VariablePermutation}
    (hρ : renameRawConstellation ρ Φ = R) {i : Nat} (r : IndexedRay R i) :
    RayKind i r.index.val ∧ r.value = Term.rename (ρ i).forward (baseRay i r.index.val) := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : R 0 = some ⟨2, renameStar (ρ 0).forward starAB⟩ := by
      rw [← hρ]
      simp [renameRawConstellation, renameRawStar, Φ]
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay R 0 :=
      { count := 2, star := renameStar (ρ 0).forward starAB, found := hs,
        index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · refine ⟨Or.inl ⟨rfl, hz⟩, ?_⟩
      change Term.rename _ (starAB ⟨r.index.val, hb⟩) = _
      simp only [starAB, hz]
      rfl
    · have h1' : r.index.val = 1 := by omega
      refine ⟨Or.inr (Or.inl ⟨rfl, h1'⟩), ?_⟩
      change Term.rename _ (starAB ⟨r.index.val, hb⟩) = _
      simp only [starAB, h1']
      rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : R 1 = some ⟨1, renameStar (ρ 1).forward starB⟩ := by
        rw [← hρ]
        simp [renameRawConstellation, renameRawStar, Φ]
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hp : r.index.val = 0 := by omega
      let s : IndexedRay R 1 :=
        { count := 1, star := renameStar (ρ 1).forward starB, found := hs, index := 0 }
      refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, hp⟩)), ?_⟩
      rw [IndexedRay.value_eq_of_position r s (by simpa [s] using hp)]
      rfl
    · by_cases h2 : i = 2
      · subst i
        have hs : R 2 = some ⟨2, renameStar (ρ 2).forward starAC⟩ := by
          rw [← hρ]
          simp [renameRawConstellation, renameRawStar, Φ]
        have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
        have hb : r.index.val < 2 := by omega
        let s : IndexedRay R 2 :=
          { count := 2, star := renameStar (ρ 2).forward starAC, found := hs,
            index := ⟨r.index.val, hb⟩ }
        rw [IndexedRay.value_eq_of_position r s rfl]
        by_cases hz : r.index.val = 0
        · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hz⟩))), ?_⟩
          change Term.rename _ (starAC ⟨r.index.val, hb⟩) = _
          simp only [starAC, hz]
          rfl
        · have h1' : r.index.val = 1 := by omega
          refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1'⟩)))), ?_⟩
          change Term.rename _ (starAC ⟨r.index.val, hb⟩) = _
          simp only [starAC, h1']
          rfl
      · by_cases h3 : i = 3
        · subst i
          have hs : R 3 = some ⟨1, renameStar (ρ 3).forward starC⟩ := by
            rw [← hρ]
            simp [renameRawConstellation, renameRawStar, Φ]
          have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
          have hp : r.index.val = 0 := by omega
          let s : IndexedRay R 3 :=
            { count := 1, star := renameStar (ρ 3).forward starC, found := hs, index := 0 }
          refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hp⟩)))), ?_⟩
          rw [IndexedRay.value_eq_of_position r s (by simpa [s] using hp)]
          rfl
        · have hn : R i = none := by
            rw [← hρ]
            simp [renameRawConstellation, Φ, h0, h1, h2, h3]
          have hf := r.found
          rw [hn] at hf
          cases hf

/-! ## Which rays can link -/

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays have opposite polarities of one colour at their heads.** -/
private theorem dual_heads {S : Bool → Nat → Prop} {p q : Bool} {k k' : Nat}
    {hk : σ.colourable k} {hk' : σ.colourable k'}
    {f : Fin (Head.arity (Head.colour p k hk : Head σ)) → Term σ}
    {g : Fin (Head.arity (Head.colour q k' hk' : Head σ)) → Term σ}
    (h : Dual S (.app (.colour p k hk) f) (.app (.colour q k' hk') g)) : p = !q ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOf hθ
  change some (Head.colour p k hk) = some (Head.colour (!q) k' hk') at hh
  injection hh with hh
  injection hh with hp hk
  exact ⟨hp, hk⟩

/-- The six kinds of link: `+a(X)` to `−a(Y)`, `+b(X)` to `−b(0)`, `+c(Y)` to
`−c(1)`, in either orientation. -/
def LinkKind (i a j b : Nat) : Prop :=
  (i = 0 ∧ a = 0 ∧ j = 2 ∧ b = 0) ∨ (i = 2 ∧ a = 0 ∧ j = 0 ∧ b = 0) ∨
  (i = 0 ∧ a = 1 ∧ j = 1 ∧ b = 0) ∨ (i = 1 ∧ a = 0 ∧ j = 0 ∧ b = 1) ∨
  (i = 2 ∧ a = 1 ∧ j = 3 ∧ b = 0) ∨ (i = 3 ∧ a = 0 ∧ j = 2 ∧ b = 1)

private theorem linkKind_symm {i a j b : Nat} (h : LinkKind i a j b) : LinkKind j b i a := by
  unfold LinkKind at h ⊢
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide

/-- Whatever the selection, only rays of these kinds can be dual. -/
private theorem link_kind_of_dual {S : Bool → Nat → Prop} {i a j b : Nat} (hl : RayKind i a)
    (hr : RayKind j b) (h : Dual S (baseRay i a) (baseRay j b)) : LinkKind i a j b := by
  unfold RayKind at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | (unfold LinkKind; decide)
    | exact absurd (dual_heads h) (by decide)

/-- Every link of every representative is of one of the six kinds. -/
private theorem link_kind {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S)
    (e : Fin ε.diagram.presentation.graph.edgeCount) :
    LinkKind (ε.diagram.presentation.map.edge e).source
      (ε.diagram.presentation.map.edge e).left.index.val
      (ε.diagram.presentation.map.edge e).target
      (ε.diagram.presentation.map.edge e).right.index.val := by
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  obtain ⟨hl, hlv⟩ := ray_cases hρ (ε.diagram.presentation.map.edge e).left
  obtain ⟨hr, hrv⟩ := ray_cases hρ (ε.diagram.presentation.map.edge e).right
  have hdual := (ε.diagram.presentation.map.edge e).dual
  rw [hlv, hrv, dual_rename_iff] at hdual
  exact link_kind_of_dual hl hr hdual

/-! ## The equation of a link -/

private theorem rename_zero (ρ : Nat → Nat) : Term.rename ρ zero = zero :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem rename_one (ρ : Nat → Nat) : Term.rename ρ one = one :=
  congrArg (Term.app (.plain 1)) (funext fun i => Fin.elim0 i)

private theorem opposite_zero : Term.opposite zero = zero :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem opposite_one : Term.opposite one = one :=
  congrArg (Term.app (.plain 1)) (funext fun i => Fin.elim0 i)

private theorem subst_zero (θ : Nat → Term σ) : Term.subst θ zero = zero :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem subst_one (θ : Nat → Term σ) : Term.subst θ one = one :=
  congrArg (Term.app (.plain 1)) (funext fun i => Fin.elim0 i)

/-- `0`, scoped. -/
def zeroS {ι : Type} : ScopedTerm σ ι := .app (.plain 0) Fin.elim0

/-- `1`, scoped. -/
def oneS {ι : Type} : ScopedTerm σ ι := .app (.plain 1) Fin.elim0

private theorem zeroS_ne_oneS {ι : Type} : (zeroS : ScopedTerm σ ι) ≠ oneS := by
  intro h
  injection h with hh
  injection hh with hf
  exact absurd hf (by decide)

private theorem scoped_zero {ι : Type} (η : ι → Nat → ScopedTerm σ ι) (v : ι) (ρ : Nat → Nat) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v (Term.underlying (Term.rename ρ zero))) = zeroS :=
  congrArg (ScopedTerm.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem scoped_one {ι : Type} (η : ι → Nat → ScopedTerm σ ι) (v : ι) (ρ : Nat → Nat) :
    ScopedTerm.subst η (ScopedTerm.fromTerm v (Term.underlying (Term.rename ρ one))) = oneS :=
  congrArg (ScopedTerm.app (.plain 1)) (funext fun i => Fin.elim0 i)

/-- The argument of the rays of star `i` at the vertex `v`, under `η`: the star's
variable for `[+a(X), +b(X)]` and `[−a(Y), +c(Y)]`, and the constant for the
others. -/
private def argVal {n : Nat} (η : Fin n → Nat → ScopedTerm σ (Fin n))
    (ρ : Nat → VariablePermutation) (v : Fin n) : Nat → ScopedTerm σ (Fin n)
  | 0 => η v ((ρ 0).forward 0)
  | 1 => ScopedTerm.subst η (ScopedTerm.fromTerm v (Term.underlying (Term.rename (ρ 1).forward zero)))
  | 2 => η v ((ρ 2).forward 0)
  | _ => ScopedTerm.subst η (ScopedTerm.fromTerm v (Term.underlying (Term.rename (ρ 3).forward one)))

/-- One argument of an equation between two unary heads. -/
private theorem component {ι : Type} {k : Nat}
    {f g : Fin (Head.arity (Head.plain k : Head σ)) → ScopedTerm σ ι}
    (h : ScopedTerm.app (Head.plain k : Head σ) f = ScopedTerm.app (Head.plain k : Head σ) g)
    (j : Fin (Head.arity (Head.plain k : Head σ))) : f j = g j :=
  congrFun (eq_of_heq (ScopedTerm.app.inj h).2) j

/-- **A link's equation equates the arguments of its two rays.** -/
private theorem link_arg {S : Bool → Nat → Prop} {ε : DiagramOver (quotientOfRaw Φ) S}
    {ρ : Nat → VariablePermutation} (hρ : renameRawConstellation ρ Φ = ε.raw)
    (η : Fin ε.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin ε.diagram.presentation.graph.vertexCount))
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hη : ScopedEquation.Satisfied η (ε.underlyingEquation e)) :
    argVal η ρ (ε.diagram.presentation.graph.source e) (ε.diagram.presentation.map.edge e).source =
      argVal η ρ (ε.diagram.presentation.graph.target e)
        (ε.diagram.presentation.map.edge e).target := by
  let d := ε.diagram.presentation.map.edge e
  let s := ε.diagram.presentation.graph.source e
  let t := ε.diagram.presentation.graph.target e
  have hlv := (ray_cases hρ d.left).2
  have hrv := (ray_cases hρ d.right).2
  have h : ScopedTerm.subst η (ScopedTerm.fromTerm s (Term.underlying d.left.value)) =
      ScopedTerm.subst η (ScopedTerm.fromTerm t (Term.underlying d.right.value)) := hη
  rw [hlv, hrv] at h
  have hk := link_kind ε e
  unfold LinkKind at hk
  rcases hk with ⟨hi, ha, hj, hb⟩ | ⟨hi, ha, hj, hb⟩ | ⟨hi, ha, hj, hb⟩ |
      ⟨hi, ha, hj, hb⟩ | ⟨hi, ha, hj, hb⟩ | ⟨hi, ha, hj, hb⟩
  all_goals
    change argVal η ρ s d.source = argVal η ρ t d.target
    rw [ha, hb] at h
    rw [hi, hj] at h ⊢
    exact component h ⟨0, by decide⟩

/-! ## The links of `Φ` -/

/-- `+a(X)`. -/
def rayAPos : IndexedRay Φ 0 := { count := 2, star := starAB, found := rfl, index := 0 }

/-- `+b(X)`. -/
def rayBPos : IndexedRay Φ 0 := { count := 2, star := starAB, found := rfl, index := 1 }

/-- `−b(0)`. -/
def rayBNeg : IndexedRay Φ 1 := { count := 1, star := starB, found := rfl, index := 0 }

/-- `−a(Y)`. -/
def rayANeg : IndexedRay Φ 2 := { count := 2, star := starAC, found := rfl, index := 0 }

/-- `+c(Y)`. -/
def rayCPos : IndexedRay Φ 2 := { count := 2, star := starAC, found := rfl, index := 1 }

/-- `−c(1)`. -/
def rayCNeg : IndexedRay Φ 3 := { count := 1, star := starC, found := rfl, index := 0 }

/-- The link `+a(X)`, `−a(Y)`, for a selection with `a`. -/
def aLink (S : Bool → Nat → Prop) (h : ∀ p, S p 2) : DependencyEdge Φ S where
  source := 0
  target := 2
  left := rayAPos
  right := rayANeg
  dual := ⟨Or.inl (h true), Or.inl (h false), fun _ => .var 0, rfl⟩

/-- The link `+b(X)`, `−b(0)`, for a selection with `b`. -/
def bLink (S : Bool → Nat → Prop) (h : ∀ p, S p 3) : DependencyEdge Φ S where
  source := 0
  target := 1
  left := rayBPos
  right := rayBNeg
  dual := by
    refine ⟨Or.inl (h true), Or.inl (h false), fun _ => zero, ?_⟩
    show colB true zero = colB true (Term.subst _ (Term.opposite (Term.rename _ zero)))
    rw [rename_zero, opposite_zero, subst_zero]

/-- The link `+c(Y)`, `−c(1)`, for a selection with `c`. -/
def cLink (S : Bool → Nat → Prop) (h : ∀ p, S p 4) : DependencyEdge Φ S where
  source := 2
  target := 3
  left := rayCPos
  right := rayCNeg
  dual := by
    refine ⟨Or.inl (h true), Or.inl (h false), fun _ => one, ?_⟩
    show colC true one = colC true (Term.subst _ (Term.opposite (Term.rename _ one)))
    rw [rename_one, opposite_one, subst_one]

/-! ## What saturation forces -/

/-- A link of `Φ`, carried to a representative's raw presentation. -/
private def linkOver {S : Bool → Nat → Prop} {R : RawConstellation σ}
    {ρ : Nat → VariablePermutation} (hρ : renameRawConstellation ρ Φ = R)
    (d : DependencyEdge Φ S) : DependencyEdge R S :=
  hρ ▸ d.rename Φ S ρ

private theorem linkOver_ends {S : Bool → Nat → Prop} {R : RawConstellation σ}
    {ρ : Nat → VariablePermutation} (hρ : renameRawConstellation ρ Φ = R)
    (d : DependencyEdge Φ S) :
    (linkOver hρ d).source = d.source ∧ (linkOver hρ d).target = d.target ∧
      (linkOver hρ d).left.index.val = d.left.index.val ∧
      (linkOver hρ d).right.index.val = d.right.index.val := by
  subst hρ
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A saturated representative uses every port that a link of `Φ` could use.** -/
private theorem port_used {S : Bool → Nat → Prop} {ε : DiagramOver (quotientOfRaw Φ) S}
    (hi : DiagramRayInjective ε)
    (hsat : RayInjectiveSaturated
      (⟨sourceDiagramOf ε, hi⟩ : RayInjectiveDiagram (quotientOfRaw Φ) S))
    (v : Fin ε.diagram.presentation.graph.vertexCount) (out : Bool) (d : DependencyEdge Φ S)
    (hd : cond out d.source d.target = ε.diagram.presentation.map.vertex v) :
    PortIncident ε ⟨v, cond out d.left.index.val d.right.index.val⟩ := by
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  obtain ⟨hs, ht, hl, hr⟩ := linkOver_ends hρ d
  refine Classical.byContradiction fun hfree =>
    not_rayInjectiveSaturated_of_linkable ε hi v out (linkOver hρ d) ?_ ?_ hsat
  · rw [hs, ht]
    exact hd
  · rw [hl, hr]
    exact hfree

/-- **The link at a used port** reaches a port of the matching kind, with the same
argument. -/
private theorem partner {S : Bool → Nat → Prop} {ε : DiagramOver (quotientOfRaw Φ) S}
    {ρ : Nat → VariablePermutation} (hρ : renameRawConstellation ρ Φ = ε.raw)
    (η : Fin ε.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin ε.diagram.presentation.graph.vertexCount))
    (hη : ∀ e, ScopedEquation.Satisfied η (ε.underlyingEquation e))
    {v : Fin ε.diagram.presentation.graph.vertexCount} {k : Nat}
    (hinc : PortIncident ε ⟨v, k⟩) :
    ∃ w b, LinkKind (ε.diagram.presentation.map.vertex v) k (ε.diagram.presentation.map.vertex w) b ∧
      argVal η ρ v (ε.diagram.presentation.map.vertex v) =
        argVal η ρ w (ε.diagram.presentation.map.vertex w) := by
  obtain ⟨e, he | he⟩ := hinc
  · have hv : ε.diagram.presentation.graph.source e = v := congrArg RayPort.vertex he
    have hk : (ε.diagram.presentation.map.edge e).left.index.val = k :=
      congrArg RayPort.position he
    have hs := ε.diagram.presentation.map.preservesSource e
    have ht := ε.diagram.presentation.map.preservesTarget e
    have hkind := link_kind ε e
    have harg := link_arg hρ η e (hη e)
    rw [hs, ht, hv] at harg
    generalize (ε.diagram.presentation.map.edge e).right.index.val = b at hkind
    rw [hk] at hkind
    rw [hs, ht, hv] at hkind
    exact ⟨_, _, hkind, harg⟩
  · have hv : ε.diagram.presentation.graph.target e = v := congrArg RayPort.vertex he
    have hk : (ε.diagram.presentation.map.edge e).right.index.val = k :=
      congrArg RayPort.position he
    have hs := ε.diagram.presentation.map.preservesSource e
    have ht := ε.diagram.presentation.map.preservesTarget e
    have hkind := link_kind ε e
    have harg := link_arg hρ η e (hη e)
    rw [hs, ht, hv] at harg
    generalize (ε.diagram.presentation.map.edge e).left.index.val = a at hkind
    rw [hk] at hkind
    rw [hs, ht, hv] at hkind
    exact ⟨_, _, linkKind_symm hkind, harg.symm⟩

/-- A representative has a star at the same indices as `Φ`. -/
private theorem occurs_iff {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S)
    (i : Nat) : Occurs ε.raw i ↔ Occurs Φ i := by
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  rw [← hρ]
  unfold Occurs renameRawConstellation
  cases Φ i <;> simp

/-- Every vertex carries one of the four stars. -/
private theorem label_cases {S : Bool → Nat → Prop} (ε : DiagramOver (quotientOfRaw Φ) S)
    (v : Fin ε.diagram.presentation.graph.vertexCount) :
    ε.diagram.presentation.map.vertex v = 0 ∨ ε.diagram.presentation.map.vertex v = 1 ∨
      ε.diagram.presentation.map.vertex v = 2 ∨ ε.diagram.presentation.map.vertex v = 3 := by
  have hocc := (occurs_iff ε _).mp (ε.diagram.presentation.map.vertexDefined v)
  by_cases h0 : ε.diagram.presentation.map.vertex v = 0
  · exact Or.inl h0
  · by_cases h1 : ε.diagram.presentation.map.vertex v = 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : ε.diagram.presentation.map.vertex v = 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : ε.diagram.presentation.map.vertex v = 3
        · exact Or.inr (Or.inr (Or.inr h3))
        · simp [Occurs, Φ, h0, h1, h2, h3] at hocc

/-! ## For all three colours, no saturated diagram is correct -/

private theorem SAB_a : ∀ p, SAB p 2 := fun _ => Or.inl rfl
private theorem SAB_b : ∀ p, SAB p 3 := fun _ => Or.inr (Or.inl rfl)
private theorem SAB_c : ∀ p, SAB p 4 := fun _ => Or.inr (Or.inr rfl)

/-- Every ray of `Φ` has a partner for the three colours, so a saturated
representative uses all of them. From a vertex on `[+a(X), +b(X)]`, the `b`-link
gives `X = 0`, the `a`-link `X = Y` for a vertex on `[−a(Y), +c(Y)]`, whose
`c`-link gives `Y = 1`: no solution. -/
private theorem no_saturated_correct {ε : DiagramOver (quotientOfRaw Φ) SAB}
    (hi : DiagramRayInjective ε)
    (hsat : RayInjectiveSaturated
      (⟨sourceDiagramOf ε, hi⟩ : RayInjectiveDiagram (quotientOfRaw Φ) SAB))
    (hc : ε.correct2022) : False := by
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  obtain ⟨η, hη⟩ := hc
  have from0 : ∀ u, ε.diagram.presentation.map.vertex u = 0 → False := by
    intro u hu
    have hb : PortIncident ε ⟨u, 1⟩ := port_used hi hsat u true (bLink SAB SAB_b) hu.symm
    obtain ⟨w₁, b₁, hk₁, harg₁⟩ := partner hρ η hη hb
    rw [hu] at hk₁ harg₁
    have hw₁ : ε.diagram.presentation.map.vertex w₁ = 1 := by unfold LinkKind at hk₁; omega
    rw [hw₁] at harg₁
    have ha : PortIncident ε ⟨u, 0⟩ := port_used hi hsat u true (aLink SAB SAB_a) hu.symm
    obtain ⟨w₂, b₂, hk₂, harg₂⟩ := partner hρ η hη ha
    rw [hu] at hk₂ harg₂
    have hw₂ : ε.diagram.presentation.map.vertex w₂ = 2 := by unfold LinkKind at hk₂; omega
    rw [hw₂] at harg₂
    have hc : PortIncident ε ⟨w₂, 1⟩ := port_used hi hsat w₂ true (cLink SAB SAB_c) hw₂.symm
    obtain ⟨w₃, b₃, hk₃, harg₃⟩ := partner hρ η hη hc
    rw [hw₂] at hk₃ harg₃
    have hw₃ : ε.diagram.presentation.map.vertex w₃ = 3 := by unfold LinkKind at hk₃; omega
    rw [hw₃] at harg₃
    have h1 : argVal η ρ w₁ 1 = zeroS := scoped_zero η w₁ _
    have h3 : argVal η ρ w₃ 3 = oneS := scoped_one η w₃ _
    exact zeroS_ne_oneS (h1.symm.trans (harg₁.symm.trans (harg₂.trans (harg₃.trans h3))))
  obtain ⟨hpos, -⟩ := ε.diagram.connected
  let v₀ : Fin ε.diagram.presentation.graph.vertexCount := ⟨0, hpos⟩
  rcases label_cases ε v₀ with h | h | h | h
  · exact from0 v₀ h
  · have hb : PortIncident ε ⟨v₀, 0⟩ := port_used hi hsat v₀ false (bLink SAB SAB_b) h.symm
    obtain ⟨w, b, hk, -⟩ := partner hρ η hη hb
    rw [h] at hk
    exact from0 w (by unfold LinkKind at hk; omega)
  · have ha : PortIncident ε ⟨v₀, 0⟩ := port_used hi hsat v₀ false (aLink SAB SAB_a) h.symm
    obtain ⟨w, b, hk, -⟩ := partner hρ η hη ha
    rw [h] at hk
    exact from0 w (by unfold LinkKind at hk; omega)
  · have hc : PortIncident ε ⟨v₀, 0⟩ := port_used hi hsat v₀ false (cLink SAB SAB_c) h.symm
    obtain ⟨w, b, hk, -⟩ := partner hρ η hη hc
    rw [h] at hk
    have hw : ε.diagram.presentation.map.vertex w = 2 := by unfold LinkKind at hk; omega
    have ha : PortIncident ε ⟨w, 0⟩ := port_used hi hsat w false (aLink SAB SAB_a) hw.symm
    obtain ⟨u, b', hk', -⟩ := partner hρ η hη ha
    rw [hw] at hk'
    exact from0 u (by unfold LinkKind at hk'; omega)

/-- **For the three colours, no class is saturated and correct.** -/
theorem no_class (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SAB) : False := by
  obtain ⟨⟨x, hx⟩, hsat, hc⟩ := d
  revert hx hsat hc
  refine Quotient.inductionOn x ?_
  intro ε hx hsat hc
  exact no_saturated_correct hx hsat hc

/-- **So `Ex_{A∪B}(Φ)` has no occurrence.** -/
theorem executionAB_empty (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (o : (rayInjectiveExecutionRaw hMGU Φ SAB).Occurrence) : False :=
  no_class ((rayInjectiveExecutionRaw_occurrences hMGU).forward o)

/-! ## For `b` and `c`, the class of `[+a(X), +b(X)]` linked to `[−b(0)]` -/

private theorem SB_b : ∀ p, SB p 3 := fun _ => Or.inl rfl
private theorem SB_c : ∀ p, SB p 4 := fun _ => Or.inr rfl

private theorem fin_one_eq_zero (e : Fin 1) : e = 0 :=
  Fin.ext (by show e.val = 0; have := e.isLt; omega)

private theorem fin_two_cases (w : Fin 2) : w = 0 ∨ w = 1 := by
  have hw := w.isLt
  by_cases hz : w.val = 0
  · exact Or.inl (Fin.ext hz)
  · exact Or.inr (Fin.ext (by show w.val = 1; omega))

/-- One edge, from vertex `0` to vertex `1`. -/
def pairGraph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 1

private theorem pairGraph_connected : pairGraph.Connected := by
  constructor
  · decide
  · intro u v
    rcases fin_two_cases u with hu | hu <;> rcases fin_two_cases v with hv | hv
    all_goals subst u; subst v
    · exact .refl _
    · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _

/-- `[+a(X), +b(X)]` and `[−b(0)]`, linked by `b`. -/
def pairPresented : PresentedDiagram Φ SB where
  presentation :=
    { graph := pairGraph
      map :=
        { vertex := fun v => v.val
          vertexDefined := fun v => by
            rcases fin_two_cases v with hv | hv <;> subst v <;> rfl
          edge := fun _ => bLink SB SB_b
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := pairGraph_connected
  rayLinksSimple := by
    constructor
    · intro e
      have he : e = (0 : Fin 1) := fin_one_eq_zero e
      subst e
      decide
    · intro e f h
      exact False.elim (h (Fin.ext (by
        have he := e.isLt
        have hf := f.isLt
        change e.val < 1 at he
        change f.val < 1 at hf
        omega)))

/-- The pair, as a diagram. -/
def pairDiagram : DiagramOver (quotientOfRaw Φ) SB :=
  presentedDiagramOver pairPresented

theorem pair_rayInjective : DiagramRayInjective pairDiagram := by
  intro p e f _ _
  apply Fin.ext
  have he := e.isLt
  have hf := f.isLt
  change e.val < 1 at he
  change f.val < 1 at hf
  omega

/-- **The pair is correct**: `X₀ ↦ 0` solves `b(X₀) = b(0)`. -/
theorem pair_correct : pairDiagram.correct2022 := by
  refine ⟨fun v x => if v.val = 0 ∧ x = 0 then zeroS else .var v x, fun e => ?_⟩
  have he : e = (0 : Fin 1) := fin_one_eq_zero e
  subst he
  exact congrArg (ScopedTerm.app (.plain 3)) (funext fun _ =>
    congrArg (ScopedTerm.app (.plain 0)) (funext fun i => Fin.elim0 i))

/-- Its only free port is `+a(X)`. -/
private theorem pair_freePort (p : RayPort pairDiagram.diagram.presentation.graph)
    (hp : FreePort pairDiagram p) : p.vertex.val = 0 ∧ p.position = 0 := by
  obtain ⟨v, k⟩ := p
  obtain ⟨hav, hinc⟩ := hp
  have hlt := (pairDiagram.portAvailable_iff ⟨v, k⟩).mp hav
  rcases fin_two_cases v with hv | hv <;> subst hv
  · change k < 2 at hlt
    by_cases hk : k = 1
    · subst hk
      exact absurd ⟨⟨0, by decide⟩, Or.inl rfl⟩ hinc
    · exact ⟨rfl, by change k = 0; omega⟩
  · change k < 1 at hlt
    have hk : k = 0 := by omega
    subst hk
    exact absurd ⟨⟨0, by decide⟩, Or.inr rfl⟩ hinc

/-- `+a(X)` has a selected colour only if `a` is selected. -/
private theorem a_selected {S : Bool → Nat → Prop} {i a : Nat} (hi : i = 0) (ha : a = 0)
    (h : HasSelectedColour S (baseRay i a)) : S true 2 := by
  subst hi
  subst ha
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact h.elim

/-- In an extension for `b` and `c`, an edge from an embedded vertex is embedded:
a new one would use the free `+a(X)`, which has neither colour. -/
private theorem pair_lift_left (ε : DiagramOver (quotientOfRaw Φ) SB)
    (f : DiagramEmbedding pairDiagram ε) (hi : DiagramRayInjective ε)
    (v : Fin pairDiagram.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hsrc : ε.diagram.presentation.graph.source e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  refine Classical.byContradiction fun hnew => ?_
  have hp := new_left_edge_forces_free_port f hi v e hsrc (fun t h => hnew ⟨t, h⟩)
  obtain ⟨hv, hpos⟩ := pair_freePort _ hp
  have hlabel : (ε.diagram.presentation.map.edge e).source = 0 := by
    rw [ε.diagram.presentation.map.preservesSource e, hsrc, ← f.starLabel v]
    exact hv
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  have hcol := (ε.diagram.presentation.map.edge e).dual.1
  rw [(ray_cases hρ (ε.diagram.presentation.map.edge e).left).2, hasSelectedColour_rename] at hcol
  have h2 := a_selected hlabel hpos hcol
  change 2 = 3 ∨ 2 = 4 at h2
  omega

/-- The same for an edge to an embedded vertex. -/
private theorem pair_lift_right (ε : DiagramOver (quotientOfRaw Φ) SB)
    (f : DiagramEmbedding pairDiagram ε) (hi : DiagramRayInjective ε)
    (v : Fin pairDiagram.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hdst : ε.diagram.presentation.graph.target e = f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  refine Classical.byContradiction fun hnew => ?_
  have hp := new_right_edge_forces_free_port f hi v e hdst (fun t h => hnew ⟨t, h⟩)
  obtain ⟨hv, hpos⟩ := pair_freePort _ hp
  have hlabel : (ε.diagram.presentation.map.edge e).target = 0 := by
    rw [ε.diagram.presentation.map.preservesTarget e, hdst, ← f.starLabel v]
    exact hv
  obtain ⟨ρ, hρ⟩ := raw_renaming ε
  have hcol := (ε.diagram.presentation.map.edge e).dual.2.1
  rw [(ray_cases hρ (ε.diagram.presentation.map.edge e).right).2, hasSelectedColour_rename] at hcol
  have h2 := a_selected hlabel hpos hcol
  change 2 = 3 ∨ 2 = 4 at h2
  omega

/-- **The pair is saturated for `b` and `c`**: its only free ray, `+a(X)`, has
neither colour. -/
theorem pair_saturated :
    RayInjectiveSaturated
      (⟨sourceDiagramOf pairDiagram, pair_rayInjective⟩ : RayInjectiveDiagram (quotientOfRaw Φ) SB) := by
  intro e hext
  have hextCopy := hext
  obtain ⟨_, ε, _, he, _⟩ := hext
  obtain ⟨f⟩ := sourceExtension_all_presentations hextCopy pairDiagram ε rfl he
  have hi : DiagramRayInjective ε := by
    have h : (sourceDiagramOf ε).rayInjective := by
      rw [he]
      exact e.property
    exact h
  obtain ⟨iso⟩ := incidence_complete_embedding_is_iso f (pair_lift_left ε f hi)
    (pair_lift_right ε f hi)
  change SourceExtension e.val (sourceDiagramOf pairDiagram)
  rw [← he, ← sourceDiagram_eq_of_iso iso]
  exact sourceExtension_refl _

/-- **The class of `[+a(X), +b(X)]` linked to `[−b(0)]`**, for `b` and `c`. -/
def pairClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) SB :=
  ⟨⟨sourceDiagramOf pairDiagram, pair_rayInjective⟩, pair_saturated, pair_correct⟩

/-! ## The rays of `Ex_B(Φ)` -/

private theorem zero_ne_one : zero ≠ one := by
  intro h
  injection h with hh
  injection hh with hf
  exact absurd hf (by decide)

private theorem toSource_zeroS {ι : Type} (c : ScopeCode ι) :
    (zeroS : ScopedTerm σ ι).toSource c = zero :=
  congrArg (Term.app (.plain 0)) (funext fun i => Fin.elim0 i)

private theorem toSource_oneS {ι : Type} (c : ScopeCode ι) :
    (oneS : ScopedTerm σ ι).toSource c = one :=
  congrArg (Term.app (.plain 1)) (funext fun i => Fin.elim0 i)

/-- A renaming that fixes `g` and sends `t` to `g` leaves `t` as `g`. -/
private theorem eq_of_rename_eq {ρ : VariablePermutation} {t g : Term σ}
    (hg : Term.rename ρ.backward g = g) (h : Term.rename ρ.forward t = g) : t = g := by
  have h' := congrArg (Term.rename ρ.backward) h
  rw [Term.rename_comp, show ρ.backward ∘ ρ.forward = id from funext ρ.leftInv, Term.rename_id,
    hg] at h'
  exact h'

/-- **Every ray of `Ex_B(Φ)` is `+a(0)` or `−a(1)`.** A free ray of a class
saturated for `b` and `c` is `+a(X)`, whose star's `+b(X)` is then linked to
`−b(0)`, or `−a(Y)`, whose star's `+c(Y)` is linked to `−c(1)`; the principal
solution sends `X` to `0` and `Y` to `1`. -/
theorem executionB_ray (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {j : Nat} (r : IndexedRay (rayInjectiveExecutionRaw hMGU Φ SB) j) :
    r.value = colA true zero ∨ r.value = colA false one := by
  let o : (rayInjectiveExecutionRaw hMGU Φ SB).Occurrence := ⟨j, by rw [r.found]; rfl⟩
  let d := (rayInjectiveExecutionRaw_occurrences hMGU).forward o
  have hstar : (rayInjectiveExecutionRaw hMGU Φ SB).starAt o = ⟨r.count, r.star⟩ :=
    Option.get_of_eq_some _ r.found
  have hq : (Quotient.mk _ (⟨r.count, r.star⟩ : RawStar σ) : UnorderedAlphaStar σ) =
      (d.chosenPresentation hMGU).outputStar := by
    rw [← hstar]
    exact rayInjectiveExecutionRaw_starAt hMGU o
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact hq
  let P := d.chosenPresentation hMGU
  let p := P.diagram.freePortOrder.forward (π.forward r.index)
  let r' := Classical.choose (P.diagram.rawRayAtAvailablePort p.val p.property.1)
  have hr' : r'.index.val = p.val.position :=
    Classical.choose_spec (P.diagram.rawRayAtAvailablePort p.val p.property.1)
  let θ := P.solution.substitution
  have hout : Term.rename ρ.forward r.value =
      Term.subst (fun x => (θ p.val.vertex x).toSource (ScopeCode.forFin _)) r'.value :=
    (hρ r.index).trans (SourceDualDescent.toSource_subst_fromTerm _ _ _ _)
  have hi : DiagramRayInjective P.diagram := by
    have h := d.val.property
    rw [← P.represents] at h
    exact h
  have hsat : RayInjectiveSaturated
      (⟨sourceDiagramOf P.diagram, hi⟩ : RayInjectiveDiagram (quotientOfRaw Φ) SB) := by
    have h := d.property.1
    rwa [show d.val = ⟨sourceDiagramOf P.diagram, hi⟩ from Subtype.ext P.represents.symm] at h
  obtain ⟨ρ', hρ'⟩ := raw_renaming P.diagram
  obtain ⟨hkind, hval⟩ := ray_cases hρ' r'
  rw [hval] at hout
  let v := p.val.vertex
  have hfree : ¬ PortIncident P.diagram ⟨v, r'.index.val⟩ := by
    rw [hr']
    exact p.property.2
  unfold RayKind at hkind
  rcases hkind with ⟨hl, hk⟩ | ⟨hl, hk⟩ | ⟨hl, hk⟩ | ⟨hl, hk⟩ | ⟨hl, hk⟩ | ⟨hl, hk⟩
  · -- `+a(X)`: its `+b(X)` is linked to `−b(0)`, so `X` is `0`.
    left
    have hb : PortIncident P.diagram ⟨v, 1⟩ := port_used hi hsat v true (bLink SB SB_b) hl.symm
    obtain ⟨w, b, hkw, harg⟩ := partner hρ' θ P.solution.solves hb
    rw [hl] at hkw harg
    have hw : P.diagram.diagram.presentation.map.vertex w = 1 := by unfold LinkKind at hkw; omega
    rw [hw] at harg
    have hX : θ v ((ρ' 0).forward 0) = zeroS := harg.trans (scoped_zero θ w _)
    rw [hk] at hout
    rw [hl] at hout
    change Term.rename ρ.forward r.value =
      colA true ((θ v ((ρ' 0).forward 0)).toSource (ScopeCode.forFin _)) at hout
    rw [hX, toSource_zeroS] at hout
    exact eq_of_rename_eq (by show colA true (Term.rename _ zero) = _; rw [rename_zero]) hout
  · exact absurd (by rw [hk]; exact port_used hi hsat v true (bLink SB SB_b) hl.symm) hfree
  · exact absurd (by rw [hk]; exact port_used hi hsat v false (bLink SB SB_b) hl.symm) hfree
  · -- `−a(Y)`: its `+c(Y)` is linked to `−c(1)`, so `Y` is `1`.
    right
    have hc : PortIncident P.diagram ⟨v, 1⟩ := port_used hi hsat v true (cLink SB SB_c) hl.symm
    obtain ⟨w, b, hkw, harg⟩ := partner hρ' θ P.solution.solves hc
    rw [hl] at hkw harg
    have hw : P.diagram.diagram.presentation.map.vertex w = 3 := by unfold LinkKind at hkw; omega
    rw [hw] at harg
    have hY : θ v ((ρ' 2).forward 0) = oneS := harg.trans (scoped_one θ w _)
    rw [hk] at hout
    rw [hl] at hout
    change Term.rename ρ.forward r.value =
      colA false ((θ v ((ρ' 2).forward 0)).toSource (ScopeCode.forFin _)) at hout
    rw [hY, toSource_oneS] at hout
    exact eq_of_rename_eq (by show colA false (Term.rename _ one) = _; rw [rename_one]) hout
  · exact absurd (by rw [hk]; exact port_used hi hsat v true (cLink SB SB_c) hl.symm) hfree
  · exact absurd (by rw [hk]; exact port_used hi hsat v false (cLink SB SB_c) hl.symm) hfree

/-- `+a(0)` and `−a(1)` are dual to nothing among themselves, whatever the
selection: equal polarities face each other, or `0` faces `1`. -/
private theorem not_dual_ground {S : Bool → Nat → Prop} {r s : Term σ}
    (hr : r = colA true zero ∨ r = colA false one) (hs : s = colA true zero ∨ s = colA false one) :
    ¬ Dual S r s := by
  intro h
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · exact absurd (dual_heads h).1 (by decide)
  · obtain ⟨-, -, θ, hθ⟩ := h
    have h0 := congrFun (eq_of_heq (Term.app.inj hθ).2) ⟨0, by decide⟩
    change Term.subst θ (Term.rename _ zero) = Term.subst θ (Term.opposite (Term.rename _ one)) at h0
    rw [rename_zero, subst_zero, rename_one, opposite_one, subst_one] at h0
    exact zero_ne_one h0
  · obtain ⟨-, -, θ, hθ⟩ := h
    have h0 := congrFun (eq_of_heq (Term.app.inj hθ).2) ⟨0, by decide⟩
    change Term.subst θ (Term.rename _ one) = Term.subst θ (Term.opposite (Term.rename _ zero)) at h0
    rw [rename_one, subst_one, rename_zero, opposite_zero, subst_zero] at h0
    exact zero_ne_one h0.symm
  · exact absurd (dual_heads h).1 (by decide)

/-- **So `Ex_B(Φ)` has no link, whatever the selection**: its rays are `+a(0)` and
`−a(1)`, which do not unify. -/
theorem executionB_no_link (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (S : Bool → Nat → Prop) (e : DependencyEdge (rayInjectiveExecutionRaw hMGU Φ SB) S) : False :=
  not_dual_ground (executionB_ray hMGU e.left) (executionB_ray hMGU e.right) e.dual

/-! ## Pre-execution and confluence fail -/

/-- The occurrence of `Ex_B(Φ)` for the class of `[+a(X), +b(X)]` linked to
`[−b(0)]`: its star presents `[+a(0)]`. -/
noncomputable def pairOccurrence
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    (rayInjectiveExecutionRaw hMGU Φ SB).Occurrence :=
  (rayInjectiveExecutionRaw_occurrences hMGU).backward pairClass

/-- **After `Ex_B`, executing for any colours leaves an occurrence**: `Ex_B(Φ)`
has no link, so its star at `pairOccurrence` is a class on its own
(`RayInjectiveCorrectSaturatedDiagram.single`, #179). -/
theorem execution_after_B_nonempty
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (S : Bool → Nat → Prop) :
    Nonempty (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) S).Occurrence :=
  ⟨(rayInjectiveExecutionRaw_occurrences hMGU).backward
    (RayInjectiveCorrectSaturatedDiagram.single (executionB_no_link hMGU S) (pairOccurrence hMGU))⟩

/-- An equivalence of presentations would carry that occurrence to one of
`Ex_{A∪B}(Φ)`, which has none. -/
private theorem not_equivalent (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (S : Bool → Nat → Prop) :
    ¬ RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) S)
      (rayInjectiveExecutionRaw hMGU Φ SAB) := by
  rintro ⟨e⟩
  obtain ⟨o⟩ := execution_after_B_nonempty hMGU S
  exact executionAB_empty hMGU (e.occurrence.forward o)

/-- **ES2022 Lemma 3.17 with `Φ′ = ∅` fails**: `Ex_{A∪B}(Ex_B(Φ))` is not
`Ex_{A∪B}(Φ)`, even up to presentation. -/
theorem lemma3_17_fails (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    ¬ RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SAB)
      (rayInjectiveExecutionRaw hMGU Φ SAB) :=
  not_equivalent hMGU SAB

/-- **ES2022 Thm 3.18 fails**: `Ex_A(Ex_B(Φ))` is not `Ex_{A∪B}(Φ)`, even up to
presentation. -/
theorem theorem3_18_fails (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    ¬ RawConstellation.PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SA)
      (rayInjectiveExecutionRaw hMGU Φ SAB) :=
  not_equivalent hMGU SA

/-! ## The hypotheses of the repair -/

private theorem rename_identity :
    renameRawConstellation (fun _ => VariablePermutation.identity) Φ = Φ := by
  funext i
  unfold renameRawConstellation
  cases Φ i with
  | none => rfl
  | some s =>
      change some ⟨s.1, renameStar id s.2⟩ = some s
      congr 1
      exact Sigma.ext rfl (heq_of_eq (funext fun k => Term.rename_id (s.2 k)))

private theorem plain_zero : PlainTerm zero :=
  PlainTerm.app (σ := σ) 0 Fin.elim0 fun i => (i : Fin 0).elim0

private theorem plain_one : PlainTerm one :=
  PlainTerm.app (σ := σ) 1 Fin.elim0 fun i => (i : Fin 0).elim0

private theorem baseRay_objective {i k : Nat} (h : RayKind i k) : ObjectiveRay (baseRay i k) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨true, 2, Or.inl rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨true, 3, Or.inr (Or.inl rfl), fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨false, 3, Or.inr (Or.inl rfl), fun _ => zero, rfl, fun _ => plain_zero⟩
  · exact .inr ⟨false, 2, Or.inl rfl, fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨true, 4, Or.inr (Or.inr rfl), fun _ => .var 0, rfl, fun _ => .var 0⟩
  · exact .inr ⟨false, 4, Or.inr (Or.inr rfl), fun _ => one, rfl, fun _ => plain_one⟩

/-- **The example is in the fragment**: every ray is a colour applied to an
uncoloured argument. -/
theorem objective : Φ.Objective := by
  intro i r
  obtain ⟨hk, hv⟩ := ray_cases rename_identity r
  rw [hv]
  exact (baseRay_objective hk).rename _

/-- **It is not separated** (H1 fails): `X` occurs in `+a(X)` and in `+b(X)`, two
rays of one star, with colours in `A` and in `B`. -/
theorem not_separated : ¬ Φ.Separated SA SB :=
  fun h => h rayAPos rayBPos 0 (Or.inl rfl) (Or.inl (Or.inl rfl)) ⟨⟨0, by decide⟩, rfl⟩
    ⟨⟨0, by decide⟩, rfl⟩

/-- `[+a(X), +b(Y)]`. -/
def starSep : Star σ 2 := fun j => if j.val = 0 then colA true (.var 0) else colB true (.var 1)

/-- `[+a(X), +b(Y)] + [−b(0)]`: the example with `+b(Y)` for `+b(X)`. -/
def Φsep : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starSep⟩ else if i = 1 then some ⟨1, starB⟩ else none

private theorem sep_ray {i : Nat} (r : IndexedRay Φsep i) :
    (i = 0 ∧ r.value = colA true (.var 0)) ∨ (i = 0 ∧ r.value = colB true (.var 1)) ∨
      (i = 1 ∧ r.value = colB false zero) := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φsep 0 = some ⟨2, starSep⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay Φsep 0 := { count := 2, star := starSep, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · refine .inl ⟨rfl, ?_⟩
      change starSep ⟨r.index.val, hb⟩ = _
      simp only [starSep, hz]
      rfl
    · refine .inr (.inl ⟨rfl, ?_⟩)
      change starSep ⟨r.index.val, hb⟩ = _
      simp only [starSep, hz]
      rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : Φsep 1 = some ⟨1, starB⟩ := rfl
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      let s : IndexedRay Φsep 1 := { count := 1, star := starB, found := hs, index := 0 }
      refine .inr (.inr ⟨rfl, ?_⟩)
      rw [IndexedRay.value_eq_of_position r s (by simp [s]; omega)]
      rfl
    · have hn : Φsep i = none := by simp [Φsep, h0, h1]
      have hf := r.found
      rw [hn] at hf
      cases hf

/-- **With `+b(Y)`, it is separated** (H1 holds): the only ray with a colour in `A`
is `+a(X)`, and the only ones with a colour in `B` are `+b(Y)` and `−b(0)`. -/
theorem separated : Φsep.Separated SA SB := by
  intro i r s x hA hB hr hs
  rcases sep_ray r with ⟨rfl, hrv⟩ | ⟨rfl, hrv⟩ | ⟨rfl, hrv⟩
  · rw [hrv] at hr
    obtain ⟨_, hx⟩ := hr
    change 0 = x at hx
    subst hx
    rcases sep_ray s with ⟨-, hsv⟩ | ⟨-, hsv⟩ | ⟨h, -⟩
    · rw [hsv] at hB
      rcases hB with hb | ⟨_, hb⟩
      · change (2 = 3 ∨ 2 = 4) at hb
        omega
      · exact hb
    · rw [hsv] at hs
      obtain ⟨_, hx⟩ := hs
      change 1 = 0 at hx
      omega
    · omega
  · rw [hrv] at hA
    rcases hA with ha | ⟨_, ha⟩
    · change 3 = 2 at ha
      omega
    · exact ha
  · rw [hrv] at hA
    rcases hA with ha | ⟨_, ha⟩
    · change 3 = 2 at ha
      omega
    · obtain ⟨i, _⟩ := ha
      exact Fin.elim0 i

/-! ## The two `B`-pairs, glued -/

/-- `[−a(Y), +c(Y)]` and `[−c(1)]`, linked by `c`. -/
def cPairPresented : PresentedDiagram Φ SB where
  presentation :=
    { graph := pairGraph
      map :=
        { vertex := fun v => v.val + 2
          vertexDefined := fun v => by
            rcases fin_two_cases v with hv | hv <;> subst v <;> rfl
          edge := fun _ => cLink SB SB_c
          preservesSource := fun _ => rfl
          preservesTarget := fun _ => rfl } }
  connected := pairGraph_connected
  rayLinksSimple := by
    constructor
    · intro e
      have he : e = (0 : Fin 1) := fin_one_eq_zero e
      subst e
      decide
    · intro e f h
      exact False.elim (h (Fin.ext (by
        have he := e.isLt
        have hf := f.isLt
        change e.val < 1 at he
        change f.val < 1 at hf
        omega)))

/-- The two `B`-pairs. -/
def pathPart : Fin 2 → PresentedDiagram Φ SB
  | ⟨0, _⟩ => pairPresented
  | _ => cPairPresented

/-- **The two `B`-pairs, glued by the `a`-link** from `[+a(X), +b(X)]` to
`[−a(Y), +c(Y)]`: the four-vertex path
`[−b(0)] — [+a(X), +b(X)] — [−a(Y), +c(Y)] — [−c(1)]` over `A ∪ B`
(`DiagramGluing`). Its equations ask for `X = 0`, `X = Y` and `Y = 1`, which have
no solution; that is not formalised for this glued diagram, but `no_class` proves
that no saturated diagram for `A ∪ B` is correct. -/
def pathGluing : Gluing Φ SB SAB where
  mono := fun _ _ h => Or.inr h
  parts := 2
  part := pathPart
  links := 1
  linkSource := fun _ => 0
  linkTarget := fun _ => 1
  sourceVertex := fun _ => ⟨0, by decide⟩
  targetVertex := fun _ => ⟨0, by decide⟩
  link := fun _ => aLink SAB SAB_a
  link_source := fun _ => rfl
  link_target := fun _ => rfl
  skeleton_connected := pairGraph_connected
  ends_free := by
    intro j b
    have hj : j = 0 := fin_one_eq_zero j
    subst hj
    rintro ⟨⟨fv, hfv⟩, hf⟩
    cases b
    all_goals
      have hfv' : fv = 0 := by
        change fv < 1 at hfv
        omega
      subst hfv'
      rcases hf with hf | hf
    · have h := congrArg RayPort.position hf
      change (1 : Nat) = 0 at h
      exact absurd h (by decide)
    · have h := congrArg (fun p => p.vertex.val) hf
      change (1 : Nat) = 0 at h
      exact absurd h (by decide)
    · have h := congrArg RayPort.position hf
      change (1 : Nat) = 0 at h
      exact absurd h (by decide)
    · have h := congrArg (fun p => p.vertex.val) hf
      change (1 : Nat) = 0 at h
      exact absurd h (by decide)
  ends_distinct := by
    intro j b j' b' h
    have hj : j = 0 := fin_one_eq_zero j
    have hj' : j' = 0 := fin_one_eq_zero j'
    subst hj hj'
    refine ⟨rfl, ?_⟩
    cases b <;> cases b' <;> first | rfl | (revert h; decide)

/-- It has the four stars of `Φ`, and three edges. -/
theorem path_counts : pathGluing.graph.vertexCount = 4 ∧ pathGluing.graph.edgeCount = 3 :=
  ⟨rfl, rfl⟩

/-- Its vertices carry the four stars, `[+a(X), +b(X)]` and `[−b(0)]` from the first
pair and `[−a(Y), +c(Y)]` and `[−c(1)]` from the second. -/
theorem path_labels :
    pathGluing.homomorphism.vertex (pathGluing.embed ⟨0, by decide⟩ ⟨0, by decide⟩) = 0 ∧
    pathGluing.homomorphism.vertex (pathGluing.embed ⟨0, by decide⟩ ⟨1, by decide⟩) = 1 ∧
    pathGluing.homomorphism.vertex (pathGluing.embed ⟨1, by decide⟩ ⟨0, by decide⟩) = 2 ∧
    pathGluing.homomorphism.vertex (pathGluing.embed ⟨1, by decide⟩ ⟨1, by decide⟩) = 3 :=
  ⟨pathGluing.label_embed _ _, pathGluing.label_embed _ _, pathGluing.label_embed _ _,
    pathGluing.label_embed _ _⟩

/-- The `a`-link joins the `+a(X)` of the first pair's first vertex to the `−a(Y)`
of the second pair's first vertex. -/
theorem path_link_ports :
    pathGluing.presentation.leftPort (pathGluing.linkEdge ⟨0, by decide⟩) =
        ⟨pathGluing.embed ⟨0, by decide⟩ ⟨0, by decide⟩, 0⟩ ∧
      pathGluing.presentation.rightPort (pathGluing.linkEdge ⟨0, by decide⟩) =
        ⟨pathGluing.embed ⟨1, by decide⟩ ⟨0, by decide⟩, 0⟩ := by
  constructor
  · show (⟨pathGluing.graph.source (pathGluing.linkEdge ⟨0, by decide⟩),
      (pathGluing.homomorphism.edge (pathGluing.linkEdge ⟨0, by decide⟩)).left.index.val⟩ : RayPort _) = _
    rw [pathGluing.source_linkEdge, pathGluing.edge_linkEdge]
    rfl
  · show (⟨pathGluing.graph.target (pathGluing.linkEdge ⟨0, by decide⟩),
      (pathGluing.homomorphism.edge (pathGluing.linkEdge ⟨0, by decide⟩)).right.index.val⟩ : RayPort _) = _
    rw [pathGluing.target_linkEdge, pathGluing.edge_linkEdge]
    rfl

/-- **It is ray-injective**, as both pairs are. -/
theorem path_rayInjective : DiagramRayInjective (pathGluing.diagramOver rfl) := by
  apply pathGluing.rayInjective
  intro i p e f _ _
  apply Fin.ext
  have he := e.isLt
  have hf := f.isLt
  have hcount : (pathGluing.part i).presentation.graph.edgeCount = 1 := by
    rcases fin_two_cases i with rfl | rfl <;> rfl
  change e.val < (pathGluing.part i).presentation.graph.edgeCount at he
  change f.val < (pathGluing.part i).presentation.graph.edgeCount at hf
  omega

/-! ## Decomposing the path -/

/-- The `a`-link is not a link for `B`: `+a(X)` has no colour in `B`. -/
theorem aLink_not_dual_SB : ¬ Dual SB (aLink SAB SAB_a).left.value (aLink SAB SAB_a).right.value := by
  rintro ⟨h, -, -⟩
  change HasSelectedColour SB (colA true (.var 0)) at h
  rcases h with h | ⟨_, h⟩
  · change (2 : Nat) = 3 ∨ (2 : Nat) = 4 at h
    omega
  · exact h

/-- **The path decomposes for `B` into the two `B`-pairs, joined by the
`a`-link**: its decomposition has two parts and one link
(`Gluing.partCorrespondence`, `Gluing.linkCorrespondence`), and each part is its
pair, up to isomorphism (`Gluing.partIsomorphism`). -/
theorem path_decomposition :
    Nonempty (IndexBijection (Fin 2) (Fin ((pathGluing.diagramOver rfl).partCount SB))) ∧
      Nonempty (IndexBijection (Fin 1) (Fin ((pathGluing.diagramOver rfl).links SB).length)) :=
  ⟨⟨pathGluing.partCorrespondence rfl fun _ => aLink_not_dual_SB⟩,
    ⟨pathGluing.linkCorrespondence rfl fun _ => aLink_not_dual_SB⟩⟩

end TranscendentalSyntax.SourceStellar.PreExecutionCounterexample
