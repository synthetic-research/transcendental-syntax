import TranscendentalSyntax.Behaviours

/-!
# Orthogonality with roots, on presentations

ES2022 Def 5.1 and thesis §69.4's third relation, `Φ₁ ⊥^R Φ₂` when the execution of
`Φ₁ ⊎ Φ₂` is `{Roots(Φ₁ ⊎ Φ₂)}`, `Roots` being "the star of uncoloured rays". #204 states it
as printed (`OrthogonalRoots`, `OrthogonalRootsClasses`), and shows that `Roots` depends on
the presentation: rays of different stars that use one variable name share it
(`OrthogonalityExamples.roots_depends_on_presentation`, `Calibration`). #135 decided, in
comment 6361655605, to keep `⊥^R` so. "As printed" fixes the formula, not the domain. The
literal `Roots` formula is deliberately read over raw presentations. So `⊥^R` is a relation
on presentations, and it does not descend to the α-quotiented constellations
(`quotientOfRaw`) that the execution works with elsewhere: `RootsOrthogonalityExamples`
gives two raw constellations with one quotient that `⊥^R` separates. Every later use of
`⊥^R` (behaviours as types, tensors, adequacy, Lemma 5.12) therefore needs an explicit
presentation policy. #218's behaviours are sets of raw constellations, so they can carry
it.

The alternatives were to restrict the presentations or to carry each star's variable
scope with the input. Against carrying the scope: in thesis Figure 70.1, keeping each
star's variables apart would give the roots `[3(X), 6(Y)]`, where the execution gives
`[3(X), 6(X)]`, so `⊥^R` would fail on the thesis's own example. That is a hand analysis
and a design judgement, not a consequence the sources state. This module completes `⊥^R`
on the reading chosen.

- **Permuted lists** (`List.Perm.exists_indexBijection`): a permutation of a list is a
  bijection of its positions carrying each entry to an equal one. So permuted lists of rays
  are variant stars, with no renaming of variables (`RawStar.variant_of_perm`).
- **The roots of a union, commuted** (`RawConstellation.roots_disjointUnion_comm`). Below
  an even bound, the uncoloured rays of `Φ ⊎ Ψ` and `Ψ ⊎ Φ` are permutations of one
  another: the indices `2i` and `2i + 1` hold the stars at `i` of the two, in either order
  (`RawConstellation.rootRays_disjointUnion_perm`, through
  `RawConstellation.uncolouredRaysAt`). A bound of one union's support, plus one, bounds
  the other's (`RawConstellation.supportBelow_disjointUnion_comm`), and the roots do not
  depend on the bound (#204's `RawConstellation.roots_eq_of_supportBelow`). So the two
  stars of uncoloured rays are equal up to reindexing.
- **`⊥^R` is symmetric** (`orthogonalRoots_comm`, and counting classes
  `orthogonalRootsClasses_comm`): the two unions have the same entries (#204), or
  corresponding classes with equal entries (#166), and the same roots. ES2022 §5 calls the
  orthogonality relations symmetric; #204 proved it for `⊥^fin` and `⊥^1`.
- **Behaviours for `⊥^R`**: #218's facts for a symmetric relation apply
  (`subset_biorthogonal_orthogonalRoots`, `triorthogonal_orthogonalRoots`), with ES2022
  Prop 5.13 (`isBehaviour_orthogonalRoots_iff`).

**Behaviours for `⊥^R` distinguish presentations**, unlike those for `⊥^fin` and `⊥^1`
(#218's `isBehaviour_orthogonalFin_presentationEquiv`). In `RootsOrthogonalityExamples`
(`Calibration`), the behaviour `{[−d(X), −e(X)]}^⊥` contains `[a(X), +d(X)] + [+e(X), f(X)]`
but not `[a(X), +d(X)] + [+e(Y), f(Y)]`, which presents the same constellation: both
executions have the one entry `[a(X), f(X)]`, but the roots are `[a(X), f(X)]` and
`[a(X), f(Y)]`.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, with `⊥^R`
read on sets of entries or counting classes: the printed formula, over raw presentations,
not over the quotient. The non-invariance witness is stated for the set reading; the
class-counting one is not stated separately. Not here:
Lemma 5.12 for `⊥^R`. Its statement compares `Roots(Ex(Φ) ⊎ Φ′)` with `Roots(Φ ⊎ Φ′)`,
and the stars of `Ex(Φ)` are chosen representatives, so their roots depend on that choice;
the lemma needs a presentation of the execution first.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Permuted lists -/

/-- A bijection of positions, with a new first position on both sides. -/
def IndexBijection.finCons {m n : Nat} (π : IndexBijection (Fin m) (Fin n)) :
    IndexBijection (Fin (m + 1)) (Fin (n + 1)) where
  forward := Fin.cases 0 (fun i => (π.forward i).succ)
  backward := Fin.cases 0 (fun i => (π.backward i).succ)
  leftInv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [π.leftInv]
  rightInv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [π.rightInv]

/-- The bijection of positions exchanging the first two. -/
def IndexBijection.finSwapTwo (n : Nat) : IndexBijection (Fin (n + 2)) (Fin (n + 2)) where
  forward := Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ)
  backward := Fin.cases 1 (Fin.cases 0 fun i => i.succ.succ)
  leftInv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ k => rfl
  rightInv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ k => rfl

/-- **A permutation of a list is a bijection of its positions** carrying each entry to
an equal one. -/
theorem List.Perm.exists_indexBijection {α : Type} {L L' : List α} (h : L.Perm L') :
    ∃ π : IndexBijection (Fin L.length) (Fin L'.length),
      ∀ i, L.get i = L'.get (π.forward i) := by
  induction h with
  | nil => exact ⟨IndexBijection.identity _, fun i => i.elim0⟩
  | cons x _ ih =>
      obtain ⟨π, hπ⟩ := ih
      refine ⟨π.finCons, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact hπ j
  | swap x y l =>
      refine ⟨IndexBijection.finSwapTwo l.length, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k => rfl
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨π₁, h₁⟩ := ih₁
      obtain ⟨π₂, h₂⟩ := ih₂
      exact ⟨π₁.trans π₂, fun i => (h₁ i).trans (h₂ (π₁.forward i))⟩

variable {σ : Signature}

/-- **Permuted lists of rays are variant stars**, with no renaming of variables. -/
theorem RawStar.variant_of_perm {L L' : List (Term σ)} (h : L.Perm L') :
    RawStar.Variant ⟨L.length, fun k => L.get k⟩ ⟨L'.length, fun k => L'.get k⟩ := by
  obtain ⟨π, hπ⟩ := List.Perm.exists_indexBijection h
  exact ⟨π, VariablePermutation.identity, fun i => (Term.rename_id _).trans (hπ i)⟩

/-! ## The roots of a union, commuted -/

/-- The uncoloured rays of the star at `i`, in order. -/
def RawConstellation.uncolouredRaysAt (Φ : RawConstellation σ) (i : Nat) : List (Term σ) :=
  match Φ i with
  | none => []
  | some s => (starRays s.1 s.2).filter fun t => !t.hasColour

/-- The uncoloured rays below `N + 1` are those below `N`, then those of the star at `N`. -/
theorem RawConstellation.rootRays_succ_eq (Φ : RawConstellation σ) (N : Nat) :
    Φ.rootRays (N + 1) = Φ.rootRays N ++ Φ.uncolouredRaysAt N :=
  Φ.rootRays_succ N

/-- The star at `2i` of `Φ ⊎ Ψ` is `Φ`'s at `i`. -/
theorem RawConstellation.uncolouredRaysAt_disjointUnion_even (Φ Ψ : RawConstellation σ)
    (i : Nat) : (Φ.disjointUnion Ψ).uncolouredRaysAt (2 * i) = Φ.uncolouredRaysAt i := by
  unfold RawConstellation.uncolouredRaysAt
  rw [RawConstellation.disjointUnion_even]

/-- The star at `2i + 1` of `Φ ⊎ Ψ` is `Ψ`'s at `i`. -/
theorem RawConstellation.uncolouredRaysAt_disjointUnion_odd (Φ Ψ : RawConstellation σ)
    (i : Nat) : (Φ.disjointUnion Ψ).uncolouredRaysAt (2 * i + 1) = Ψ.uncolouredRaysAt i := by
  unfold RawConstellation.uncolouredRaysAt
  rw [RawConstellation.disjointUnion_odd]

/-- **The uncoloured rays of `Φ ⊎ Ψ` and `Ψ ⊎ Φ` below an even bound are permutations of
one another**: each pair of indices `2i`, `2i + 1` holds the stars at `i` of the two,
in either order. -/
theorem RawConstellation.rootRays_disjointUnion_perm (Φ Ψ : RawConstellation σ) :
    ∀ M, ((Φ.disjointUnion Ψ).rootRays (2 * M)).Perm ((Ψ.disjointUnion Φ).rootRays (2 * M))
  | 0 => List.Perm.refl _
  | M + 1 => by
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, RawConstellation.rootRays_succ_eq,
      RawConstellation.rootRays_succ_eq, RawConstellation.rootRays_succ_eq (Ψ.disjointUnion Φ),
      RawConstellation.rootRays_succ_eq (Ψ.disjointUnion Φ),
      RawConstellation.uncolouredRaysAt_disjointUnion_even,
      RawConstellation.uncolouredRaysAt_disjointUnion_odd,
      RawConstellation.uncolouredRaysAt_disjointUnion_even,
      RawConstellation.uncolouredRaysAt_disjointUnion_odd, List.append_assoc, List.append_assoc]
    exact (RawConstellation.rootRays_disjointUnion_perm Φ Ψ M).append List.perm_append_comm

/-- A larger bound bounds the support too. -/
theorem RawConstellation.SupportBelow.mono {Φ : RawConstellation σ} {N N' : Nat}
    (h : Φ.SupportBelow N) (hle : N ≤ N') : Φ.SupportBelow N' :=
  fun i hi => Nat.lt_of_lt_of_le (h i hi) hle

/-- **A bound of `Φ ⊎ Ψ`'s support, plus one, bounds `Ψ ⊎ Φ`'s.** -/
theorem RawConstellation.supportBelow_disjointUnion_comm {Φ Ψ : RawConstellation σ} {N : Nat}
    (h : (Φ.disjointUnion Ψ).SupportBelow N) : (Ψ.disjointUnion Φ).SupportBelow (N + 1) := by
  intro k hk
  by_cases hpar : k % 2 = 0
  · have hk' : (Φ.disjointUnion Ψ (k + 1)).isSome := by
      have e1 : Ψ.disjointUnion Φ k = Ψ (k / 2) := by simp [RawConstellation.disjointUnion, hpar]
      have e2 : Φ.disjointUnion Ψ (k + 1) = Ψ (k / 2) := by
        have : (k + 1) % 2 ≠ 0 := by omega
        simp [RawConstellation.disjointUnion, this, show (k + 1) / 2 = k / 2 by omega]
      rw [e2, ← e1]
      exact hk
    have := h (k + 1) hk'
    omega
  · have hk' : (Φ.disjointUnion Ψ (k - 1)).isSome := by
      have e1 : Ψ.disjointUnion Φ k = Φ (k / 2) := by simp [RawConstellation.disjointUnion, hpar]
      have e2 : Φ.disjointUnion Ψ (k - 1) = Φ (k / 2) := by
        have : (k - 1) % 2 = 0 := by omega
        simp [RawConstellation.disjointUnion, this, show (k - 1) / 2 = k / 2 by omega]
      rw [e2, ← e1]
      exact hk
    have := h (k - 1) hk'
    omega

/-- **The roots of `Φ ⊎ Ψ` and `Ψ ⊎ Φ` are one star**, up to reindexing, below any bounds of
their supports: the same uncoloured rays, with the same variables, in another order. -/
theorem RawConstellation.roots_disjointUnion_comm {Φ Ψ : RawConstellation σ} {N N' : Nat}
    (h : (Φ.disjointUnion Ψ).SupportBelow N) (h' : (Ψ.disjointUnion Φ).SupportBelow N') :
    (Φ.disjointUnion Ψ).roots N = (Ψ.disjointUnion Φ).roots N' := by
  have hle : N ≤ 2 * (N + N') := by omega
  have hle' : N' ≤ 2 * (N + N') := by omega
  rw [RawConstellation.roots_eq_of_supportBelow h (RawConstellation.SupportBelow.mono h hle),
    RawConstellation.roots_eq_of_supportBelow h' (RawConstellation.SupportBelow.mono h' hle')]
  exact Quotient.sound
    (RawStar.variant_of_perm (RawConstellation.rootRays_disjointUnion_perm Φ Ψ (N + N')))

/-! ## Symmetry, and behaviours -/

section Relations

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (A : Bool → Nat → Prop)

/-- **`⊥^R` is symmetric**, on sets of entries: `Φ₁ ⊎ Φ₂` and `Φ₂ ⊎ Φ₁` have the same entries
(#204) and the same star of uncoloured rays, up to reindexing. -/
theorem orthogonalRoots_comm (Φ₁ Φ₂ : RawConstellation σ) :
    OrthogonalRoots hMGU A Φ₁ Φ₂ ↔ OrthogonalRoots hMGU A Φ₂ Φ₁ := by
  have key : ∀ Ψ₁ Ψ₂ : RawConstellation σ,
      OrthogonalRoots hMGU A Ψ₁ Ψ₂ → OrthogonalRoots hMGU A Ψ₂ Ψ₁ := by
    rintro Ψ₁ Ψ₂ ⟨N, hN, h⟩
    have hN' := RawConstellation.supportBelow_disjointUnion_comm hN
    refine ⟨N + 1, hN', fun s => ?_⟩
    rw [← rayInjectiveExecutionEntries_presentationEquiv hMGU
      (RawConstellation.disjointUnion_comm Ψ₁ Ψ₂), h s,
      RawConstellation.roots_disjointUnion_comm hN hN']
  exact ⟨key Φ₁ Φ₂, key Φ₂ Φ₁⟩

/-- **`⊥^R` is symmetric**, counting classes: the classes of `Φ₁ ⊎ Φ₂` and `Φ₂ ⊎ Φ₁`
correspond, with equal entries (#166). -/
theorem orthogonalRootsClasses_comm (Φ₁ Φ₂ : RawConstellation σ) :
    OrthogonalRootsClasses hMGU A Φ₁ Φ₂ ↔ OrthogonalRootsClasses hMGU A Φ₂ Φ₁ := by
  have key : ∀ Ψ₁ Ψ₂ : RawConstellation σ,
      OrthogonalRootsClasses hMGU A Ψ₁ Ψ₂ → OrthogonalRootsClasses hMGU A Ψ₂ Ψ₁ := by
    rintro Ψ₁ Ψ₂ ⟨N, hN, d, hd, hroots⟩
    have hN' := RawConstellation.supportBelow_disjointUnion_comm hN
    let b := RayInjectiveCorrectSaturatedDiagram.transportBijection (A := A)
      (RawConstellation.disjointUnion_comm Ψ₁ Ψ₂)
    refine ⟨N + 1, hN', b.forward d, fun d' => ?_, ?_⟩
    · rw [← b.rightInv d', hd (b.backward d')]
    · exact (rayInjectiveExecution_transport hMGU _ d).trans
        (hroots.trans (RawConstellation.roots_disjointUnion_comm hN hN'))
  exact ⟨key Φ₁ Φ₂, key Φ₂ Φ₁⟩

/-- `⊥^R` is symmetric, as a relation. -/
theorem orthogonalRoots_symm (Φ Ψ : RawConstellation σ) (h : OrthogonalRoots hMGU A Φ Ψ) :
    OrthogonalRoots hMGU A Ψ Φ :=
  (orthogonalRoots_comm hMGU A Φ Ψ).mp h

/-- **Every pre-behaviour lies in its bi-orthogonal for `⊥^R`.** -/
theorem subset_biorthogonal_orthogonalRoots (B : PreBehaviour σ) :
    ∀ Φ, B Φ → PreBehaviour.orthogonal (OrthogonalRoots hMGU A)
      (PreBehaviour.orthogonal (OrthogonalRoots hMGU A) B) Φ :=
  PreBehaviour.subset_biorthogonal (orthogonalRoots_symm hMGU A) B

/-- **`B^⊥⊥⊥ = B^⊥` for `⊥^R`.** -/
theorem triorthogonal_orthogonalRoots (B : PreBehaviour σ) :
    PreBehaviour.orthogonal (OrthogonalRoots hMGU A)
        (PreBehaviour.orthogonal (OrthogonalRoots hMGU A)
          (PreBehaviour.orthogonal (OrthogonalRoots hMGU A) B)) =
      PreBehaviour.orthogonal (OrthogonalRoots hMGU A) B :=
  PreBehaviour.triorthogonal (orthogonalRoots_symm hMGU A) B

/-- **ES2022 Prop 5.13 for `⊥^R`**: a pre-behaviour is a behaviour for `⊥^R` exactly when it
is its own bi-orthogonal. -/
theorem isBehaviour_orthogonalRoots_iff (B : PreBehaviour σ) :
    PreBehaviour.IsBehaviour (OrthogonalRoots hMGU A) B ↔
      B = PreBehaviour.orthogonal (OrthogonalRoots hMGU A)
        (PreBehaviour.orthogonal (OrthogonalRoots hMGU A) B) :=
  PreBehaviour.isBehaviour_iff (orthogonalRoots_symm hMGU A) B

end Relations

end TranscendentalSyntax.SourceStellar
