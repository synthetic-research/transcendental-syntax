import Calibration.DerivationCutExamples
import Calibration.LocatedCompositionExamples
import TranscendentalSyntax.LocatedCutElimination

/-!
# Located cut elimination on an axiom cut, a ⊗/⅋ cut and a cycle

A calibration of `LocatedCutElimination` (#58, C3). A reconstruction (#58's evidence label 6) of
ES2022 Thm 4.19 / thesis §67.10 at the located level: on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, under `hMGU`, at #294's stable sites, in #292's linear base
(counting classes), up to equivalence of presentations. `±(k, π)` is the ray at the address site
of the leaf `π` of the formula at index `k`.

- **An axiom cut** (#312's `LocatedCompositionExamples`). `L₁ = (0, ε)–(2, ε)` and
  `L₂ = (3, ε)–(1, ε)`, cut along `A = X₀^⊥` at `2` against `A^⊥ = X₀` at `3`. Two contractions
  give the composed linking `(0, ε)–(1, ε)` (`axiom_composes`), the normal form of #312's
  `cutPair` (one ax/cut step, `cutPair_reduces`). So `Ex(V₁ ⊎ K_A ⊎ V₂) ≃ ξ`
  (`axiom_execution`), the result #312 computed by hand (`composite_execution`), here from the
  general theorem. The sequent form applies with `Γ = X₀`, `Δ = X₀^⊥` (`axiom_sequent`).
- **A ⊗/⅋ cut** (#324's `DerivationCutExamples`). `A = (X₀^⊥ ⊗ X₀) ⅋ (X₁^⊥ ⊗ X₁)` at `0`, cut
  against `A^⊥` at `2`. `L₁` is the linking of `dP : ⊢ A, A^⊥` (four axioms) and `L₂` that of
  `dQ : ⊢ A^⊥` placed at `(2, ε)` (two axioms). Eight contractions, four along each of the two
  paths through the cut, give `dQ`'s linking placed at `(1, ε)` (`tensorPar_composes`). So
  `Ex(V₁ ⊎ K_A ⊎ V₂)` is `dQ`'s vehicle at `(1, ε)` (`tensorPar_execution`), the result #324
  computed by hand.
- **A cycle** (`cycle_not_finiteClasses`). With `A = X₀ ⊗ X₀^⊥` at `0` and `A^⊥` at `1`, and the
  linkings `(0, l)–(0, r)` and `(1, l)–(1, r)` (not proof-nets), the composite's atom/cut graph is
  a closed 4-cycle. Two contractions reach the 2-cycle `[−(1, l), −(1, r)] + [+(1, l), +(1, r)]`
  (`twoCycle_not_finiteClasses`: two stars at the same two sites with opposite signs), which has
  infinitely many classes; contractions keep finitely many classes, so the composite has
  infinitely many, and the main theorem yields no composed linking (non-existence of every
  `ComposesThrough` witness is not proved). This is the located counterpart of ES2022
  Example 4.21's stuck vicious circle. On sets of entries the 2-cycle would have the one entry
  `[]` (`CyclicCoversExamples.loop_singleEntry`), and so look like an empty normal form.

**What is not claimed.** Not ES2022 Thm 4.19 as printed (Def 4.17's content coloured `±c`, sets of
entries), not thesis §67.10's `≃_S`, not Thm 6.12 or thesis §70.5.
-/

namespace TranscendentalSyntax.MLL.LocatedCutEliminationExamples

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The positive signed site `+(k, π)`. -/
abbrev p (k : Nat) (π : List Branch) : SignedSite := (true, .address (k, π))

/-- The negative signed site `−(k, π)`. -/
abbrev n (k : Nat) (π : List Branch) : SignedSite := (false, .address (k, π))

/-! ## An axiom cut (#312) -/

section AxiomCut

/-- The vertex `(i, ε)`. -/
abbrev v (i : Nat) : SequentVertex := (i, [])

/-- The left premise `⊢ X₀, X₀^⊥` with its cut formula moved to `2`: `(0, ε)–(2, ε)`. -/
def L₁ : List (SequentVertex × SequentVertex) := [(v 0, v 2)]

/-- The right premise `⊢ X₀, X₀^⊥` with its cut formula moved to `3`: `(3, ε)–(1, ε)`. -/
def L₂ : List (SequentVertex × SequentVertex) := [(v 3, v 1)]

/-- The normal form, the axiom `(0, ε)–(1, ε)`. -/
def Lnf : List (SequentVertex × SequentVertex) := [(v 0, v 1)]

/-- **The composite is #312's `P ⊎ K ⊎ Q`.** -/
theorem axiom_composite_eq : compose (linkingVehicle L₁) (cutWiring (.negAtom 0) 2 3)
    (linkingVehicle L₂) =
      compose LocatedCompositionExamples.P LocatedCompositionExamples.K
        LocatedCompositionExamples.Q := rfl

/-- **The composed linking is the normal form**: `[+0, +2] + [−2, −3] + [+3, +1]` contracts at
`2`, then at `3`, to `[+0, +1]`. -/
theorem axiom_composes : ComposesThrough L₁ (.negAtom 0) 2 3 L₂ Lnf :=
  .step (.contract (.refl _) (.inl rfl) (.inl rfl))
    (.step (.contract (.refl _) (.inl rfl) (.inl rfl)) (.refl _))

theorem axiom_h₁ : (linkEnds L₁).Perm ([v 0] ++ (Formula.negAtom 0).leafRoutes.map (2, ·)) :=
  .refl _

theorem axiom_h₂ : (linkEnds L₂).Perm ((Formula.negAtom 0).leafRoutes.map (3, ·) ++ [v 1]) :=
  .refl _

theorem axiom_nodup : ([v 0] ++ (Formula.negAtom 0).leafRoutes.map (2, ·) ++
    (Formula.negAtom 0).leafRoutes.map (3, ·) ++ [v 1]).Nodup := by decide

/-- **Finitely many classes**, from #312 (`composite_admissible`). -/
theorem axiom_finiteClasses : (compose (linkingVehicle L₁) (cutWiring (.negAtom 0) 2 3)
    (linkingVehicle L₂)).FiniteClasses selectStable := by
  rw [axiom_composite_eq]
  exact RawConstellation.FiniteClasses.of_presentationEquiv
    LocatedCompositionExamples.composite_equiv.symm
    LocatedCompositionExamples.composite_admissible.1.1.2.2

/-- **The executed composite is the normal form's vehicle `ξ`**, from the general theorem. -/
theorem axiom_execution :
    (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle L₁) (cutWiring (.negAtom 0) 2 3)
      (linkingVehicle L₂)) selectStable).PresentationEquivalent axiomVehicle :=
  ComposesThrough.execution axiom_h₁ axiom_h₂ axiom_nodup hMGU axiom_composes axiom_finiteClasses

/-- **The sequent form**, with `Γ = X₀` at `0`, `Δ = X₀^⊥` at `1`, `A = X₀^⊥` at `2`. -/
theorem axiom_sequent : ∃ L, ComposesThrough L₁ (.negAtom 0) 2 3 L₂ L ∧
    IsLinking [.atom 0, .negAtom 0] L ∧
    (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle L₁) (cutWiring (.negAtom 0) 2 3)
      (linkingVehicle L₂)) selectStable).PresentationEquivalent (linkingVehicle L) :=
  sequent_cutElimination (Γ := [.atom 0]) (Δ := [.negAtom 0]) hMGU (.refl _) (.refl _)
    axiom_finiteClasses

end AxiomCut

/-! ## A ⊗/⅋ cut (#324) -/

section TensorPar

open DerivationCutExamples

/-- **The left premise's linking**, `dP`'s. -/
def M₁ : List (SequentVertex × SequentVertex) := dP.linking

/-- **The right premise's linking**, `dQ`'s placed at `(2, ε)`. -/
def M₂ : List (SequentVertex × SequentVertex) := dQ.links [(A.dual, (2, []))]

/-- **The normal form**, `dQ`'s linking placed at `(1, ε)`. -/
def Mnf : List (SequentVertex × SequentVertex) := dQ.links [(A.dual, (1, []))]

theorem cutCompositePairs_eq : cutCompositePairs M₁ A 0 2 M₂ =
    [(p 1 ll, p 0 ll), (p 0 lr, p 1 lr), (p 1 rl, p 0 rl), (p 0 rr, p 1 rr),
      (n 0 ll, n 2 ll), (n 0 lr, n 2 lr), (n 0 rl, n 2 rl), (n 0 rr, n 2 rr),
      (p 2 ll, p 2 lr), (p 2 rl, p 2 rr)] := by
  unfold cutCompositePairs M₁ M₂
  rw [dP_linking, dQ_links]
  rfl

/-- **The composed linking is `dQ`'s at `(1, ε)`**: along the path through `rl` and `rr`, then the
one through `ll` and `lr`, each `dP` axiom meets a cut star, the cut star `dQ`'s axiom, that axiom
the other cut star, and that cut star the other `dP` axiom. -/
theorem tensorPar_composes : ComposesThrough M₁ A 0 2 M₂ Mnf := by
  unfold ComposesThrough
  rw [cutCompositePairs_eq]
  refine .step (.contract (e₁ := (p 1 rl, p 0 rl)) (e₂ := (n 0 rl, n 2 rl))
    (rest := [(p 1 ll, p 0 ll), (p 0 lr, p 1 lr), (p 0 rr, p 1 rr),
      (n 0 ll, n 2 ll), (n 0 lr, n 2 lr), (n 0 rr, n 2 rr), (p 2 ll, p 2 lr), (p 2 rl, p 2 rr)])
    (by decide) (.inl rfl) (.inl rfl)) ?_
  refine .step (.contract (e₁ := (p 1 rl, n 2 rl)) (e₂ := (p 2 rl, p 2 rr))
    (rest := [(p 1 ll, p 0 ll), (p 0 lr, p 1 lr), (p 0 rr, p 1 rr),
      (n 0 ll, n 2 ll), (n 0 lr, n 2 lr), (n 0 rr, n 2 rr), (p 2 ll, p 2 lr)])
    (by decide) (.inl rfl) (.inl rfl)) ?_
  refine .step (.contract (e₁ := (p 1 rl, p 2 rr)) (e₂ := (n 0 rr, n 2 rr))
    (rest := [(p 1 ll, p 0 ll), (p 0 lr, p 1 lr), (p 0 rr, p 1 rr),
      (n 0 ll, n 2 ll), (n 0 lr, n 2 lr), (p 2 ll, p 2 lr)])
    (by decide) (.inl rfl) (.inr rfl)) ?_
  refine .step (.contract (e₁ := (p 1 rl, n 0 rr)) (e₂ := (p 0 rr, p 1 rr))
    (rest := [(p 1 ll, p 0 ll), (p 0 lr, p 1 lr), (n 0 ll, n 2 ll), (n 0 lr, n 2 lr),
      (p 2 ll, p 2 lr)])
    (by decide) (.inl rfl) (.inl rfl)) ?_
  refine .step (.contract (e₁ := (p 1 ll, p 0 ll)) (e₂ := (n 0 ll, n 2 ll))
    (rest := [(p 1 rl, p 1 rr), (p 0 lr, p 1 lr), (n 0 lr, n 2 lr), (p 2 ll, p 2 lr)])
    (by decide) (.inl rfl) (.inl rfl)) ?_
  refine .step (.contract (e₁ := (p 1 ll, n 2 ll)) (e₂ := (p 2 ll, p 2 lr))
    (rest := [(p 1 rl, p 1 rr), (p 0 lr, p 1 lr), (n 0 lr, n 2 lr)])
    (by decide) (.inl rfl) (.inl rfl)) ?_
  refine .step (.contract (e₁ := (p 1 ll, p 2 lr)) (e₂ := (n 0 lr, n 2 lr))
    (rest := [(p 1 rl, p 1 rr), (p 0 lr, p 1 lr)])
    (by decide) (.inl rfl) (.inr rfl)) ?_
  refine .step (.contract (e₁ := (p 1 ll, n 0 lr)) (e₂ := (p 0 lr, p 1 lr))
    (rest := [(p 1 rl, p 1 rr)])
    (by decide) (.inl rfl) (.inl rfl)) ?_
  rw [Mnf, dQ_links]
  exact .refl _

theorem tensorPar_h₁ : (linkEnds M₁).Perm
    ([(1, ll), (1, lr), (1, rl), (1, rr)] ++ A.leafRoutes.map (0, ·)) := by
  unfold M₁
  rw [dP_linking]
  decide

theorem tensorPar_h₂ : (linkEnds M₂).Perm (A.leafRoutes.map (2, ·) ++ []) := by
  unfold M₂
  rw [dQ_links]
  decide

theorem tensorPar_nodup : ([(1, ll), (1, lr), (1, rl), (1, rr)] ++ A.leafRoutes.map (0, ·) ++
    A.leafRoutes.map (2, ·) ++ ([] : List SequentVertex)).Nodup := by decide

/-- **Finitely many classes**, from #324 (`RP_finiteClasses`). -/
theorem tensorPar_finiteClasses :
    (compose (linkingVehicle M₁) (cutWiring A 0 2) (linkingVehicle M₂)).FiniteClasses
      selectStable :=
  RawConstellation.FiniteClasses.of_presentationEquiv
    ((RawConstellation.disjointUnion_comm R P).trans
      (RawConstellation.disjointUnion_assoc (Φ := P) (Ψ := K) (Χ := Q)).symm)
    RP_finiteClasses

/-- **The executed composite is `dQ`'s vehicle placed at `(1, ε)`**, from the general theorem;
#324 computed it by hand (`DerivationCutExamples.composite_execution`). -/
theorem tensorPar_execution :
    (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle M₁) (cutWiring A 0 2)
      (linkingVehicle M₂)) selectStable).PresentationEquivalent (linkingVehicle Mnf) :=
  ComposesThrough.execution tensorPar_h₁ tensorPar_h₂ tensorPar_nodup hMGU tensorPar_composes
    tensorPar_finiteClasses

end TensorPar

/-! ## A cycle -/

section Cycle

/-- **The 2-cycle** `[−(1, l), −(1, r)] + [+(1, l), +(1, r)]`: two stars at the same two sites with
opposite signs, the located form of a vicious circle. -/
def twoCycle : List (SignedSite × SignedSite) :=
  [(n 1 [.left], n 1 [.right]), (p 1 [.left], p 1 [.right])]

/-- **The 2-cycle has infinitely many classes.** -/
theorem twoCycle_not_finiteClasses : ¬ (ofPairs twoCycle).FiniteClasses selectStable :=
  not_finiteClasses_of_parallel (by decide) (a := n 1 [.left]) (b := n 1 [.right])
    (by simp [twoCycle]) (by simp [twoCycle, siteOpposite])

/-- The cut formula `X₀ ⊗ X₀^⊥`. -/
abbrev B : Formula := .tensor (.atom 0) (.negAtom 0)

/-- A linking of `⊢ X₀ ⊗ X₀^⊥` at `0` (not a proof-net). -/
def N₁ : List (SequentVertex × SequentVertex) := [((0, [.left]), (0, [.right]))]

/-- A linking of `⊢ X₀^⊥ ⅋ X₀` at `1`. -/
def N₂ : List (SequentVertex × SequentVertex) := [((1, [.left]), (1, [.right]))]

/-- **The composite contracts to the 2-cycle**: its atom/cut graph is a closed 4-cycle. -/
theorem cycle_reduces : PairReduces (cutCompositePairs N₁ B 0 1 N₂) twoCycle :=
  .step (.contract (rest := [(n 0 [.right], n 1 [.right]), (p 1 [.left], p 1 [.right])])
      (.refl _) (.inr rfl) (.inl rfl))
    (.step (.contract (.refl _) (.inr rfl) (.inl rfl)) (.refl _))

include hMGU in
/-- **The cut composite with a cycle has infinitely many classes**: contractions keep finitely many
classes, and it contracts to the 2-cycle. So its atom/cut graph is not acyclic
(`finiteClasses_compose_iff`) and the located cut elimination does not apply. -/
theorem cycle_not_finiteClasses :
    ¬ (compose (linkingVehicle N₁) (cutWiring B 0 1) (linkingVehicle N₂)).FiniteClasses
      selectStable := fun hf =>
  PairReduces.not_finiteClasses hMGU cycle_reduces (by decide) twoCycle_not_finiteClasses
    (RawConstellation.FiniteClasses.of_presentationEquiv
      (compose_presentationEquiv N₁ B 0 1 N₂) hf)

include hMGU in
theorem cycle_not_acyclic :
    ¬ DependencyAcyclic (compose (linkingVehicle N₁) (cutWiring B 0 1) (linkingVehicle N₂))
      selectStable := fun h =>
  cycle_not_finiteClasses hMGU ((finiteClasses_compose_iff (G := []) (D := []) (.refl _) (.refl _)
    (by decide)).mpr h)

end Cycle

end TranscendentalSyntax.MLL.LocatedCutEliminationExamples
