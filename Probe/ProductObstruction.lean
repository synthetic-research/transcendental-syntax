import Probe.PermutationCount
import Experiments.LocalisedStellar.GNetStarPolycategory
import TranscendentalSyntax.ProofTranslation

/-!
# Research probe (#58, C3): Q's Theorem 1, the sign-tested sector has no binary products

**Never merged into main.** Part of the probe of review 29 on the R00 product and duplication
obstructions, branch `research/c3-r00-obstructions`. Agent Q's Theorem 1 (#58
issuecomment-7223741982; Q's final report, §§1–3, §5).

**The sector.** `S(A, B)` (`SHom A B`) is main's `NetE [A^⊥, B]`: the G-nets on the root placement
of `⊢ A^⊥, B`, up to `~E`; by `gnet_represents` these are the sign-tested members up to `~E`.
Objects are MLL formulas without units. Composition, where it is needed for the literal (a), is
main's `netCompE`, the wired cut.

**Theorem 1** (`theorem1`). Let `A` and `P` have `S(A, P) ≠ ∅` and `S(P, A) ≠ ∅`, fix an atom `X`
(`x`), and let `Γ_N = X^{⊗N} ⊗ (X^{⊗N} ⊸ A)` (`testObject x A n`, with `N = n + 1`). Then for all
large `N` no map `S(Γ_N, A) × S(Γ_N, A) → S(Γ_N, P)` is injective: `|S(Γ_N, P)| < |S(Γ_N, A)|²`.
The proof is Q's, in five steps, all static (no composition, no `hMGU`):
1. **degree** (`charge_eq_of_sHom`): an arrow `A → B` has degree `c(A) − c(B) ≥ 0`
   (`listDefect_hom`, main's `IsSignTestedArrow.degree_nonneg`, from `defect_nonneg`), with `c`
   tensors less pars (`charge`); arrows both ways give `c(P) = c(A)`;
2. **degree 0** (`listDefect_testObject`): `c(Γ_N) = c(A)` (`charge_testObject`), so
   `S(Γ_N, A)` and `S(Γ_N, P)` are of degree `0`;
3. **lower bound** (`sHom_testObject_lowerBound`): `N!` arrows `Γ_N → A`, pairwise not `~E`: the
   evaluations precomposed with the permutations of the `N` tensored `X`'s (`evalLinking`). Each is
   the linking of a MIX-free derivation (`realizable_evalLinking`), so correct
   (`isCorrectLinking_of_derivation`), and two of them are one arrow only for one permutation
   (`evalLinking_inj`, through main's `vehicle_plainSiteEquivalent_iff`);
4. **upper bound** (`netE_upperBound`, `sHom_testObject_upperBound`): an arrow of degree `0` is
   `~E` to the vehicle of a correct linking (main's `isSignTestedArrow_degree_zero_iff` and
   `exists_correctLinking`), and a linking is determined, up to `LinkEquiv`, by the partners of the
   positive leaves (`enc`, `canon`), a permutation of the negative leaves. So
   `|S(Γ_N, P)| ≤ (N + m)!`, with `m = pos(A) + neg(P)` (`length_negLeaves_testObject`);
5. **comparison** (`exists_fact_add_lt_sq`): `(N + m)! < N!²` for all large `N`.

**Corollaries.**
- (a), stronger, with no composition (`no_surjective_pairing`): for no `A, P` is there, for every
  `B`, a surjection `S(B, P) → S(B, A) × S(B, A)`, whatever the maps;
- (a), as stated, with the model's composition (`no_binary_product`, under `hMGU`, which only the
  composition needs): no `P, π₁, π₂` make `f ↦ (π₁ ∘ f, π₂ ∘ f)` a bijection for every `B`;
- (b) (`not_representable_sq`): for an atom `X`, no `P` has bijections
  `S(B, P) ≅ S(B, X) × S(B, X)` for all `B`, natural or not; so none represents
  `S(−, X) × S(−, X)`.

**Divergences from Q's hand proof.** The upper bound is coarser: `(N + m)!` with `m` over all
atoms, where Q's is atom by atom, `K·(N + m_X)!`; it suffices for step 5. Correctness of the
evaluation linkings is through MIX-free derivations (sequentialisable, hence correct), where Q
checks the tree condition by hand. Degree `0` is read through `isSignTestedArrow_degree_zero_iff` and
`exists_correctLinking` (static), not `linkingToErased_bijective` (which takes `hMGU`).

**Scope.** The localised stellar model of main c00059e ((V0), R00), the sign-tested sector, the
equality `~E`, MLL without units, every atom `X` and every object `A`. Not ES2022 as printed.
-/

namespace TranscendentalSyntax.MLL.R00Obstructions

open SourceStellar ProofLikeStructure LocalisedStellar

/-! ## Step 1: the degree -/

section Degree

/-- **The charge** `c(A) = t(A) − p(A)`: tensors less pars. -/
def charge (A : Formula) : Int := (tensorCount A : Int) - (parCount A : Int)

theorem parCount_dual : ∀ C : Formula, parCount C.dual = tensorCount C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by simp only [Formula.dual, parCount, tensorCount, parCount_dual a, parCount_dual b]
  | .par a b => by simp only [Formula.dual, parCount, tensorCount, parCount_dual a, parCount_dual b]

theorem charge_dual (A : Formula) : charge A.dual = - charge A := by
  simp only [charge, tensorCount_dual, parCount_dual]
  omega

/-- **The degree of the arrows `A → B`** is `c(A) − c(B)`. -/
theorem listDefect_hom (A B : Formula) : listDefect [A.dual, B] = charge A - charge B := by
  have e₁ := tensorCount_add_parCount A
  have e₂ := tensorCount_add_parCount B
  have e₃ := tensorCount_dual A
  have e₄ := leafCount_dual A
  simp only [listDefect, charge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **The sign-tested hom-set** `S(A, B)`: the G-nets on the root placement of `⊢ A^⊥, B`, up to
`~E` (main's `NetE`). -/
abbrev SHom (A B : Formula) : Type := NetE [A.dual, B]

/-- **An arrow `A → B` makes `c(B) ≤ c(A)`**: its degree is not negative (main's
`IsSignTestedArrow.degree_nonneg`, from `defect_nonneg`). -/
theorem charge_le_of_sHom {A B : Formula} (h : Nonempty (SHom A B)) : charge B ≤ charge A := by
  obtain ⟨q⟩ := h
  obtain ⟨N, -⟩ := Quotient.exists_rep q
  have h₀ := (GNet.over N).degree_nonneg
  rw [degree_rootPlacement, listDefect_hom] at h₀
  omega

/-- **Step 1: arrows both ways force equal charges.** -/
theorem charge_eq_of_sHom {A P : Formula} (hAP : Nonempty (SHom A P))
    (hPA : Nonempty (SHom P A)) : charge P = charge A := by
  have h₁ := charge_le_of_sHom hAP
  have h₂ := charge_le_of_sHom hPA
  omega

/-- **The identity is an arrow**: `GNet.ident`, read over `⊢ A^⊥, A`. -/
theorem sHom_self_nonempty (A : Formula) : Nonempty (SHom A A) := by
  have N := GNet.ident A.dual
  rw [Formula.dual_dual] at N
  exact ⟨Quotient.mk _ N⟩

end Degree

/-! ## Step 2: the test objects -/

section TestObjects

/-- **`X^{⊗(n+1)}`**, right-nested: `X ⊗ (X ⊗ (⋯ ⊗ X))`. -/
def tensorPow (x : Nat) : Nat → Formula
  | 0 => .atom x
  | n + 1 => .tensor (.atom x) (tensorPow x n)

/-- **Q's test object** `Γ_{n+1} = X^{⊗(n+1)} ⊗ (X^{⊗(n+1)} ⊸ A)`, with `B ⊸ C = B^⊥ ⅋ C`. -/
def testObject (x : Nat) (A : Formula) (n : Nat) : Formula :=
  .tensor (tensorPow x n) (.par (tensorPow x n).dual A)

theorem charge_tensorPow (x : Nat) : ∀ n, charge (tensorPow x n) = n
  | 0 => rfl
  | n + 1 => by
      have ih := charge_tensorPow x n
      simp only [charge, tensorPow, tensorCount, parCount] at ih ⊢
      omega

theorem charge_tensor (a b : Formula) : charge (.tensor a b) = charge a + charge b + 1 := by
  simp only [charge, tensorCount, parCount]
  omega

theorem charge_par (a b : Formula) : charge (.par a b) = charge a + charge b - 1 := by
  simp only [charge, tensorCount, parCount]
  omega

/-- **`c(Γ_N) = c(A)`.** -/
theorem charge_testObject (x : Nat) (A : Formula) (n : Nat) :
    charge (testObject x A n) = charge A := by
  rw [testObject, charge_tensor, charge_par, charge_dual, charge_tensorPow]
  omega

/-- **Step 2: the arrows `Γ_N → B` have degree `0`** when `c(B) = c(A)`. -/
theorem listDefect_testObject (x : Nat) (A : Formula) (n : Nat) {B : Formula}
    (h : charge B = charge A) : listDefect [(testObject x A n).dual, B] = 0 := by
  rw [listDefect_hom, charge_testObject, h]
  omega

theorem dual_testObject (x : Nat) (A : Formula) (n : Nat) :
    (testObject x A n).dual = .par (tensorPow x n).dual (.tensor (tensorPow x n) A.dual) := by
  simp only [testObject, Formula.dual, Formula.dual_dual]

end TestObjects

/-! ## Linkings realised by MIX-free derivations -/

section Realised

/-- **A linking realised by a MIX-free derivation**, at a placement of its conclusions. -/
def Realizable (Γ : List Formula) (Θ : Placement) (L : Links) : Prop :=
  ∃ d : Derivation Γ, d.MixFree ∧ d.links Θ = L

/-- Main's `Derivation.exists_links_perm`, keeping MIX-freeness. -/
private theorem realizable_perm_aux {Θ Θ' : Placement} (hp : Θ.Perm Θ') :
    ∀ (P : Placement) {Γ' : List Formula} (d : Derivation Γ'), d.MixFree →
      (P ++ Θ').map Prod.fst = Γ' → ∀ {Γ : List Formula}, (P ++ Θ).map Prod.fst = Γ →
        ∃ d' : Derivation Γ, d'.MixFree ∧ d'.links (P ++ Θ) = d.links (P ++ Θ') := by
  induction hp with
  | nil =>
      intro P Γ' d hd hΓ' Γ hΓ
      subst hΓ' hΓ
      exact ⟨d, hd, rfl⟩
  | cons x _ ih =>
      intro P Γ' d hd hΓ' Γ hΓ
      have := ih (P ++ [x]) d hd (by simpa using hΓ') (Γ := Γ) (by simpa using hΓ)
      simpa using this
  | swap x y l =>
      intro P Γ' d hd hΓ' Γ hΓ
      have e₁ : Γ' = P.map Prod.fst ++ x.1 :: y.1 :: l.map Prod.fst := by rw [← hΓ']; simp
      have e₂ : Γ = P.map Prod.fst ++ y.1 :: x.1 :: l.map Prod.fst := by rw [← hΓ]; simp
      subst e₁ e₂
      refine ⟨.exch (P.map Prod.fst) d, hd, ?_⟩
      show d.links (swapAt (P.map Prod.fst).length (P ++ y :: x :: l)) = _
      rw [List.length_map, swapAt_append]
  | trans _ _ ih₁ ih₂ =>
      intro P Γ' d hd hΓ' Γ hΓ
      obtain ⟨d₁, hd₁, h₁⟩ := ih₂ P d hd hΓ' rfl
      obtain ⟨d₂, hd₂, h₂⟩ := ih₁ P d₁ hd₁ rfl hΓ
      exact ⟨d₂, hd₂, h₂.trans h₁⟩

/-- **Exchange**: a permuted placement, the formulas moving with their addresses. -/
theorem Realizable.perm {Γ Γ' : List Formula} {Θ Θ' : Placement} {L : Links}
    (h : Realizable Γ' Θ' L) (hp : Θ.Perm Θ') (hΓ : Θ.map Prod.fst = Γ)
    (hΓ' : Θ'.map Prod.fst = Γ') : Realizable Γ Θ L := by
  obtain ⟨d, hd, rfl⟩ := h
  exact realizable_perm_aux hp [] d hd hΓ' hΓ

theorem realizable_ax (i : Nat) (u v : SequentVertex) :
    Realizable [.atom i, .negAtom i] [(.atom i, u), (.negAtom i, v)] [(u, v)] :=
  ⟨.ax i, trivial, rfl⟩

theorem Realizable.par {A B C : Formula} {Γ : List Formula} {w : SequentVertex} {Θ : Placement}
    {L : Links} (h : Realizable (A :: B :: Γ) ((A, child w .left) :: (B, child w .right) :: Θ) L) :
    Realizable (.par A B :: Γ) ((C, w) :: Θ) L := by
  obtain ⟨d, hd, rfl⟩ := h
  exact ⟨.par d, hd, rfl⟩

theorem Realizable.tensor {A B C : Formula} {Γ Δ : List Formula} {w : SequentVertex}
    {Θ₁ Θ₂ : Placement} {L₁ L₂ : Links} (h₁ : Realizable (A :: Γ) ((A, child w .left) :: Θ₁) L₁)
    (h₂ : Realizable (B :: Δ) ((B, child w .right) :: Θ₂) L₂) (hl : Θ₁.length = Γ.length) :
    Realizable (.tensor A B :: (Γ ++ Δ)) ((C, w) :: (Θ₁ ++ Θ₂)) (L₁ ++ L₂) := by
  obtain ⟨d, hd, rfl⟩ := h₁
  obtain ⟨e, he, rfl⟩ := h₂
  refine ⟨.tensor d e, ⟨hd, he⟩, ?_⟩
  show d.links ((A, child w .left) :: (Θ₁ ++ Θ₂).take Γ.length) ++
      e.links ((B, child w .right) :: (Θ₁ ++ Θ₂).drop Γ.length) = _
  rw [List.take_left' hl, List.drop_left' hl]

theorem realizable_eta (C : Formula) (v v' : SequentVertex) :
    Realizable [C, C.dual] [(C, v), (C.dual, v')]
      ((Derivation.etaExpansion C).links [(C, v), (C.dual, v')]) :=
  ⟨_, Derivation.etaExpansion_mixFree C, rfl⟩

/-- **A linking realised at the root placement is correct**: it is the linking of a MIX-free
derivation (main's `isCorrectLinking_of_derivation`). -/
theorem Realizable.isCorrectLinking {Γ : List Formula} {L : Links}
    (h : Realizable Γ (rootPlacement Γ 0) L) : IsCorrectLinking Γ L := by
  obtain ⟨d, hd, rfl⟩ := h
  exact isCorrectLinking_of_derivation d hd d.isLinking (LinkEquiv.refl _)

end Realised

/-! ## Step 3: the lower bound, `N!` evaluations -/

section Lower

/-- **The leaves of `tensorPow x n` at `w`**, left to right; those of its dual are at the same
addresses. -/
def powLeaves : Nat → SequentVertex → List SequentVertex
  | 0, w => [w]
  | n + 1, w => child w .left :: powLeaves n (child w .right)

theorem length_powLeaves : ∀ (n : Nat) (w : SequentVertex), (powLeaves n w).length = n + 1
  | 0, _ => rfl
  | n + 1, w => by simp [powLeaves, length_powLeaves n (child w .right)]

theorem powLeaves_ext : ∀ (n : Nat) (w : SequentVertex), ∀ y ∈ powLeaves n w,
    y.1 = w.1 ∧ ∃ ρ : List Branch, y.2 = w.2 ++ ρ
  | 0, w, y, h => by
      rw [powLeaves, List.mem_singleton] at h
      subst h
      exact ⟨rfl, [], by simp⟩
  | n + 1, w, y, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨rfl, [.left], rfl⟩
      · obtain ⟨e₁, ρ, e₂⟩ := powLeaves_ext n (child w .right) y h
        exact ⟨e₁, .right :: ρ, by rw [e₂]; simp [child]⟩

theorem nodup_powLeaves : ∀ (n : Nat) (w : SequentVertex), (powLeaves n w).Nodup
  | 0, _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | n + 1, w => by
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_powLeaves n _⟩
      obtain ⟨-, ρ, e⟩ := powLeaves_ext n (child w .right) _ h
      simp only [child, List.append_assoc, List.singleton_append] at e
      have := List.append_cancel_left e
      simp at this

theorem map_fst_negs (x : Nat) (us : List SequentVertex) :
    (us.map fun u => ((Formula.negAtom x), u)).map Prod.fst =
      List.replicate us.length (.negAtom x) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]

/-- **The tensored `X`'s against `X^⊥`'s at any addresses `us`**: the `i`-th leaf of
`X^{⊗(n+1)}` linked to `us[i]`. -/
theorem realizable_tensorPow (x : Nat) : ∀ (n : Nat) (w : SequentVertex)
    (us : List SequentVertex), us.length = n + 1 →
      Realizable (tensorPow x n :: List.replicate (n + 1) (.negAtom x))
        ((tensorPow x n, w) :: us.map fun u => (.negAtom x, u)) ((powLeaves n w).zip us)
  | 0, w, [u], _ => realizable_ax x w u
  | n + 1, w, u :: us, h =>
      Realizable.tensor (C := tensorPow x (n + 1)) (w := w) (realizable_ax x (child w .left) u)
        (realizable_tensorPow x n (child w .right) us (by simpa using h)) rfl
  | 0, _, [], h => absurd h (by simp)
  | 0, _, _ :: _ :: _, h => absurd h (by simp)
  | _ + 1, _, [], h => absurd h (by simp)

/-- **The `X^⊥`'s parred into `(X^{⊗(n+1)})^⊥`**, at their leaves' addresses. -/
theorem realizable_parPow (x : Nat) : ∀ (n : Nat) (w : SequentVertex) (R : List Formula)
    (Θ : Placement) (L : Links), Θ.map Prod.fst = R →
      Realizable (List.replicate (n + 1) (.negAtom x) ++ R)
        ((powLeaves n w).map (fun u => (.negAtom x, u)) ++ Θ) L →
      Realizable ((tensorPow x n).dual :: R) (((tensorPow x n).dual, w) :: Θ) L
  | 0, _, _, _, _, _, h => h
  | n + 1, w, R, Θ, L, hΘ, h => by
      have h₁ : Realizable (List.replicate (n + 1) (.negAtom x) ++ (R ++ [.negAtom x]))
          ((powLeaves n (child w .right)).map (fun u => (.negAtom x, u)) ++
            (Θ ++ [(.negAtom x, child w .left)])) L := by
        refine h.perm ?_ ?_ ?_
        · rw [← List.append_assoc]
          exact List.perm_append_singleton _ _
        · simp only [List.map_append, map_fst_negs, length_powLeaves, hΘ, List.map_cons,
            List.map_nil]
        · simp only [List.map_append, map_fst_negs, length_powLeaves, hΘ, powLeaves,
            List.map_cons, List.replicate_succ, List.cons_append]
      have h₂ := realizable_parPow x n (child w .right) (R ++ [.negAtom x])
        (Θ ++ [(.negAtom x, child w .left)]) L (by simp [hΘ]) h₁
      refine Realizable.par (h₂.perm ?_ ?_ ?_)
      · exact (List.Perm.swap _ _ _).trans ((List.perm_append_singleton _ _).symm.cons _)
      · simp [hΘ]
      · simp [hΘ]

/-- **The evaluation linking `λ_us`** of `⊢ Γ_{n+1}^⊥, A`: the `i`-th `X` of the `X^{⊗(n+1)}`
inside `Γ_{n+1}^⊥` linked to `us[i]`, an `X^⊥` of `(X^{⊗(n+1)})^⊥`, and `A^⊥` linked to `A` by
the η-expanded identity. -/
def evalLinking (A : Formula) (n : Nat) (us : List SequentVertex) : Links :=
  (powLeaves n (0, [.right, .left])).zip us ++
    (Derivation.etaExpansion A).links [(A, (1, [])), (A.dual, (0, [.right, .right]))]

/-- **Each permutation of the `X^⊥` leaves gives a correct linking**: the evaluation precomposed
with the permutation, realised by a MIX-free derivation. -/
theorem realizable_evalLinking (x : Nat) (A : Formula) (n : Nat) {us : List SequentVertex}
    (hus : us.Perm (powLeaves n (0, [.left]))) :
    Realizable [(testObject x A n).dual, A] (rootPlacement [(testObject x A n).dual, A] 0)
      (evalLinking A n us) := by
  have hl : us.length = n + 1 := by rw [hus.length_eq, length_powLeaves]
  rw [dual_testObject]
  show Realizable _ [(_, (0, [])), (A, (1, []))] _
  refine Realizable.par ?_
  refine realizable_parPow x n (0, [.left]) [.tensor (tensorPow x n) A.dual, A]
    [(.tensor (tensorPow x n) A.dual, (0, [.right])), (A, (1, []))] _ rfl ?_
  have h₅ : Realizable (.tensor (tensorPow x n) A.dual :: (List.replicate (n + 1) (.negAtom x) ++ [A]))
      ((.tensor (tensorPow x n) A.dual, (0, [.right])) ::
        ((us.map fun u => (.negAtom x, u)) ++ [(A, (1, []))])) (evalLinking A n us) :=
    Realizable.tensor (realizable_tensorPow x n (0, [.right, .left]) us hl)
      ((realizable_eta A (1, []) (0, [.right, .right])).perm (List.Perm.swap _ _ _) rfl rfl)
      (by rw [List.length_map, hl, List.length_replicate])
  have h₄ : Realizable (List.replicate (n + 1) (.negAtom x) ++ [.tensor (tensorPow x n) A.dual, A])
      ((us.map fun u => (.negAtom x, u)) ++
        [(.tensor (tensorPow x n) A.dual, (0, [.right])), (A, (1, []))]) (evalLinking A n us) :=
    h₅.perm List.perm_middle
      (by simp only [List.map_append, map_fst_negs, hl, List.map_cons, List.map_nil])
      (by simp only [List.map_cons, List.map_append, map_fst_negs, hl, List.map_nil])
  exact h₄.perm (((hus.map _).symm).append_right _)
    (by simp only [List.map_append, map_fst_negs, length_powLeaves, List.map_cons, List.map_nil])
    (by simp only [List.map_append, map_fst_negs, hl, List.map_cons, List.map_nil])

/-- **In a linking, two pairs with a common end are one pair.** -/
theorem eq_of_common_end : ∀ {L : Links}, (L.flatMap fun e => [e.1, e.2]).Nodup →
    ∀ {p q : SequentVertex × SequentVertex}, p ∈ L → q ∈ L → ∀ {y : SequentVertex},
      (y = p.1 ∨ y = p.2) → (y = q.1 ∨ y = q.2) → p = q
  | [], _, _, _, hp, _, _, _, _ => absurd hp List.not_mem_nil
  | e :: L, h, p, q, hp, hq, y, hyp, hyq => by
      rw [List.flatMap_cons] at h
      obtain ⟨hn₁, hn₂, hn₃⟩ := List.nodup_append.mp h
      have hends : ∀ r ∈ L, ∀ {z}, (z = r.1 ∨ z = r.2) →
          z ∈ L.flatMap fun e => [e.1, e.2] := fun r hr z hz =>
        List.mem_flatMap.mpr ⟨r, hr, by rcases hz with rfl | rfl <;> simp⟩
      have hout : ∀ {z}, (z = e.1 ∨ z = e.2) → z ∉ L.flatMap fun e => [e.1, e.2] :=
        fun hz hm => hn₃ _ (by rcases hz with rfl | rfl <;> simp) _ hm rfl
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (hends q hq' hyq) (hout hyp)
      · exact absurd (hends p hp' hyp) (hout hyq)
      · exact eq_of_common_end hn₂ hp' hq' hyp hyq

theorem mem_of_reorient {L L₀ : Links} (h : Reorient L L₀) {e : SequentVertex × SequentVertex}
    (he : e ∈ L) : e ∈ L₀ ∨ (e.2, e.1) ∈ L₀ := by
  induction h with
  | nil => exact absurd he List.not_mem_nil
  | cons hf _ ih =>
      rcases List.mem_cons.mp he with rfl | he
      · rcases hf with rfl | rfl
        · exact .inl List.mem_cons_self
        · exact .inr List.mem_cons_self
      · rcases ih he with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_of_linkEquiv {L L' : Links} (h : LinkEquiv L L') {e : SequentVertex × SequentVertex}
    (he : e ∈ L) : e ∈ L' ∨ (e.2, e.1) ∈ L' := by
  obtain ⟨L₀, hr, hp⟩ := h
  rcases mem_of_reorient hr he with h | h
  · exact .inl (hp.subset h)
  · exact .inr (hp.subset h)

theorem nodup_ends_of_isLinking {Γ : List Formula} {L : Links} (h : IsLinking Γ L) :
    (L.flatMap fun e => [e.1, e.2]).Nodup :=
  (List.Perm.nodup_iff h).mpr (leafVertices_nodup Γ 0)

/-- **Two permutations give one linking only if they are equal.** -/
theorem evalLinking_inj (x : Nat) (A : Formula) (n : Nat) {us us' : List SequentVertex}
    (hus : us.Perm (powLeaves n (0, [.left]))) (hus' : us'.Perm (powLeaves n (0, [.left])))
    (h : LinkEquiv (evalLinking A n us) (evalLinking A n us')) : us = us' := by
  have hl : us.length = n + 1 := by rw [hus.length_eq, length_powLeaves]
  have hl' : us'.length = n + 1 := by rw [hus'.length_eq, length_powLeaves]
  have hc : (powLeaves n (0, [.right, .left])).length = n + 1 := length_powLeaves _ _
  have hnd := nodup_ends_of_isLinking (realizable_evalLinking x A n hus').isCorrectLinking.linking
  refine List.ext_getElem (by rw [hl, hl']) fun i h₁ h₂ => ?_
  have hi : i < (powLeaves n (0, [.right, .left])).length := by omega
  have hz : i < ((powLeaves n (0, [.right, .left])).zip us).length := by
    rw [List.length_zip, hc, hl]; omega
  have hz' : i < ((powLeaves n (0, [.right, .left])).zip us').length := by
    rw [List.length_zip, hc, hl']; omega
  have hp : ((powLeaves n (0, [.right, .left]))[i], us[i]) ∈ evalLinking A n us := by
    refine List.mem_append_left _ ?_
    have := List.getElem_mem hz
    rwa [List.getElem_zip] at this
  have hq : ((powLeaves n (0, [.right, .left]))[i], us'[i]) ∈ evalLinking A n us' := by
    refine List.mem_append_left _ ?_
    have := List.getElem_mem hz'
    rwa [List.getElem_zip] at this
  rcases mem_of_linkEquiv h hp with hp' | hp'
  · have := eq_of_common_end hnd hp' hq (.inl rfl) (.inl rfl)
    exact (Prod.mk.inj this).2
  · have := eq_of_common_end hnd hp' hq (.inr rfl) (.inl rfl)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj this
    exact e₁.trans e₂

/-- **The G-net of a correct linking**: the erased form of its vehicle. -/
noncomputable def linkNet {Γ : List Formula} {L : Links} (h : IsCorrectLinking Γ L) :
    GNet (rootPlacement Γ 0) :=
  GNet.ofSignTested (rootPlacement_apart Γ 0)
    (isSignTestedArrow_of_definable (vehicle_isDefinableArrow h)).2

theorem linkNet_erasedEquivalent {Γ : List Formula} {L : Links} (h : IsCorrectLinking Γ L) :
    ErasedEquivalent (linkNet h).stars (vehicle Γ L) :=
  GNet.ofSignTested_erasedEquivalent _ _

/-- **Correct linkings give one arrow only when they are one linking**, up to the orientation and
order of their pairs (main's `vehicle_plainSiteEquivalent_iff`, static). -/
theorem linkEquiv_of_linkNet {Γ : List Formula} {L L' : Links} {h : IsCorrectLinking Γ L}
    {h' : IsCorrectLinking Γ L'}
    (e : Quotient.mk (gnetSetoid Γ) (linkNet h) = Quotient.mk (gnetSetoid Γ) (linkNet h')) :
    LinkEquiv L L' := by
  have e₁ : ErasedEquivalent (linkNet h).stars (linkNet h').stars := Quotient.exact e
  have e₂ : ErasedEquivalent (vehicle Γ L) (vehicle Γ L') :=
    ((linkNet_erasedEquivalent h).symm.trans e₁).trans (linkNet_erasedEquivalent h')
  exact (vehicle_plainSiteEquivalent_iff h h').mp (plainSite_of_erasedEquivalent
    (vehicle_isDefinableArrow h).wires (vehicle_isDefinableArrow h').wires e₂)

/-- **Step 3, the lower bound**: `S(Γ_{n+1}, A)` has `(n + 1)!` distinct elements, the
evaluations precomposed with the permutations of the tensored `X`'s. For every atom `X` and every
object `A`. -/
theorem sHom_testObject_lowerBound (x : Nat) (A : Formula) (n : Nat) :
    ∃ f : Fin (fact (n + 1)) → SHom (testObject x A n) A, Function.Injective f := by
  have hM : (allPerms (powLeaves n (0, [.left]))).length = fact (n + 1) := by
    rw [length_allPerms, length_powLeaves]
  obtain ⟨g, hg⟩ := exists_injective_of_nodup (nodup_allPerms (nodup_powLeaves n (0, [.left])))
  let idx : Fin (fact (n + 1)) → Fin (allPerms (powLeaves n (0, [.left]))).length :=
    fun k => ⟨k.val, by rw [hM]; exact k.isLt⟩
  refine ⟨fun k => Quotient.mk _ (linkNet (realizable_evalLinking x A n
      (mem_allPerms.mp (g (idx k)).2)).isCorrectLinking), fun k k' e => ?_⟩
  have h₁ := evalLinking_inj x A n (mem_allPerms.mp (g (idx k)).2)
    (mem_allPerms.mp (g (idx k')).2) (linkEquiv_of_linkNet e)
  have h₂ : idx k = idx k' := hg (Subtype.ext h₁)
  have h₃ : (idx k).val = (idx k').val := congrArg Fin.val h₂
  exact Fin.ext h₃

end Lower

/-! ## Step 4: the upper bound, through the partners of the positive leaves -/

section Upper

/-- **The sign of the leaf at a route**: `true` at a positive atom. -/
def sgnAt (B : Formula) (π : List Branch) : Bool :=
  match B.at? π with
  | some (.atom _) => true
  | _ => false

/-- **The sign of a leaf of `⊢ Γ`.** -/
def leafSign (Γ : List Formula) (y : SequentVertex) : Bool :=
  match Γ[y.1]? with
  | some B => sgnAt B y.2
  | none => false

/-- **The positive and the negative leaves of `⊢ Γ`.** -/
def posLeaves (Γ : List Formula) : List SequentVertex := (leafVertices Γ 0).filter (leafSign Γ)

def negLeaves (Γ : List Formula) : List SequentVertex :=
  (leafVertices Γ 0).filter fun y => !leafSign Γ y

/-- `true` at a positive atom. -/
def isPosAtom : Formula → Bool
  | .atom _ => true
  | _ => false

theorem leafSign_of_isVertex {Γ : List Formula} {y : SequentVertex} {C : Formula}
    (h : IsVertex Γ y C) : leafSign Γ y = isPosAtom C := by
  obtain ⟨B, hB, hC⟩ := h
  unfold leafSign sgnAt
  rw [hB]
  simp only [hC]
  cases C <;> rfl

theorem signs_of_joinsDual {Γ : List Formula} {L : Links} (hd : JoinsDual Γ L)
    {e : SequentVertex × SequentVertex} (he : e ∈ L) : leafSign Γ e.2 = !leafSign Γ e.1 := by
  obtain ⟨C, h₁, hC, h₂⟩ := hd e he
  rw [leafSign_of_isVertex h₁, leafSign_of_isVertex h₂]
  cases C <;> simp_all [Formula.IsAtomic, Formula.dual, isPosAtom]

/-- **Each pair with its positive end first.** -/
def orientPos (Γ : List Formula) (e : SequentVertex × SequentVertex) :
    SequentVertex × SequentVertex :=
  if leafSign Γ e.1 then e else (e.2, e.1)

theorem orientPos_signs {Γ : List Formula} {L : Links} (hd : JoinsDual Γ L)
    {e : SequentVertex × SequentVertex} (he : e ∈ L) :
    leafSign Γ (orientPos Γ e).1 = true ∧ leafSign Γ (orientPos Γ e).2 = false := by
  have hs := signs_of_joinsDual hd he
  unfold orientPos
  split
  · next h => exact ⟨h, by rw [hs, h]; rfl⟩
  · next h =>
      have h' : leafSign Γ e.1 = false := by simpa using h
      show leafSign Γ e.2 = true ∧ leafSign Γ e.1 = false
      exact ⟨by rw [hs, h']; rfl, h'⟩

/-- **The partner of `y`** in a list of pairs: the second end of the first pair with first end
`y`. -/
def partner (M : Links) (y : SequentVertex) : SequentVertex :=
  ((M.find? fun e => e.1 == y).map Prod.snd).getD y

theorem partner_eq : ∀ {M : Links}, (M.map Prod.fst).Nodup →
    ∀ {e : SequentVertex × SequentVertex}, e ∈ M → partner M e.1 = e.2
  | [], _, _, he => absurd he List.not_mem_nil
  | f :: M, h, e, he => by
      obtain ⟨hf, hM⟩ := List.nodup_cons.mp h
      rcases List.mem_cons.mp he with rfl | he'
      · simp [partner]
      · have hne : f.1 ≠ e.1 := fun e' => hf (e' ▸ List.mem_map_of_mem he')
        have hb : (f.1 == e.1) = false := beq_false_of_ne hne
        have ih := partner_eq hM he'
        unfold partner at ih ⊢
        simp only [List.find?_cons, hb]
        exact ih

/-- **The partners of the positive leaves**: a permutation of the negative leaves
(`enc_perm`), which determines the linking (`linkEquiv_of_enc`). -/
def enc (Γ : List Formula) (L : Links) : List SequentVertex :=
  (posLeaves Γ).map (partner (L.map (orientPos Γ)))

/-- **The canonical form of a linking**: each positive leaf with its partner, in order. -/
def canon (Γ : List Formula) (L : Links) : Links :=
  (posLeaves Γ).map fun y => (y, partner (L.map (orientPos Γ)) y)

theorem flatMap_ends_perm : ∀ M : Links,
    (M.flatMap fun e => [e.1, e.2]).Perm (M.map Prod.fst ++ M.map Prod.snd)
  | [] => List.Perm.refl _
  | e :: M => by
      rw [List.flatMap_cons, List.map_cons, List.map_cons]
      exact ((flatMap_ends_perm M).cons e.2).cons e.1 |>.trans
        ((List.perm_middle).symm.cons e.1)

theorem flatMap_ends_orient (Γ : List Formula) : ∀ L : Links,
    ((L.map (orientPos Γ)).flatMap fun e => [e.1, e.2]).Perm (L.flatMap fun e => [e.1, e.2])
  | [] => List.Perm.refl _
  | e :: L => by
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons]
      refine List.Perm.append ?_ (flatMap_ends_orient Γ L)
      unfold orientPos
      split
      · exact List.Perm.refl _
      · exact List.Perm.swap _ _ _

theorem reorient_orientPos (Γ : List Formula) : ∀ L : Links, Reorient L (L.map (orientPos Γ))
  | [] => .nil
  | e :: L => .cons (by unfold orientPos; split <;> simp) (reorient_orientPos Γ L)

section Linking

variable {Γ : List Formula} {L : Links} (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
include hL hd

/-- **The positive ends are the positive leaves**, up to order. -/
theorem map_fst_orientPos_perm : ((L.map (orientPos Γ)).map Prod.fst).Perm (posLeaves Γ) := by
  have h := ((flatMap_ends_perm _).symm.trans (flatMap_ends_orient Γ L)).trans hL
  have h' := h.filter (leafSign Γ)
  have e₁ : ((L.map (orientPos Γ)).map Prod.fst).filter (leafSign Γ) =
      (L.map (orientPos Γ)).map Prod.fst := List.filter_eq_self.mpr fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact (orientPos_signs hd he₀).1
  have e₂ : ((L.map (orientPos Γ)).map Prod.snd).filter (leafSign Γ) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      simp [(orientPos_signs hd he₀).2]
  rw [List.filter_append, e₁, e₂, List.append_nil] at h'
  exact h'

/-- **The negative ends are the negative leaves**, up to order. -/
theorem map_snd_orientPos_perm : ((L.map (orientPos Γ)).map Prod.snd).Perm (negLeaves Γ) := by
  have h := ((flatMap_ends_perm _).symm.trans (flatMap_ends_orient Γ L)).trans hL
  have h' := h.filter (fun y => !leafSign Γ y)
  have e₁ : ((L.map (orientPos Γ)).map Prod.fst).filter (fun y => !leafSign Γ y) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      simp [(orientPos_signs hd he₀).1]
  have e₂ : ((L.map (orientPos Γ)).map Prod.snd).filter (fun y => !leafSign Γ y) =
      (L.map (orientPos Γ)).map Prod.snd := List.filter_eq_self.mpr fun y hy => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    simp [(orientPos_signs hd he₀).2]
  rw [List.filter_append, e₁, e₂, List.nil_append] at h'
  exact h'

theorem nodup_map_fst_orientPos : ((L.map (orientPos Γ)).map Prod.fst).Nodup :=
  (List.Perm.nodup_iff (map_fst_orientPos_perm hL hd)).mpr
    ((leafVertices_nodup Γ 0).sublist List.filter_sublist)

/-- **The partners of the positive leaves are a permutation of the negative leaves.** -/
theorem enc_perm : (enc Γ L).Perm (negLeaves Γ) := by
  have hp := map_fst_orientPos_perm hL hd
  have e : ((L.map (orientPos Γ)).map Prod.fst).map (partner (L.map (orientPos Γ))) =
      (L.map (orientPos Γ)).map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left fun e he => partner_eq (nodup_map_fst_orientPos hL hd) he
  exact ((hp.symm.map _).trans (e ▸ List.Perm.refl _)).trans (map_snd_orientPos_perm hL hd)

/-- **A linking is its canonical form**, up to the orientation and order of its pairs. -/
theorem linkEquiv_canon : LinkEquiv L (canon Γ L) := by
  refine (LinkEquiv.of_reorient (reorient_orientPos Γ L)).trans
    ⟨L.map (orientPos Γ), Reorient.refl _, ?_⟩
  have e : L.map (orientPos Γ) =
      ((L.map (orientPos Γ)).map Prod.fst).map fun y => (y, partner (L.map (orientPos Γ)) y) := by
    rw [List.map_map]
    conv => lhs; rw [← List.map_id (L.map (orientPos Γ))]
    exact List.map_congr_left fun e he => by
      simp [partner_eq (nodup_map_fst_orientPos hL hd) he]
  rw [e]
  exact (map_fst_orientPos_perm hL hd).map _

end Linking

/-- **The partners determine the linking**, up to the orientation and order of its pairs. -/
theorem linkEquiv_of_enc {Γ : List Formula} {L L' : Links} (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) (hL' : IsLinking Γ L') (hd' : JoinsDual Γ L')
    (e : enc Γ L = enc Γ L') : LinkEquiv L L' := by
  have hc : canon Γ L = canon Γ L' :=
    List.map_congr_left fun y hy => by rw [(List.map_inj_left.mp e) y hy]
  exact (linkEquiv_canon hL hd).trans (hc ▸ (linkEquiv_canon hL' hd').symm)

/-- **An arrow of degree `0` is the vehicle of a correct linking**, up to `~E` (main's
`isSignTestedArrow_degree_zero_iff` and `exists_correctLinking`, static). -/
theorem exists_linking_of_degree_zero {Γ : List Formula} (hd : listDefect Γ = 0)
    (N : GNet (rootPlacement Γ 0)) :
    ∃ L, IsCorrectLinking Γ L ∧ ErasedEquivalent N.stars (vehicle Γ L) := by
  have h₀ : degree (rootPlacement Γ 0) = 0 := by rw [degree_rootPlacement]; exact hd
  obtain ⟨-, Φ', hΦ', e⟩ := isSignTestedArrow_degree_zero_iff.mp ⟨GNet.over N, h₀⟩
  obtain ⟨L, hL, hp⟩ := exists_correctLinking hΦ'
  exact ⟨L, hL, e.trans (ErasedEquivalent.of_equivalent hp)⟩

/-- **Step 4, the upper bound, for every sequent of degree `0`**: at most `k!` arrows, `k` the
number of negative leaves. -/
theorem netE_upperBound {Γ : List Formula} (hd : listDefect Γ = 0) :
    ∃ f : NetE Γ → Fin (fact (negLeaves Γ).length), Function.Injective f := by
  have rep : ∀ q : NetE Γ, ∃ N, Quotient.mk (gnetSetoid Γ) N = q := Quotient.exists_rep
  let L : NetE Γ → Links := fun q =>
    Classical.choose (exists_linking_of_degree_zero hd (Classical.choose (rep q)))
  have hLq : ∀ q, IsCorrectLinking Γ (L q) ∧
      ErasedEquivalent (Classical.choose (rep q)).stars (vehicle Γ (L q)) := fun q =>
    Classical.choose_spec (exists_linking_of_degree_zero hd (Classical.choose (rep q)))
  let F : NetE Γ → {s // s ∈ allPerms (negLeaves Γ)} := fun q =>
    ⟨enc Γ (L q), mem_allPerms.mpr (enc_perm (hLq q).1.linking (hLq q).1.dual)⟩
  have hF : Function.Injective F := by
    intro q q' e
    have he : enc Γ (L q) = enc Γ (L q') := congrArg Subtype.val e
    have hle := linkEquiv_of_enc (hLq q).1.linking (hLq q).1.dual (hLq q').1.linking
      (hLq q').1.dual he
    have hv := ErasedEquivalent.of_plainSite
      ((vehicle_plainSiteEquivalent_iff (hLq q).1 (hLq q').1).mpr hle)
    have hn : ErasedEquivalent (Classical.choose (rep q)).stars
        (Classical.choose (rep q')).stars := ((hLq q).2.trans hv).trans (hLq q').2.symm
    rw [← Classical.choose_spec (rep q), ← Classical.choose_spec (rep q')]
    exact Quotient.sound hn
  obtain ⟨g, hg⟩ := exists_injective_fin_of_mem (allPerms (negLeaves Γ))
  have hM : (allPerms (negLeaves Γ)).length = fact (negLeaves Γ).length := length_allPerms _
  refine ⟨fun q => ⟨(g (F q)).val, hM ▸ (g (F q)).isLt⟩, fun q q' e => hF (hg (Fin.ext ?_))⟩
  have e' := congrArg Fin.val e
  simpa using e'

/-! ### Counting the negative leaves -/

/-- **The positive and the negative leaves of a formula.** -/
def posCount : Formula → Nat
  | .atom _ => 1
  | .negAtom _ => 0
  | .tensor a b => posCount a + posCount b
  | .par a b => posCount a + posCount b

def negCount : Formula → Nat
  | .atom _ => 0
  | .negAtom _ => 1
  | .tensor a b => negCount a + negCount b
  | .par a b => negCount a + negCount b

theorem negCount_dual : ∀ C : Formula, negCount C.dual = posCount C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by simp only [Formula.dual, negCount, posCount, negCount_dual a, negCount_dual b]
  | .par a b => by simp only [Formula.dual, negCount, posCount, negCount_dual a, negCount_dual b]

theorem posCount_dual : ∀ C : Formula, posCount C.dual = negCount C
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by simp only [Formula.dual, negCount, posCount, posCount_dual a, posCount_dual b]
  | .par a b => by simp only [Formula.dual, negCount, posCount, posCount_dual a, posCount_dual b]

theorem length_filter_routes : ∀ B : Formula,
    ((routes B).filter fun π => !sgnAt B π).length = negCount B
  | .atom _ => rfl
  | .negAtom _ => rfl
  | .tensor a b => by
      simp only [routes, List.filter_append, List.filter_map, List.length_append, List.length_map,
        negCount]
      rw [← length_filter_routes a, ← length_filter_routes b]
      rfl
  | .par a b => by
      simp only [routes, List.filter_append, List.filter_map, List.length_append, List.length_map,
        negCount]
      rw [← length_filter_routes a, ← length_filter_routes b]
      rfl

theorem length_negLeaves_pair (C P : Formula) :
    (negLeaves [C, P]).length = negCount C + negCount P := by
  simp only [negLeaves, leafVertices, List.append_nil, List.filter_append, List.filter_map,
    List.length_append, List.length_map]
  rw [← length_filter_routes C, ← length_filter_routes P]
  rfl

theorem posCount_tensorPow (x : Nat) : ∀ n, posCount (tensorPow x n) = n + 1
  | 0 => rfl
  | n + 1 => by simp only [tensorPow, posCount, posCount_tensorPow x n]; omega

theorem negCount_tensorPow (x : Nat) : ∀ n, negCount (tensorPow x n) = 0
  | 0 => rfl
  | n + 1 => by simp only [tensorPow, negCount, negCount_tensorPow x n]

/-- **`⊢ Γ_{n+1}^⊥, P` has `(n + 1) + pos(A) + neg(P)` negative leaves.** -/
theorem length_negLeaves_testObject (x : Nat) (A P : Formula) (n : Nat) :
    (negLeaves [(testObject x A n).dual, P]).length = n + 1 + (posCount A + negCount P) := by
  rw [length_negLeaves_pair, dual_testObject]
  simp only [negCount, negCount_dual, negCount_tensorPow, posCount_tensorPow]
  omega

/-- **Step 4 for the test objects**: `|S(Γ_{n+1}, P)| ≤ (n + 1 + m)!`, `m = pos(A) + neg(P)`,
when `c(P) = c(A)`. -/
theorem sHom_testObject_upperBound (x : Nat) {A P : Formula} (hc : charge P = charge A)
    (n : Nat) :
    ∃ g : SHom (testObject x A n) P → Fin (fact (n + 1 + (posCount A + negCount P))),
      Function.Injective g := by
  have h := netE_upperBound (listDefect_testObject x A n hc)
  rwa [length_negLeaves_testObject] at h

end Upper

/-! ## Theorem 1 and its corollaries -/

section Theorem

/-- **Q's Theorem 1**: if `S(A, P) ≠ ∅` and `S(P, A) ≠ ∅`, then for every atom `X` and all large
`N = n + 1`, no map `S(Γ_N, A) × S(Γ_N, A) → S(Γ_N, P)` is injective, that is
`|S(Γ_N, P)| < |S(Γ_N, A)|²`. Static: no composition and no `hMGU`. -/
theorem theorem1 (x : Nat) {A P : Formula} (hAP : Nonempty (SHom A P))
    (hPA : Nonempty (SHom P A)) :
    ∃ n₀, ∀ n, n₀ ≤ n →
      ¬ ∃ f : SHom (testObject x A n) A × SHom (testObject x A n) A → SHom (testObject x A n) P,
        Function.Injective f := by
  have hc := charge_eq_of_sHom hAP hPA
  obtain ⟨N₀, hN₀⟩ := exists_fact_add_lt_sq (posCount A + negCount P)
  refine ⟨N₀, fun n hn => ?_⟩
  exact not_injective_sq (sHom_testObject_lowerBound x A n)
    (sHom_testObject_upperBound x hc n) (hN₀ (n + 1) (by omega))

/-- **The counts of Theorem 1**: for `c(P) = c(A)`, `|S(Γ_{n+1}, A)| ≥ (n + 1)!`,
`|S(Γ_{n+1}, P)| ≤ (n + 1 + m)!` with `m = pos(A) + neg(P)`, and `(N + m)! < N!²` for all large
`N`. -/
theorem theorem1_counts (x : Nat) {A P : Formula} (hc : charge P = charge A) (n : Nat) :
    (∃ f : Fin (fact (n + 1)) → SHom (testObject x A n) A, Function.Injective f) ∧
      (∃ g : SHom (testObject x A n) P → Fin (fact (n + 1 + (posCount A + negCount P))),
        Function.Injective g) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → fact (N + (posCount A + negCount P)) < fact N * fact N :=
  ⟨sHom_testObject_lowerBound x A n, sHom_testObject_upperBound x hc n,
    exists_fact_add_lt_sq _⟩

/-- **(a), with no composition**: for no `A` and `P` is there, for every object `B`, a surjection
`S(B, P) → S(B, A) × S(B, A)`, whatever the maps. In particular no bijections, natural or not. -/
theorem no_surjective_pairing (A P : Formula) :
    ¬ ∀ B : Formula, ∃ Φ : SHom B P → SHom B A × SHom B A, Function.Surjective Φ := by
  intro h
  obtain ⟨idA⟩ := sHom_self_nonempty A
  obtain ⟨idP⟩ := sHom_self_nonempty P
  obtain ⟨ΦA, hΦA⟩ := h A
  have hAP : Nonempty (SHom A P) := ⟨Classical.choose (hΦA (idA, idA))⟩
  obtain ⟨ΦP, -⟩ := h P
  have hPA : Nonempty (SHom P A) := ⟨(ΦP idP).1⟩
  obtain ⟨n₀, hn₀⟩ := theorem1 0 hAP hPA
  obtain ⟨Φ, hΦ⟩ := h (testObject 0 A n₀)
  refine hn₀ n₀ (Nat.le_refl _) ⟨fun pr => Classical.choose (hΦ pr), fun pr pr' e => ?_⟩
  rw [← Classical.choose_spec (hΦ pr), ← Classical.choose_spec (hΦ pr')]
  exact congrArg Φ e

/-- **The composite `g ∘ f`** of `f : B → P` and `g : P → A`: main's `netCompE`, the wired cut
along `P`. -/
noncomputable def sComp (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {B P A : Formula} (f : SHom B P) (g : SHom P A) : SHom B A :=
  netCompE hMGU P (Ψ₁ := []) (Ψ₂ := [A]) (Δ₁ := [B.dual]) (Δ₂ := []) g f

/-- **(a), as stated, with the model's composition**: for no `A` is there an object `P` with
`π₁, π₂ : P → A` making `f ↦ (π₁ ∘ f, π₂ ∘ f)` a bijection `S(B, P) → S(B, A)²` for every `B`.
`hMGU` is needed to define the composition only; the proof does not use it. -/
theorem no_binary_product
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (A : Formula) :
    ¬ ∃ (P : Formula) (π₁ π₂ : SHom P A), ∀ B : Formula,
      Function.Injective (fun f : SHom B P => (sComp hMGU f π₁, sComp hMGU f π₂)) ∧
        Function.Surjective (fun f : SHom B P => (sComp hMGU f π₁, sComp hMGU f π₂)) := by
  rintro ⟨P, π₁, π₂, h⟩
  exact no_surjective_pairing A P fun B => ⟨_, (h B).2⟩

/-- **(b)**: for an atom `X`, no object `P` has bijections `S(B, P) ≅ S(B, X) × S(B, X)` for every
`B`, natural or not; so no object represents `S(−, X) × S(−, X)`. -/
theorem not_representable_sq (i : Nat) :
    ¬ ∃ P : Formula, ∀ B : Formula,
      ∃ Φ : SHom B P → SHom B (.atom i) × SHom B (.atom i),
        Function.Injective Φ ∧ Function.Surjective Φ := by
  rintro ⟨P, h⟩
  exact no_surjective_pairing (.atom i) P fun B =>
    let ⟨Φ, hΦ⟩ := h B
    ⟨Φ, hΦ.2⟩

end Theorem

end TranscendentalSyntax.MLL.R00Obstructions
