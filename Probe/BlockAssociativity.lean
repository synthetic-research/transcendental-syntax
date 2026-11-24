import Probe.BlockFactsBridge
import Probe.AssocLeft
import Probe.TensorAssociativity

/-!
# Probe (research only, #58 C3): the n-ary par is the iterated par, for every bracketing

Stage A4 of the block-decomposition probes (branch `research/c3-v0-formula-associativity`). For
every bracketing `b` (`Probe.Bracketing`) of an apart placement, under `hMGU` alone (no block-fact
hypothesis is left): `placed b.placement = b.iterPar` (`placed_eq_iterPar`), the n-ary
interpretation of the placement is the iterated local par along the bracketing. By induction on the
bracketing: a leaf is one formula (`Bracketing.placed_leaf`); at a node, the induction hypotheses
give track B's block facts of the two sides (`placedBlockFacts_of_placed`), and
`block_decomposition` composes them.

- **All bracketings agree** (`iterPar_eq_of_placement_eq`): two bracketings of one apart placement
  have the same iterated par, so the local par of the interpretations of formulas is associative at
  any apart addresses, for any number of formulas.
- **The root form** (`sequent_eq_iterPar`): for a sequent `Γ` and a bracketing of its root
  placement, `⟦⊢ Γ⟧ᵒ` is the iterated par along the bracketing. Every nonempty sequent has a
  bracketing (`exists_bracketing`), so `⟦⊢ Γ⟧ᵒ` is an iterated par (`exists_sequent_eq_iterPar`).
- **Three formulas at arbitrary apart addresses** (`par_assoc_apart`, `tensor_assoc_apart`), the
  tensor by duality as in `tensor_assoc`. The three-formula results at the root (stages F5–F7 and
  the tensor) are instances (`par_assoc_root`, `tensor_assoc_root`, `sequent_eq_rootRight'`,
  `sequent_eq_rootLeft'`, which follow from the bracketing form).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL formulas
without units; `hMGU` is the only hypothesis beyond the placements.
-/

namespace TranscendentalSyntax.MLL.ProbeBlockDecomposition

open SourceStellar LocalisedStellar
open LocalisedStellar.BlockFacts (Bracketing placedApart_append_left placedApart_append_right)
open ProbeFormulaAssociativity (rootPlacement_ne_nil neg_neg_tensor neg_neg_par tensor_eq_neg_par)

/-! ## The block decomposition, for every bracketing -/

section Decomposition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **Stage A4: the interpretation of an apart placement is the iterated par of any bracketing of
it**, under `hMGU` alone. By induction on the bracketing. -/
theorem placed_eq_iterPar : ∀ b : Bracketing, PlacedApart b.placement →
    placed b.placement = b.iterPar
  | .leaf C w, _ => BlockFacts.Bracketing.placed_leaf C w
  | .node l r, hap => by
      have hl := placedApart_append_left (Θ₁ := l.placement) (Θ₂ := r.placement) hap
      have hr := placedApart_append_right (Θ₁ := l.placement) (Θ₂ := r.placement) hap
      have el := placed_eq_iterPar l hl
      have er := placed_eq_iterPar r hr
      have e := block_decomposition hMGU hap (placedBlockFacts_of_placed l hl el)
        (placedBlockFacts_of_placed r hr er)
      rw [el, er, ← l.sites_eq_placedSites, ← r.sites_eq_placedSites] at e
      exact e

include hMGU in
/-- **All bracketings of one apart placement have the same iterated par**: the local par of the
interpretations of formulas is associative at any apart addresses, whatever the bracketing. -/
theorem iterPar_eq_of_placement_eq {b b' : Bracketing} (hap : PlacedApart b.placement)
    (h : b.placement = b'.placement) : b.iterPar = b'.iterPar := by
  rw [← placed_eq_iterPar hMGU b hap, ← placed_eq_iterPar hMGU b' (h ▸ hap), h]

end Decomposition

/-! ## The root form -/

section Root

/-- **Every nonempty placement has a bracketing**: its right-nested one. -/
theorem exists_bracketing : ∀ {Θ : Placement}, Θ ≠ [] → ∃ b : Bracketing, b.placement = Θ
  | [], h => absurd rfl h
  | [(C, w)], _ => ⟨.leaf C w, rfl⟩
  | (C, w) :: c' :: Θ, _ => by
      obtain ⟨b, hb⟩ := exists_bracketing (Θ := c' :: Θ) (List.cons_ne_nil _ _)
      exact ⟨.node (.leaf C w) b, by
        show [(C, w)] ++ b.placement = _
        rw [hb]
        rfl⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The root form of A4**: for a sequent `Γ` and a bracketing of its root placement, `⟦⊢ Γ⟧ᵒ` is
the iterated par along the bracketing, under `hMGU` alone. -/
theorem sequent_eq_iterPar {Γ : List Formula} {b : Bracketing}
    (hb : b.placement = rootPlacement Γ 0) : sequent Γ = b.iterPar := by
  rw [show sequent Γ = placed (rootPlacement Γ 0) from rfl, ← hb]
  exact placed_eq_iterPar hMGU b (hb ▸ rootPlacement_apart Γ 0)

include hMGU in
/-- **Every nonempty sequent is an iterated par**: its interpretation, along any bracketing of its
root placement; there is one (`exists_bracketing`). -/
theorem exists_sequent_eq_iterPar {Γ : List Formula} (hne : Γ ≠ []) :
    ∃ b : Bracketing, b.placement = rootPlacement Γ 0 ∧ sequent Γ = b.iterPar :=
  let ⟨b, hb⟩ := exists_bracketing (rootPlacement_ne_nil hne 0)
  ⟨b, hb, sequent_eq_iterPar hMGU hb⟩

end Root

/-! ## Three formulas at arbitrary apart addresses -/

section Three

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The local par is associative on the interpretations of formulas at any apart addresses**:
the right-nested and the left-nested bracketings of three formulas. -/
theorem par_assoc_apart {C₁ C₂ C₃ : Formula} {w₁ w₂ w₃ : SequentVertex}
    (h : PlacedApart [(C₁, w₁), (C₂, w₂), (C₃, w₃)]) :
    par (formulaSites C₁ w₁) (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃)) (interp C₁ w₁)
        (par (formulaSites C₂ w₂) (formulaSites C₃ w₃) (interp C₂ w₂) (interp C₃ w₃)) =
      par (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃)
        (par (formulaSites C₁ w₁) (formulaSites C₂ w₂) (interp C₁ w₁) (interp C₂ w₂))
        (interp C₃ w₃) := by
  have eR := placed_eq_iterPar hMGU
    (.node (.leaf C₁ w₁) (.node (.leaf C₂ w₂) (.leaf C₃ w₃))) h
  have eL := placed_eq_iterPar hMGU
    (.node (.node (.leaf C₁ w₁) (.leaf C₂ w₂)) (.leaf C₃ w₃)) h
  exact eR.symm.trans eL

include hMGU in
/-- **The local tensor is associative on the interpretations of formulas at any apart
addresses**, by duality with `par_assoc_apart` for the duals, which lie at the same sites. -/
theorem tensor_assoc_apart {C₁ C₂ C₃ : Formula} {w₁ w₂ w₃ : SequentVertex}
    (h : PlacedApart [(C₁, w₁), (C₂, w₂), (C₃, w₃)]) :
    tensor (formulaSites C₁ w₁) (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃))
        (interp C₁ w₁) (tensor (formulaSites C₂ w₂) (formulaSites C₃ w₃) (interp C₂ w₂)
          (interp C₃ w₃)) =
      tensor (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃)
        (tensor (formulaSites C₁ w₁) (formulaSites C₂ w₂) (interp C₁ w₁) (interp C₂ w₂))
        (interp C₃ w₃) := by
  have h' : PlacedApart [(C₁.dual, w₁), (C₂.dual, w₂), (C₃.dual, w₃)] := by
    simp only [PlacedApart, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at h ⊢
    exact ⟨h.1, h.2⟩
  have h7 := par_assoc_apart hMGU h'
  simp only [formulaSites_dual, interp_dual] at h7
  have eR : tensor (formulaSites C₁ w₁) (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃))
        (interp C₁ w₁) (tensor (formulaSites C₂ w₂) (formulaSites C₃ w₃) (interp C₂ w₂)
          (interp C₃ w₃)) =
      neg (sitesUnion (formulaSites C₁ w₁)
          (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃)))
        (par (formulaSites C₁ w₁) (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃))
          (tests C₁ w₁) (par (formulaSites C₂ w₂) (formulaSites C₃ w₃) (tests C₂ w₂)
            (tests C₃ w₃))) := by
    rw [tensor_eq_neg_par (neg_neg_interp C₁ _) (neg_neg_tensor _ _ _ _),
      tensor_eq_neg_par (neg_neg_interp C₂ _) (neg_neg_interp C₃ _), neg_neg_par]
    rfl
  have eL : tensor (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃)
        (tensor (formulaSites C₁ w₁) (formulaSites C₂ w₂) (interp C₁ w₁) (interp C₂ w₂))
        (interp C₃ w₃) =
      neg (sitesUnion (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃))
        (par (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃)
          (par (formulaSites C₁ w₁) (formulaSites C₂ w₂) (tests C₁ w₁) (tests C₂ w₂))
          (tests C₃ w₃)) := by
    rw [tensor_eq_neg_par (neg_neg_tensor _ _ _ _) (neg_neg_interp C₃ _),
      tensor_eq_neg_par (neg_neg_interp C₁ _) (neg_neg_interp C₂ _), neg_neg_par]
    rfl
  have hL : sitesUnion (formulaSites C₁ w₁) (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃)) =
      sitesUnion (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃) :=
    funext fun _ => propext or_assoc.symm
  rw [eR, eL, h7, hL]

end Three

/-! ## The three-formula results at the root are instances -/

section Instances

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The root placement of a three-formula sequent is apart.** -/
theorem placedApart_root (C₁ C₂ C₃ : Formula) :
    PlacedApart [(C₁, ((0 : Nat), ([] : List _))), (C₂, (1, [])), (C₃, (2, []))] :=
  rootPlacement_apart [C₁, C₂, C₃] 0

include hMGU in
/-- **The root par associativity (`par_assoc`) is an instance** of `par_assoc_apart`. -/
theorem par_assoc_root (C₁ C₂ C₃ : Formula) :
    par (formulaSites C₁ (0, [])) (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])))
        (interp C₁ (0, [])) (par (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))
          (interp C₂ (1, [])) (interp C₃ (2, []))) =
      par (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))) (formulaSites C₃ (2, []))
        (par (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (interp C₁ (0, []))
          (interp C₂ (1, []))) (interp C₃ (2, [])) :=
  par_assoc_apart hMGU (placedApart_root C₁ C₂ C₃)

include hMGU in
/-- **The root tensor associativity (`tensor_assoc`) is an instance** of `tensor_assoc_apart`. -/
theorem tensor_assoc_root (C₁ C₂ C₃ : Formula) :
    tensor (formulaSites C₁ (0, []))
        (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, []))) (interp C₁ (0, []))
        (tensor (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (interp C₂ (1, []))
          (interp C₃ (2, []))) =
      tensor (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])))
          (formulaSites C₃ (2, []))
        (tensor (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (interp C₁ (0, []))
          (interp C₂ (1, []))) (interp C₃ (2, [])) :=
  tensor_assoc_apart hMGU (placedApart_root C₁ C₂ C₃)

include hMGU in
/-- **The right bracketing (`sequent_eq_rootRight`) is an instance** of the root form: the
right-nested bracketing of the root placement. -/
theorem sequent_eq_rootRight' (C₁ C₂ C₃ : Formula) :
    sequent [C₁, C₂, C₃] = LocalisedStellar.RelocPar.rootRight C₁ C₂ C₃ :=
  sequent_eq_iterPar hMGU (b := .node (.leaf C₁ (0, [])) (.node (.leaf C₂ (1, []))
    (.leaf C₃ (2, [])))) rfl

include hMGU in
/-- **The left bracketing (`sequent_eq_rootLeft`) is an instance** of the root form: the
left-nested bracketing of the root placement. -/
theorem sequent_eq_rootLeft' (C₁ C₂ C₃ : Formula) :
    sequent [C₁, C₂, C₃] = LocalisedStellar.RelocPar.rootLeft C₁ C₂ C₃ :=
  sequent_eq_iterPar hMGU (b := .node (.node (.leaf C₁ (0, [])) (.leaf C₂ (1, [])))
    (.leaf C₃ (2, []))) rfl

end Instances

end TranscendentalSyntax.MLL.ProbeBlockDecomposition
