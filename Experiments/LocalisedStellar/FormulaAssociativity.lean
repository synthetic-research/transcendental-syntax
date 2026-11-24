import Experiments.LocalisedStellar.BlockDecomposition

/-!
# The localised stellar model: associativity on formulas

The local par and the tensor are associative on the interpretations of formulas, in the localised
stellar model ((V0) in #58, C3), under the library's assumption on unification (`hMGU`). On
arbitrary behaviours they are not (`par_not_assoc`, `tensor_not_assoc`, in
`LocalisedStellar.Associativity`). Like the rest of the model, this is an experimental alternative
in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction
in the main library.

**What it proves.** Under `hMGU`:
- *All bracketings agree* (`iterPar_eq_of_placement_eq`): two bracketings of one apart placement
  have the same iterated par, for any positive number of formulas (a bracketing has a leaf).
- *A sequent is an iterated par* (`sequent_eq_iterPar`, `exists_sequent_eq_iterPar`): the n-ary
  interpretation of a nonempty sequent is the iterated local par along every bracketing of its root
  placement.
  ```lean
  theorem sequent_eq_iterPar
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {Γ : List Formula} {b : Bracketing} (hb : b.placement = rootPlacement Γ 0) :
      sequent Γ = b.iterPar
  ```
- *Three formulas at any apart addresses* (`par_assoc_apart`, `tensor_assoc_apart`).
  ```lean
  theorem par_assoc_apart
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {C₁ C₂ C₃ : Formula} {w₁ w₂ w₃ : SequentVertex}
      (h : PlacedApart [(C₁, w₁), (C₂, w₂), (C₃, w₃)]) :
      par (formulaSites C₁ w₁) (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃)) (interp C₁ w₁)
          (par (formulaSites C₂ w₂) (formulaSites C₃ w₃) (interp C₂ w₂) (interp C₃ w₃)) =
        par (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃)
          (par (formulaSites C₁ w₁) (formulaSites C₂ w₂) (interp C₁ w₁) (interp C₂ w₂))
          (interp C₃ w₃)
  ```

**The proof** (#58 issuecomment-7127004433 and issuecomment-7129265830). The interpretation of the
placement is the iterated par of each bracketing (`placed_eq_iterPar`). The tensor is by duality: a
local tensor of closed operands is the negation of the local par of their negations
(`tensor_eq_neg_par`), tensors and pars are closed (`neg_neg_tensor`, `neg_neg_par`), and the
negation of a formula's interpretation is the interpretation of its dual at the same sites
(`interp_dual`).

**What it does not say.** The theorems are about the interpretations of formulas, at apart
addresses, and say nothing of other behaviours: the third operand of the counterexamples of
`LocalisedStellar.Associativity`, `{∅}^⊥⊥` for the tensor and its negation for the par, is not the
interpretation of a formula. The proof uses facts about formulas that it does not claim of other
behaviours, among them that the star partitions of members and tests are orthogonal to witness
partitions, the sign normal form, and that every placement has a test. Why formulas associate when
other behaviours do not is not said.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Items 6–8 [H1, H2]: relative negation, the tensor and the local par, and the interpretation of
  formulas.
- Item 9: the n-ary interpretation of sequents, at the root placement.
Items 1, 2, 4 and 5 enter through the block decomposition, with `hMGU`. Items 3 and 10 (the
selection and the vehicles) are not used here.

**Changes from the research proofs.** The statements are those of the probes, under the same names.
The proofs of `par_assoc_apart` and `tensor_assoc_apart` are shorter, through
`iterPar_eq_of_placement_eq`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units. Not ES2022's Prop 5.17(2),
the associativity of the tensor, nor Def 6.2's iterated ⅋, as printed.

**Not here.** The three-formula results at the root, which are the instances at `(0, [])`, `(1, [])`
and `(2, [])`. Statements of the research probes `Probe/BlockAssociativity.lean`,
`Probe/TensorAssociativity.lean` (its duality) and `Probe/SequentHoldsSite.lean` (its
`rootPlacement_ne_nil`), of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The iterated pars of one placement agree -/

section Bracketings

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **All bracketings of one apart placement have the same iterated par**: the local par of the
interpretations of formulas is associative at any apart addresses, for any positive number of
formulas (a bracketing has a leaf). -/
theorem iterPar_eq_of_placement_eq {b b' : Bracketing} (hap : PlacedApart b.placement)
    (h : b.placement = b'.placement) : b.iterPar = b'.iterPar := by
  rw [← placed_eq_iterPar hMGU b hap, ← placed_eq_iterPar hMGU b' (h ▸ hap), h]

include hMGU in
/-- **The interpretation of a sequent is the iterated par of any bracketing of its root placement.**
-/
theorem sequent_eq_iterPar {Γ : List Formula} {b : Bracketing}
    (hb : b.placement = rootPlacement Γ 0) : sequent Γ = b.iterPar := by
  rw [show sequent Γ = placed (rootPlacement Γ 0) from rfl, ← hb]
  exact placed_eq_iterPar hMGU b (hb ▸ rootPlacement_apart Γ 0)

/-- **The root placement of a nonempty sequent is nonempty.** -/
theorem rootPlacement_ne_nil {Γ : List Formula} (hne : Γ ≠ []) (k : Nat) :
    rootPlacement Γ k ≠ [] := by
  cases Γ with
  | nil => exact absurd rfl hne
  | cons C Γ => simp [rootPlacement]

include hMGU in
/-- **Every nonempty sequent is an iterated par**: its interpretation is the iterated par of a
bracketing of its root placement, and there is one (`exists_bracketing`). -/
theorem exists_sequent_eq_iterPar {Γ : List Formula} (hne : Γ ≠ []) :
    ∃ b : Bracketing, b.placement = rootPlacement Γ 0 ∧ sequent Γ = b.iterPar :=
  let ⟨b, hb⟩ := exists_bracketing (rootPlacement_ne_nil hne 0)
  ⟨b, hb, sequent_eq_iterPar hMGU hb⟩

end Bracketings

/-! ## Tensors and pars of closed operands -/

section Duality

/-- **A local tensor is closed** at its sites. -/
theorem neg_neg_tensor (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    neg (sitesUnion L₁ L₂) (neg (sitesUnion L₁ L₂) (tensor L₁ L₂ A B)) = tensor L₁ L₂ A B :=
  neg_neg_neg _ _ fun _ h => h.1

/-- **A local par is closed** at its sites. -/
theorem neg_neg_par (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    neg (sitesUnion L₁ L₂) (neg (sitesUnion L₁ L₂) (par L₁ L₂ A B)) = par L₁ L₂ A B :=
  neg_neg_neg _ _ fun _ h => h.1

/-- **Duality: the local tensor of closed operands is the negation of the local par of their
negations.** -/
theorem tensor_eq_neg_par {L₁ L₂ : StableSite → Prop} {A B : PreBehaviour signature}
    (hA : neg L₁ (neg L₁ A) = A) (hB : neg L₂ (neg L₂ B) = B) :
    tensor L₁ L₂ A B = neg (sitesUnion L₁ L₂) (par L₁ L₂ (neg L₁ A) (neg L₂ B)) := by
  show tensor L₁ L₂ A B = neg (sitesUnion L₁ L₂)
    (neg (sitesUnion L₁ L₂) (tensor L₁ L₂ (neg L₁ (neg L₁ A)) (neg L₂ (neg L₂ B))))
  rw [hA, hB, neg_neg_tensor]

end Duality

/-! ## Three formulas at apart addresses -/

section Three

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The local par is associative on the interpretations of formulas at any apart addresses**,
under `hMGU`: the two bracketings of three formulas. -/
theorem par_assoc_apart {C₁ C₂ C₃ : Formula} {w₁ w₂ w₃ : SequentVertex}
    (h : PlacedApart [(C₁, w₁), (C₂, w₂), (C₃, w₃)]) :
    par (formulaSites C₁ w₁) (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃)) (interp C₁ w₁)
        (par (formulaSites C₂ w₂) (formulaSites C₃ w₃) (interp C₂ w₂) (interp C₃ w₃)) =
      par (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃)
        (par (formulaSites C₁ w₁) (formulaSites C₂ w₂) (interp C₁ w₁) (interp C₂ w₂))
        (interp C₃ w₃) :=
  iterPar_eq_of_placement_eq hMGU
    (b := .node (.leaf C₁ w₁) (.node (.leaf C₂ w₂) (.leaf C₃ w₃)))
    (b' := .node (.node (.leaf C₁ w₁) (.leaf C₂ w₂)) (.leaf C₃ w₃)) h rfl

include hMGU in
/-- **The local tensor is associative on the interpretations of formulas at any apart addresses**,
under `hMGU`: by duality with `par_assoc_apart` for the duals, which are at the same sites. -/
theorem tensor_assoc_apart {C₁ C₂ C₃ : Formula} {w₁ w₂ w₃ : SequentVertex}
    (h : PlacedApart [(C₁, w₁), (C₂, w₂), (C₃, w₃)]) :
    tensor (formulaSites C₁ w₁) (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃))
        (interp C₁ w₁) (tensor (formulaSites C₂ w₂) (formulaSites C₃ w₃) (interp C₂ w₂)
          (interp C₃ w₃)) =
      tensor (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃)
        (tensor (formulaSites C₁ w₁) (formulaSites C₂ w₂) (interp C₁ w₁) (interp C₂ w₂))
        (interp C₃ w₃) := by
  have h' : PlacedApart [(C₁.dual, w₁), (C₂.dual, w₂), (C₃.dual, w₃)] :=
    placedApart_of_snd_sublist (Θ := [(C₁, w₁), (C₂, w₂), (C₃, w₃)]) (List.Sublist.refl _) h
  have hd := par_assoc_apart hMGU h'
  simp only [formulaSites_dual, interp_dual] at hd
  have hL : sitesUnion (formulaSites C₁ w₁) (sitesUnion (formulaSites C₂ w₂) (formulaSites C₃ w₃)) =
      sitesUnion (sitesUnion (formulaSites C₁ w₁) (formulaSites C₂ w₂)) (formulaSites C₃ w₃) :=
    funext fun _ => propext or_assoc.symm
  rw [tensor_eq_neg_par (neg_neg_interp C₁ _) (neg_neg_tensor _ _ _ _),
    tensor_eq_neg_par (neg_neg_interp C₂ _) (neg_neg_interp C₃ _), neg_neg_par,
    tensor_eq_neg_par (neg_neg_tensor _ _ _ _) (neg_neg_interp C₃ _),
    tensor_eq_neg_par (neg_neg_interp C₁ _) (neg_neg_interp C₂ _), neg_neg_par, ← hL]
  exact congrArg _ hd

end Three

end TranscendentalSyntax.MLL.LocalisedStellar
