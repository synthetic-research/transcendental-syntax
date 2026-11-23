import TranscendentalSyntax.Behaviours
import TranscendentalSyntax.ExecutionUnion

/-!
# The multiplicative connectives on behaviours

ES2022 §5.2 (Defs 5.14–5.18, Prop 5.17) and thesis §§69.33–69.40 build the multiplicative
connectives on behaviours, for an orthogonality relation: the tensor of disjoint behaviours
is the biorthogonal of their pre-tensor, and the par and the linear implication are defined
from it by orthogonals. This module states them for any relation `O`, as `Behaviours`
states orthogonals and behaviours.

- **Disjointness** (ES2022 Def 5.14, thesis §69.33, `PreBehaviour.Disjoint`). ES2022 asks
  that no variable be shared by members (Def 3.15), and the thesis that no ray be (§64.7).
  Both then remark (ES2022 after Def 5.14, thesis §69.34) that there is no path from one
  member to the other in their dependency graph. A condition on shared variables misses
  links between ground rays (#282, #283), and §64.7 is not formalised, so this module states
  the remark instead: no ray of a member of `A` is dual to a ray of a member of `B`
  (`RawConstellation.NoLinkAcross`), which is what a path from one to the other needs.
  This is a strictly stronger replacement for ES2022's printed condition, not a
  formalisation of Def 3.15's set: `[+c]` and `[−c]` share no variable, yet they are
  linked. By hand, it is the thesis's condition, under the repository's reading of §64.7:
  a link across puts its rays in the shared set, and without one no path crosses.
- **The pre-tensor** (ES2022 Def 5.15, thesis §69.35, `PreBehaviour.pretensor`): the unions
  `Φ₁ ⊎ Φ₂` of a member of `A` and a member of `B`.
- **The tensor** (ES2022 Def 5.16, thesis §69.36, `PreBehaviour.tensor`): the biorthogonal
  of the pre-tensor.
- **The par and the linear implication** (ES2022 Def 5.18, thesis §69.40,
  `PreBehaviour.par`, `PreBehaviour.limp`): `A ⅋ B = (A^⊥ ⊗ B^⊥)^⊥` and `A ⊸ B = A^⊥ ⅋ B`.
- **They are behaviours** (`PreBehaviour.tensor_isBehaviour`, `PreBehaviour.par_isBehaviour`,
  `PreBehaviour.limp_isBehaviour`), and, for a symmetric relation, the pre-tensor lies in
  the tensor (`PreBehaviour.pretensor_subset_tensor`).
- **The tensor is commutative** (ES2022 Prop 5.17(1), thesis §69.38,
  `PreBehaviour.tensor_comm`) when the relation does not see presentations
  (`PresentationInvariant`). `Φ₁ ⊎ Φ₂` and `Φ₂ ⊎ Φ₁` are equivalent presentations (#174),
  not equal raw constellations, so the printed appeal to the commutativity of multiset union
  becomes this invariance. `⊥^fin` and `⊥^1` have it, both on sets of entries and counting
  classes (`presentationInvariant_orthogonalFin`, `presentationInvariant_orthogonalOne`,
  `presentationInvariant_orthogonalFinClasses`, `presentationInvariant_orthogonalOneClasses`).
- **The tensor is associative** (ES2022 Prop 5.17(2), thesis §69.38,
  `PreBehaviour.tensor_assoc`) for a symmetric relation that does not see presentations and
  depends on the union only (`UnionInvariant`): `O (X ⊎ Y) Z ↔ O X (Y ⊎ Z)`. `⊥^fin` and `⊥^1`
  are such relations, on sets of entries and counting classes (`unionInvariant_orthogonalFin`
  and the three others), so the tensor is associative for them (`tensor_assoc_orthogonalFin`
  and the three others). ES2022 states Prop 5.17(2) for pairwise disjoint behaviours, its
  tensor being partial (Defs 5.15–5.16); for the total tensor here no disjointness is needed,
  and whether nested tensors stay disjoint is not treated. `A ⊗ (B ⊗ C)` closes
  `B ⊙ C` under the biorthogonal before pairing it with `A`, and that inner closure moves out,
  `(A ⊙ X^⊥⊥)^⊥ = (A ⊙ X)^⊥` (`PreBehaviour.orthogonal_pretensor_biorthogonal`, and mirrored),
  by currying: for `Φ ∈ (A ⊙ X)^⊥` and `a ∈ A`, the union `a ⊎ Φ` is itself in `X^⊥`, so it
  meets every member of `X^⊥⊥`. No execution is involved, so the adjunction (ES2022
  Cor 5.22), which fails as printed (`Calibration.AdjunctionCounterexample`), is not needed.
  Then the pre-tensors agree up to presentation (`PreBehaviour.orthogonal_pretensor_assoc`).

Scope: the definitions hold for any relation; commutativity for relations that do not see
presentations, and associativity for those that also are symmetric and depend on the union
only. ES2022's connectives are partial, defined for disjoint behaviours; here they are total,
and disjointness is a separate predicate for the results that need it. The units (ES2022
§5.3), Prop 5.23 and the interpretation of formulas (ES2022 §6) are not treated.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

section Connectives

variable (O : RawConstellation σ → RawConstellation σ → Prop)

/-- **Disjoint pre-behaviours** (ES2022 Def 5.14, thesis §69.33, as their remarks read): no
ray of a member of `A` is dual, for `S`, to a ray of a member of `B`, in either order. This
is strictly stronger than ES2022's printed condition on shared variables (Def 3.15), not a
formalisation of it. `SharedVariables` formalises that condition in two readings that bracket the
printed text, and proves that this disjointness implies Def 5.14 in both
(`PreBehaviour.Disjoint.variableDisjoint_weak`, `PreBehaviour.Disjoint.variableDisjoint_strict`). -/
def PreBehaviour.Disjoint (S : Bool → Nat → Prop) (A B : PreBehaviour σ) : Prop :=
  ∀ Φ Ψ, A Φ → B Ψ → RawConstellation.NoLinkAcross Φ Ψ S

/-- **The pre-tensor** `A ⊙ B` (ES2022 Def 5.15, thesis §69.35): the unions `Φ₁ ⊎ Φ₂` of a
member of `A` and a member of `B`. -/
def PreBehaviour.pretensor (A B : PreBehaviour σ) : PreBehaviour σ :=
  fun Φ => ∃ Φ₁ Φ₂, A Φ₁ ∧ B Φ₂ ∧ Φ = Φ₁.disjointUnion Φ₂

/-- **The tensor** `A ⊗ B = (A ⊙ B)^⊥⊥` (ES2022 Def 5.16, thesis §69.36). -/
def PreBehaviour.tensor (A B : PreBehaviour σ) : PreBehaviour σ :=
  PreBehaviour.orthogonal O (PreBehaviour.orthogonal O (A.pretensor B))

/-- **The par** `A ⅋ B = (A^⊥ ⊗ B^⊥)^⊥` (ES2022 Def 5.18, thesis §69.40). -/
def PreBehaviour.par (A B : PreBehaviour σ) : PreBehaviour σ :=
  PreBehaviour.orthogonal O
    (PreBehaviour.tensor O (PreBehaviour.orthogonal O A) (PreBehaviour.orthogonal O B))

/-- **The linear implication** `A ⊸ B = A^⊥ ⅋ B` (ES2022 Def 5.18, thesis §69.40). -/
def PreBehaviour.limp (A B : PreBehaviour σ) : PreBehaviour σ :=
  PreBehaviour.par O (PreBehaviour.orthogonal O A) B

/-- **The tensor is a behaviour**: the orthogonal of `(A ⊙ B)^⊥`. -/
theorem PreBehaviour.tensor_isBehaviour (A B : PreBehaviour σ) :
    (PreBehaviour.tensor O A B).IsBehaviour O :=
  ⟨_, rfl⟩

/-- **The par is a behaviour.** -/
theorem PreBehaviour.par_isBehaviour (A B : PreBehaviour σ) :
    (PreBehaviour.par O A B).IsBehaviour O :=
  ⟨_, rfl⟩

/-- **The linear implication is a behaviour.** -/
theorem PreBehaviour.limp_isBehaviour (A B : PreBehaviour σ) :
    (PreBehaviour.limp O A B).IsBehaviour O :=
  ⟨_, rfl⟩

variable {O}

/-- **Disjointness is symmetric**, as `RawConstellation.NoLinkAcross` asks for both orders. -/
theorem PreBehaviour.Disjoint.symm {S : Bool → Nat → Prop} {A B : PreBehaviour σ}
    (h : PreBehaviour.Disjoint S A B) : PreBehaviour.Disjoint S B A :=
  fun Ψ Φ hB hA _ _ r s => (h Φ Ψ hA hB s r).symm

/-- **The pre-tensor lies in the tensor**, for a symmetric relation. -/
theorem PreBehaviour.pretensor_subset_tensor (hO : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ)
    (A B : PreBehaviour σ) : ∀ Φ, A.pretensor B Φ → PreBehaviour.tensor O A B Φ :=
  PreBehaviour.subset_biorthogonal hO (A.pretensor B)

end Connectives

section Presentations

/-- A relation **does not see presentations** when equivalent presentations of its first
argument are related to the same constellations. -/
def PresentationInvariant (O : RawConstellation σ → RawConstellation σ → Prop) : Prop :=
  ∀ {Φ Φ' : RawConstellation σ}, Φ.PresentationEquiv Φ' → ∀ Ψ, (O Φ Ψ ↔ O Φ' Ψ)

/-- A relation **depends on the union only** when moving a constellation from one argument to
the other does not change it: `O (X ⊎ Y) Z ↔ O X (Y ⊎ Z)`. -/
def UnionInvariant (O : RawConstellation σ → RawConstellation σ → Prop) : Prop :=
  ∀ X Y Z : RawConstellation σ, O (X.disjointUnion Y) Z ↔ O X (Y.disjointUnion Z)

variable {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **The pre-tensors in either order have the same orthogonal**, for a relation that does not
see presentations, as `Φ₁ ⊎ Φ₂` and `Φ₂ ⊎ Φ₁` are equivalent presentations. -/
theorem PreBehaviour.orthogonal_pretensor_comm (hO : PresentationInvariant O)
    (A B : PreBehaviour σ) :
    PreBehaviour.orthogonal O (A.pretensor B) = PreBehaviour.orthogonal O (B.pretensor A) := by
  have h : ∀ (A B : PreBehaviour σ) (Ψ : RawConstellation σ),
      PreBehaviour.orthogonal O (A.pretensor B) Ψ → PreBehaviour.orthogonal O (B.pretensor A) Ψ := by
    rintro A B Ψ hΨ _ ⟨Φ₂, Φ₁, hB, hA, rfl⟩
    exact (hO (RawConstellation.disjointUnion_comm Φ₁ Φ₂) Ψ).mp (hΨ _ ⟨Φ₁, Φ₂, hA, hB, rfl⟩)
  exact funext fun Ψ => propext ⟨h A B Ψ, h B A Ψ⟩

/-- **ES2022 Prop 5.17(1), thesis §69.38: the tensor is commutative**, for a relation that does
not see presentations, as `Φ₁ ⊎ Φ₂` and `Φ₂ ⊎ Φ₁` are equivalent presentations. -/
theorem PreBehaviour.tensor_comm (hO : PresentationInvariant O) (A B : PreBehaviour σ) :
    PreBehaviour.tensor O A B = PreBehaviour.tensor O B A := by
  unfold PreBehaviour.tensor
  rw [PreBehaviour.orthogonal_pretensor_comm hO A B]

/-- **The pre-tensors of ES2022 Prop 5.17(2) have the same orthogonal**, for a relation that
does not see presentations: `Φ₁ ⊎ (Φ₂ ⊎ Φ₃)` and `(Φ₁ ⊎ Φ₂) ⊎ Φ₃` are equivalent
presentations. This is not the associativity of the tensor, which closes the inner
pre-tensor under the biorthogonal first. -/
theorem PreBehaviour.orthogonal_pretensor_assoc (hO : PresentationInvariant O)
    (A B C : PreBehaviour σ) :
    PreBehaviour.orthogonal O (A.pretensor (B.pretensor C)) =
      PreBehaviour.orthogonal O ((A.pretensor B).pretensor C) := by
  funext Ψ
  apply propext
  constructor
  · rintro hΨ _ ⟨_, Φ₃, ⟨Φ₁, Φ₂, hA, hB, rfl⟩, hC, rfl⟩
    exact (hO (RawConstellation.disjointUnion_assoc Φ₁ Φ₂ Φ₃) Ψ).mpr
      (hΨ _ ⟨Φ₁, _, hA, ⟨Φ₂, Φ₃, hB, hC, rfl⟩, rfl⟩)
  · rintro hΨ _ ⟨Φ₁, _, hA, ⟨Φ₂, Φ₃, hB, hC, rfl⟩, rfl⟩
    exact (hO (RawConstellation.disjointUnion_assoc Φ₁ Φ₂ Φ₃) Ψ).mp
      (hΨ _ ⟨_, Φ₃, ⟨Φ₁, Φ₂, hA, hB, rfl⟩, hC, rfl⟩)

/-- **An inner closure moves out of a pre-tensor**: `(X ⊙ W^⊥⊥)^⊥ = (X ⊙ W)^⊥`, for a symmetric
relation that does not see presentations and depends on the union only. By currying, for
`Φ ∈ (X ⊙ W)^⊥` and `x ∈ X`, the union `x ⊎ Φ` is in `W^⊥`, so it meets every member of
`W^⊥⊥`. -/
theorem PreBehaviour.orthogonal_pretensor_biorthogonal (hS : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ)
    (hO : PresentationInvariant O) (hU : UnionInvariant O) (X W : PreBehaviour σ) :
    PreBehaviour.orthogonal O
        (X.pretensor (PreBehaviour.orthogonal O (PreBehaviour.orthogonal O W))) =
      PreBehaviour.orthogonal O (X.pretensor W) := by
  funext Φ
  apply propext
  constructor
  · rintro h _ ⟨x, w, hx, hw, rfl⟩
    exact h _ ⟨x, w, hx, PreBehaviour.subset_biorthogonal hS W w hw, rfl⟩
  · rintro h _ ⟨x, w', hx, hw', rfl⟩
    have hxΦ : PreBehaviour.orthogonal O W (x.disjointUnion Φ) := fun w hw =>
      (hU w x Φ).mp ((hO (RawConstellation.disjointUnion_comm x w) Φ).mp
        (h _ ⟨x, w, hx, hw, rfl⟩))
    exact (hO (RawConstellation.disjointUnion_comm w' x) Φ).mp
      ((hU w' x Φ).mpr (hS _ _ (hw' _ hxΦ)))

/-- **And out of the left of a pre-tensor**: `(W^⊥⊥ ⊙ X)^⊥ = (W ⊙ X)^⊥`, under the same
conditions. -/
theorem PreBehaviour.orthogonal_biorthogonal_pretensor (hS : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ)
    (hO : PresentationInvariant O) (hU : UnionInvariant O) (W X : PreBehaviour σ) :
    PreBehaviour.orthogonal O
        ((PreBehaviour.orthogonal O (PreBehaviour.orthogonal O W)).pretensor X) =
      PreBehaviour.orthogonal O (W.pretensor X) := by
  rw [PreBehaviour.orthogonal_pretensor_comm hO _ X,
    PreBehaviour.orthogonal_pretensor_biorthogonal hS hO hU,
    PreBehaviour.orthogonal_pretensor_comm hO X W]

/-- **ES2022 Prop 5.17(2), thesis §69.38: the tensor is associative**, for a symmetric relation
that does not see presentations and depends on the union only: both inner closures move out,
and the pre-tensors agree up to presentation. -/
theorem PreBehaviour.tensor_assoc (hS : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ) (hO : PresentationInvariant O)
    (hU : UnionInvariant O) (A B C : PreBehaviour σ) :
    PreBehaviour.tensor O A (PreBehaviour.tensor O B C) =
      PreBehaviour.tensor O (PreBehaviour.tensor O A B) C := by
  unfold PreBehaviour.tensor
  rw [PreBehaviour.orthogonal_pretensor_biorthogonal hS hO hU,
    PreBehaviour.orthogonal_biorthogonal_pretensor hS hO hU,
    PreBehaviour.orthogonal_pretensor_assoc hO]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (S : Bool → Nat → Prop)

/-- **`⊥^fin` on sets of entries does not see presentations**: equivalent presentations give
equivalent unions, which have the same entries. -/
theorem presentationInvariant_orthogonalFin : PresentationInvariant (OrthogonalFin hMGU S) := by
  intro Φ Φ' e Ψ
  unfold OrthogonalFin
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ))]

/-- **Nor does `⊥^1` on sets of entries.** -/
theorem presentationInvariant_orthogonalOne : PresentationInvariant (OrthogonalOne hMGU S) := by
  intro Φ Φ' e Ψ
  unfold OrthogonalOne
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ))]

/-- **Nor does `⊥^fin` counting classes**: equivalent unions have corresponding classes. -/
theorem presentationInvariant_orthogonalFinClasses :
    PresentationInvariant (OrthogonalFinClasses (σ := σ) S) := fun e Ψ =>
  ⟨RawConstellation.FiniteClasses.of_presentationEquiv
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)),
    RawConstellation.FiniteClasses.of_presentationEquiv
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)).symm⟩

/-- **Nor does `⊥^1` counting classes.** -/
theorem presentationInvariant_orthogonalOneClasses :
    PresentationInvariant (OrthogonalOneClasses (σ := σ) S) := fun e Ψ =>
  ⟨RawConstellation.SingleClass.of_presentationEquiv
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)),
    RawConstellation.SingleClass.of_presentationEquiv
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)).symm⟩

/-- **`⊥^fin` on sets of entries depends on the union only**: `(X ⊎ Y) ⊎ Z` and `X ⊎ (Y ⊎ Z)`
are equivalent presentations, with the same entries. -/
theorem unionInvariant_orthogonalFin : UnionInvariant (OrthogonalFin hMGU S) := by
  intro X Y Z
  unfold OrthogonalFin
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
    (RawConstellation.disjointUnion_assoc X Y Z)]

/-- **So does `⊥^1` on sets of entries.** -/
theorem unionInvariant_orthogonalOne : UnionInvariant (OrthogonalOne hMGU S) := by
  intro X Y Z
  unfold OrthogonalOne
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
    (RawConstellation.disjointUnion_assoc X Y Z)]

/-- **So does `⊥^fin` counting classes**: equivalent unions have corresponding classes. -/
theorem unionInvariant_orthogonalFinClasses :
    UnionInvariant (OrthogonalFinClasses (σ := σ) S) := fun X Y Z =>
  ⟨RawConstellation.FiniteClasses.of_presentationEquiv
      (RawConstellation.disjointUnion_assoc X Y Z),
    RawConstellation.FiniteClasses.of_presentationEquiv
      (RawConstellation.disjointUnion_assoc X Y Z).symm⟩

/-- **And `⊥^1` counting classes.** -/
theorem unionInvariant_orthogonalOneClasses :
    UnionInvariant (OrthogonalOneClasses (σ := σ) S) := fun X Y Z =>
  ⟨RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_assoc X Y Z),
    RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_assoc X Y Z).symm⟩

/-- **ES2022 Prop 5.17(2) for `⊥^fin` on sets of entries**: the tensor is associative, with no
disjointness. -/
theorem tensor_assoc_orthogonalFin (A B C : PreBehaviour σ) :
    PreBehaviour.tensor (OrthogonalFin hMGU S) A (PreBehaviour.tensor (OrthogonalFin hMGU S) B C) =
      PreBehaviour.tensor (OrthogonalFin hMGU S) (PreBehaviour.tensor (OrthogonalFin hMGU S) A B) C :=
  PreBehaviour.tensor_assoc (orthogonalFin_symm hMGU S) (presentationInvariant_orthogonalFin hMGU S)
    (unionInvariant_orthogonalFin hMGU S) A B C

/-- **ES2022 Prop 5.17(2) for `⊥^1` on sets of entries.** -/
theorem tensor_assoc_orthogonalOne (A B C : PreBehaviour σ) :
    PreBehaviour.tensor (OrthogonalOne hMGU S) A (PreBehaviour.tensor (OrthogonalOne hMGU S) B C) =
      PreBehaviour.tensor (OrthogonalOne hMGU S) (PreBehaviour.tensor (OrthogonalOne hMGU S) A B) C :=
  PreBehaviour.tensor_assoc (orthogonalOne_symm hMGU S) (presentationInvariant_orthogonalOne hMGU S)
    (unionInvariant_orthogonalOne hMGU S) A B C

/-- **ES2022 Prop 5.17(2) for `⊥^fin` counting classes** (thesis §69.4's reading). -/
theorem tensor_assoc_orthogonalFinClasses (A B C : PreBehaviour σ) :
    PreBehaviour.tensor (OrthogonalFinClasses S) A
        (PreBehaviour.tensor (OrthogonalFinClasses S) B C) =
      PreBehaviour.tensor (OrthogonalFinClasses S)
        (PreBehaviour.tensor (OrthogonalFinClasses S) A B) C :=
  PreBehaviour.tensor_assoc (fun Φ Ψ => (orthogonalFinClasses_comm S Φ Ψ).mp)
    (presentationInvariant_orthogonalFinClasses S) (unionInvariant_orthogonalFinClasses S) A B C

/-- **ES2022 Prop 5.17(2) for `⊥^1` counting classes.** -/
theorem tensor_assoc_orthogonalOneClasses (A B C : PreBehaviour σ) :
    PreBehaviour.tensor (OrthogonalOneClasses S) A
        (PreBehaviour.tensor (OrthogonalOneClasses S) B C) =
      PreBehaviour.tensor (OrthogonalOneClasses S)
        (PreBehaviour.tensor (OrthogonalOneClasses S) A B) C :=
  PreBehaviour.tensor_assoc (fun Φ Ψ => (orthogonalOneClasses_comm S Φ Ψ).mp)
    (presentationInvariant_orthogonalOneClasses S) (unionInvariant_orthogonalOneClasses S) A B C

end Presentations

end TranscendentalSyntax.SourceStellar
