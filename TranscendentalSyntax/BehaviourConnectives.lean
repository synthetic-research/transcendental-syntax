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
- **Associativity** (ES2022 Prop 5.17(2)) is not proved. The pre-tensors agree, up to
  presentation, so their orthogonals do (`PreBehaviour.orthogonal_pretensor_assoc`). But
  `A ⊗ (B ⊗ C)` closes `B ⊙ C` under the biorthogonal before pairing it with `A`, and
  moving that inner closure out, `(A ⊙ X^⊥⊥)^⊥ = (A ⊙ X)^⊥`, is a use of the adjunction (by
  hand). The adjunction fails as printed (`Calibration.AdjunctionCounterexample`), and the
  printed proof, by the associativity of multiset union, does not address that step.

Scope: the definitions hold for any relation; commutativity for relations that do not see
presentations. ES2022's connectives are partial, defined for disjoint behaviours; here they
are total, and disjointness is a separate predicate for the results that need it. The
units (ES2022 §5.3), Prop 5.23 and the interpretation of formulas (ES2022 §6) are not
treated.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

section Connectives

variable (O : RawConstellation σ → RawConstellation σ → Prop)

/-- **Disjoint pre-behaviours** (ES2022 Def 5.14, thesis §69.33, as their remarks read): no
ray of a member of `A` is dual, for `S`, to a ray of a member of `B`, in either order. This
is strictly stronger than ES2022's printed condition on shared variables (Def 3.15), not a
formalisation of it. -/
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

variable {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **ES2022 Prop 5.17(1), thesis §69.38: the tensor is commutative**, for a relation that does
not see presentations, as `Φ₁ ⊎ Φ₂` and `Φ₂ ⊎ Φ₁` are equivalent presentations. -/
theorem PreBehaviour.tensor_comm (hO : PresentationInvariant O) (A B : PreBehaviour σ) :
    PreBehaviour.tensor O A B = PreBehaviour.tensor O B A := by
  have h : ∀ (A B : PreBehaviour σ) (Ψ : RawConstellation σ),
      PreBehaviour.orthogonal O (A.pretensor B) Ψ → PreBehaviour.orthogonal O (B.pretensor A) Ψ := by
    rintro A B Ψ hΨ _ ⟨Φ₂, Φ₁, hB, hA, rfl⟩
    exact (hO (RawConstellation.disjointUnion_comm Φ₁ Φ₂) Ψ).mp (hΨ _ ⟨Φ₁, Φ₂, hA, hB, rfl⟩)
  have e : PreBehaviour.orthogonal O (A.pretensor B) = PreBehaviour.orthogonal O (B.pretensor A) :=
    funext fun Ψ => propext ⟨h A B Ψ, h B A Ψ⟩
  unfold PreBehaviour.tensor
  rw [e]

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

end Presentations

end TranscendentalSyntax.SourceStellar
