import Experiments.LocalisedStellar.BlockDecomposition
import Experiments.LocalisedStellar.PlacementRelocation

/-!
# The localised stellar model: the par rule, as an equality

Two formulas at the children of an address have, with any context, the members of their par at the
address: the semantic par rule of the localised stellar model ((V0) in #58, C3) is an equality of
pre-behaviours, under the library's assumption on unification (`hMGU`) beside a context. Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022
as printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *Two formulas* (`placed_pair`): the interpretation of two formulas at apart addresses is their
  local par, an equality of pre-behaviours, with no `hMGU`. So a par is the two-formula sequent of
  its premises, at the children (`interp_par_eq_placed`), and the tests of a tensor are the members
  of the two-formula sequent of the duals of its premises (`tests_tensor_eq_placed`).
- *At the children, beside a context* (`placed_par_cons`), an equality of pre-behaviours for every
  context, empty or not:
  ```lean
  theorem placed_par_cons
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {C D : Formula} {w : SequentVertex} {Θ : Placement}
      (hap : PlacedApart ((.par C D, w) :: Θ)) :
      placed ((C, child w .left) :: (D, child w .right) :: Θ) = placed ((.par C D, w) :: Θ)
  ```
  The closures of the tests agree too (`neg_placed_par_cons`). No relocation is needed: the sites of
  `C ⅋ D` at `w` are those of `C` and `D` at the children (the main library's
  `SitePartition.placedSites_children`).
- *At any apart addresses* (`image_placed_par`, `placed_par_iff`): a relocation that puts `C` and
  `D` at the children of `w`, and the context `Θ` at `Θ'`, sends the interpretation of `⊢ C, D, Θ`
  onto that of `⊢ C ⅋ D, Θ'`. So the rule is invertible: `Φ` is a member of `⊢ C, D, Θ` exactly
  when, relocated, it is one of `⊢ C ⅋ D, Θ'`. The relocated constellation does not depend on the
  relocation, as an equality of constellations (`merge_independent`), and there is one for any two
  apart placements of the same formulas (`exists_movesPlacement`,
  `LocalisedStellar.PlacementRelocation`).

**What it does not say.** Nothing for behaviours that are not interpretations of formulas, on which
closure does not extend (`LocalisedStellar.Associativity`). The rule is the par's: a union of
members of the premises is a member of the tensor, and not of the par in general
(`genericPairAt_not_par`, `LocalisedStellar.TensorRule`). The version beside a context uses `hMGU`,
through the block decomposition; the two-formula one does not. Nothing on derivations, cut
elimination or provability.

**The proof** (#58 issuecomment-7135266845). Two formulas: `A^⊥⊥⊥ = A^⊥` in `𝒰ᵒ`
(`PreBehaviour.triorthogonalIn`), with the tests of the placement the unions of tests of the two.
Beside a context: the block decomposition (`placed_eq_iterPar`,
`LocalisedStellar.BlockDecomposition`) for the bracketing that groups the two formulas, whose
iterated par is by definition that of the bracketing with the par at a leaf. At any addresses: the
image of a relocated placement (`MovesPlacement.image_placed`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.BlockDecomposition` and `LocalisedStellar.PlacementRelocation`, through their
theorems; items 6–8 [H1, H2] (relative negation, the local par and the interpretation of formulas)
directly.

**Changes from the research proofs.** The probe's `placedSites_par` is the main library's
`SitePartition.placedSites_children`, its `placedApart_children` the main library's
`PlacedApart.children`, and its `merge_independent` is proved by `MovesPlacement.relocate_eq`.
`hMGU` comes first in `placed_par_cons`, `neg_placed_par_cons`, `image_placed_par` and
`placed_par_iff`, where the probe puts it after the formulas, the addresses and the placements.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The tensor rule (`LocalisedStellar.TensorRule`). The probe's forms in any position
(`placed_par_middle`, `image_placed_par_last`) and for the tests (`exists_placedTests_par`,
`tests_par_eq_tensor`, `image_neg_placed_par`) stay on the research branch. Statements of the
research probe `Probe/MultiplicativePar.lean`, of branch `research/c3-v0-formula-associativity`,
unchanged but for the changes above.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Two formulas: the local par -/

section Pair

variable {C D : Formula} {u v w : SequentVertex}

/-- **The interpretation of two formulas at apart addresses is their local par**, an equality of
pre-behaviours, as at the roots (`sequent_two`): by `A^⊥⊥⊥ = A^⊥` in `𝒰ᵒ`. -/
theorem placed_pair (h : Apart (Below u) (Below v)) :
    placed [(C, u), (D, v)] =
      par (formulaSites C u) (formulaSites D v) (interp C u) (interp D v) := by
  have hap : Apart (formulaSites C u) (formulaSites D v) := fun ℓ h₁ h₂ =>
    h ℓ (formulaSites_below _ _ h₁) (formulaSites_below _ _ h₂)
  have tri : par (formulaSites C u) (formulaSites D v) (interp C u) (interp D v) =
      neg (sitesUnion (formulaSites C u) (formulaSites D v))
        ((tests C u).pretensor (tests D v)) :=
    PreBehaviour.triorthogonalIn (fun _ _ => Orthogonal.symm)
      fun _ ⟨_, _, h₁, h₂, e⟩ => e ▸ Universe.union hap h₁.1 h₂.1
  have hsites : ∀ ℓ, placedSites [(C, u), (D, v)] ℓ ↔
      sitesUnion (formulaSites C u) (formulaSites D v) ℓ := fun ℓ => by
    rw [placedSites_cons, placedSites_singleton]
  rw [tri]
  funext Φ
  apply propext
  constructor
  · intro hΦ
    refine ⟨hΦ.1.of_equiv (fun ℓ => (hsites ℓ).mp) (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
    rintro _ ⟨t₁, t₂, h₁, h₂, rfl⟩
    exact (hΦ.2 _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, rfl, rfl⟩, rfl⟩).of_equiv
      (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₂)).disjointUnion
        (RawConstellation.PresentationEquiv.refl Φ)) fun ℓ => (hsites ℓ).mp
  · intro hΦ
    refine ⟨hΦ.1.of_equiv (fun ℓ => (hsites ℓ).mpr)
      (RawConstellation.PresentationEquiv.refl Φ), ?_⟩
    rintro _ ⟨t₁, _, h₁, ⟨t₂, _, h₂, rfl, rfl⟩, rfl⟩
    exact (hΦ.2 _ ⟨t₁, t₂, h₁, h₂, rfl⟩).of_equiv
      (((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        (RawConstellation.disjointUnion_empty_right t₂).symm).disjointUnion
        (RawConstellation.PresentationEquiv.refl Φ)) fun ℓ => (hsites ℓ).mpr

/-- **A par is the two-formula sequent of its premises, at the children.** -/
theorem interp_par_eq_placed :
    interp (.par C D) w = placed [(C, child w .left), (D, child w .right)] :=
  (placed_pair (apart_children w)).symm

/-- **The tests of a tensor are the members of the two-formula sequent of the duals of its premises,
at the children**: `⟦C ⊗ D⟧_w^⊥ = ⟦⊢ C^⊥, D^⊥⟧`. -/
theorem tests_tensor_eq_placed :
    tests (.tensor C D) w = placed [(C.dual, child w .left), (D.dual, child w .right)] := by
  rw [← interp_dual]
  exact interp_par_eq_placed

end Pair

/-! ## Two formulas merged into a par, at the children, beside a context -/

section Merge

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {w : SequentVertex} {Θ : Placement}

include hMGU in
/-- **The par rule at the children**: two formulas at the children of an address, with any context,
have the members of their par at the address, an equality of pre-behaviours. By the block
decomposition, for the bracketing that groups the two: its iterated par is by definition that of the
bracketing with the par at a leaf. -/
theorem placed_par_cons (hap : PlacedApart ((.par C D, w) :: Θ)) :
    placed ((C, child w .left) :: (D, child w .right) :: Θ) = placed ((.par C D, w) :: Θ) := by
  by_cases hne : Θ = []
  · subst hne
    rw [placed_pair (apart_children w), placed_singleton]
    rfl
  · obtain ⟨b, rfl⟩ := exists_bracketing hne
    have e₁ := placed_eq_iterPar hMGU
      (.node (.node (.leaf C (child w .left)) (.leaf D (child w .right))) b) hap.children
    have e₂ := placed_eq_iterPar hMGU (.node (.leaf (.par C D) w) b) hap
    exact e₁.trans e₂.symm

include hMGU in
/-- **And for the closures of the tests**: the tests of the two placements have one closure, the
negation of the interpretation, at the same sites. -/
theorem neg_placed_par_cons (hap : PlacedApart ((.par C D, w) :: Θ)) :
    neg (placedSites ((C, child w .left) :: (D, child w .right) :: Θ))
        (placed ((C, child w .left) :: (D, child w .right) :: Θ)) =
      neg (placedSites ((.par C D, w) :: Θ)) (placed ((.par C D, w) :: Θ)) := by
  rw [placed_par_cons hMGU hap,
    funext fun ℓ => propext (SitePartition.placedSites_children C D _ w Θ (.inl rfl) ℓ)]

end Merge

/-! ## Two formulas merged into a par, at any apart addresses -/

section Anywhere

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {u v w : SequentVertex} {Θ Θ' : Placement} {ρ ρ' : SiteRelocation}
  {Φ : RawConstellation signature}

include hMGU in
/-- **The par rule at any apart addresses**: a relocation that puts `C` and `D` at the children of
`w`, and the context `Θ` at `Θ'`, sends the interpretation of `⊢ C, D, Θ` onto that of
`⊢ C ⅋ D, Θ'`. -/
theorem image_placed_par (h : MovesPlacement ρ ((C, u) :: (D, v) :: Θ)
      ((C, child w .left) :: (D, child w .right) :: Θ'))
    (hΘ' : PlacedApart ((.par C D, w) :: Θ')) :
    PreBehaviour.image ρ.relocate (placed ((C, u) :: (D, v) :: Θ)) =
      placed ((.par C D, w) :: Θ') := by
  rw [h.image_placed, placed_par_cons hMGU hΘ']

include hMGU in
/-- **The par rule is invertible**: `Φ` is a member of `⊢ C, D, Θ` exactly when, relocated, it is a
member of `⊢ C ⅋ D, Θ'`. -/
theorem placed_par_iff (h : MovesPlacement ρ ((C, u) :: (D, v) :: Θ)
      ((C, child w .left) :: (D, child w .right) :: Θ'))
    (hΘ' : PlacedApart ((.par C D, w) :: Θ')) :
    placed ((.par C D, w) :: Θ') (ρ.relocate Φ) ↔ placed ((C, u) :: (D, v) :: Θ) Φ := by
  rw [← placed_par_cons hMGU hΘ']
  exact h.placed_iff

/-- **The merged constellation does not depend on the relocation**, for a member: an equality of
constellations. -/
theorem merge_independent
    (h : MovesPlacement ρ ((C, u) :: (D, v) :: Θ)
      ((C, child w .left) :: (D, child w .right) :: Θ'))
    (h' : MovesPlacement ρ' ((C, u) :: (D, v) :: Θ)
      ((C, child w .left) :: (D, child w .right) :: Θ'))
    (hΦ : placed ((C, u) :: (D, v) :: Θ) Φ) : ρ.relocate Φ = ρ'.relocate Φ :=
  h.relocate_eq h' hΦ.1.2

end Anywhere

end TranscendentalSyntax.MLL.LocalisedStellar
