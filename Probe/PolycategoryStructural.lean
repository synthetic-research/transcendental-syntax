import Probe.PolycategoryTensor
import Probe.MultiplicativeRetraction

/-!
# Probe (research only, #58 C3): the tensor, its symmetry, its associativity and currying, as
relocations (P5)

Track P, stage P5, first part.

**The tensor and the par of morphisms are bifunctors** (`BifunctorLaws`): they respect the equality,
the identities and the composition, on all morphisms (`tensorMor_bifunctor`, `parMor_bifunctor`) and
on the admissible ones (`tensorMor_bifunctor_admissible`, `parMor_bifunctor_admissible`). An
assembly of M1 and P1.

**As relocations, for arrows with any other entries `Λ`.** All of these are M0 and a relocation: no
cut is involved. They hold for all arrows and for the admissible ones.
- Symmetry (`IsArrow.tensor_symm`): a relocation that exchanges the two children sends the arrows
  over `(A ⊗ B)^⊥, Λ` to those over `(B ⊗ A)^⊥, Λ'`.
- Associativity (`IsArrow.tensor_assoc`, `IsArrow.tensor_assoc_symm`): an arrow over
  `((A ⊗ B) ⊗ C)^⊥, Λ` is one over the three duals at their addresses (`isArrow_tensor_left_iff`),
  and so is one over `(A ⊗ (B ⊗ C))^⊥, Λ` (`isArrow_tensor_right_iff`). A relocation that moves the
  three factors sends the one to the other.
- Currying (`IsArrow.curry`, `IsArrow.uncurry`): an arrow over `(A ⊗ B)^⊥, C, Λ` is one over
  `A^⊥, B^⊥, C, Λ`, and an arrow over `A^⊥, B^⊥ ⅋ C, Λ` too (`isArrow_curried_iff`). A relocation
  that moves the three entries sends the one to the other.
A relocation and one back are the identity on arrows, on the nose (`IsArrow.relocate_relocate`,
`IsArrow.relocate_self`).

**Naturality**, up to `PlainSiteEquivalent`, for all arrows. In the other entries: a cut along an
entry of `Λ`, or of one of the factors, commutes with the relocation (`comp_relocate_single`,
`two_comps_relocate`, `three_comps_relocate`). Along the factors: the cut of `(A ⊗ B)^⊥` with a
union `f ⊎ g`, exchanged, is the cut of `(B ⊗ A)^⊥` with `g ⊎ f` (`tensor_symm_natural`); and of
`((A ⊗ B) ⊗ C)^⊥` with `(f ⊎ g) ⊎ k`, rebracketed, that of `(A ⊗ (B ⊗ C))^⊥` with `f ⊎ (g ⊎ k)`
(`tensor_assoc_natural`). By P1: on both sides the cut along the tensor is the cuts along the
factors (`wiredCut_tensor`, `wiredCut_tensor_left`, `wiredCut_tensor_right`).

As morphisms of the category these are in `Probe/PolycategoryCategory.lean` and
`Probe/PolycategoryClosed.lean`.

`hMGU` appears where a composite or M0 does. **Not claimed:** coherence laws; units of the tensor.
Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves)
open ProbeFrozenCut (IsMorphism IsAdmissible AllArrows AdmissibleArrows placed_perm
  placedApart_perm placedApart_of_snd_sublist wiredCut wiredCut_mem wiredCut_congr_equivalent
  rootComp rootIdent comp_congr)

/-! ## The tensor and the par of morphisms -/

section Bifunctor

/-- **The laws of a bifunctor**, with no quotient: an operation on the objects and on the arrows
that respects the equality, the identities and the composition. -/
structure BifunctorLaws {Obj Arr : Type} (Hom : Obj → Obj → Arr → Prop) (Same : Arr → Arr → Prop)
    (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr) (obj : Obj → Obj → Obj)
    (arr : Arr → Arr → Arr) : Prop where
  mem : ∀ {A B A' B' f f'}, Hom A B f → Hom A' B' f' → Hom (obj A A') (obj B B') (arr f f')
  congr : ∀ {f g f' g'}, Same f g → Same f' g' → Same (arr f f') (arr g g')
  respects_ident : ∀ A A', Same (arr (ident A) (ident A')) (ident (obj A A'))
  respects_comp : ∀ {A B C A' B' C' f g f' g'}, Hom A B f → Hom B C g → Hom A' B' f' →
    Hom B' C' g' → Same (comp (obj B B') (arr f f') (arr g g')) (arr (comp B f g) (comp B' f' g'))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The tensor is a bifunctor**, on all morphisms. -/
theorem tensorMor_bifunctor : BifunctorLaws AllArrows PlainSiteEquivalent (rootComp hMGU) rootIdent
    Formula.tensor tensorMor where
  mem hf hf' := tensorMor_isMorphism hMGU hf hf'
  congr e e' := tensorMor_congr e e'
  respects_ident A A' := PlainSiteEquivalent.of_equivalent (tensorMor_rootIdent A A')
  respects_comp hf hg hf' hg' := tensorMor_rootComp hMGU hf hf' hg hg'

/-- **And on the admissible ones.** -/
theorem tensorMor_bifunctor_admissible : BifunctorLaws AdmissibleArrows PlainSiteEquivalent
    (rootComp hMGU) rootIdent Formula.tensor tensorMor where
  mem hf hf' := (tensorMor_isAdmissible_iff hMGU hf.morphism hf'.morphism).mpr ⟨hf, hf'⟩
  congr e e' := tensorMor_congr e e'
  respects_ident A A' := PlainSiteEquivalent.of_equivalent (tensorMor_rootIdent A A')
  respects_comp hf hg hf' hg' :=
    tensorMor_rootComp hMGU hf.morphism hf'.morphism hg.morphism hg'.morphism

/-- **So is the par**, on all morphisms. -/
theorem parMor_bifunctor : BifunctorLaws AllArrows PlainSiteEquivalent (rootComp hMGU) rootIdent
    Formula.par tensorMor where
  mem hf hf' := parMor_isMorphism hMGU hf hf'
  congr e e' := tensorMor_congr e e'
  respects_ident A A' := PlainSiteEquivalent.of_equivalent (parMor_rootIdent A A')
  respects_comp hf hg hf' hg' := parMor_rootComp hMGU hf hf' hg hg'

/-- **And on the admissible ones.** -/
theorem parMor_bifunctor_admissible : BifunctorLaws AdmissibleArrows PlainSiteEquivalent
    (rootComp hMGU) rootIdent Formula.par tensorMor where
  mem hf hf' := (parMor_isAdmissible_iff hMGU hf.morphism hf'.morphism).mpr ⟨hf, hf'⟩
  congr e e' := tensorMor_congr e e'
  respects_ident A A' := PlainSiteEquivalent.of_equivalent (parMor_rootIdent A A')
  respects_comp hf hg hf' hg' :=
    parMor_rootComp hMGU hf.morphism hf'.morphism hg.morphism hg'.morphism

end Bifunctor

/-! ## Symmetry, associativity and currying, as relocations -/

section Relocations

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {v v' x a c q : SequentVertex} {Λ Λ' : Placement}
  {h : RawConstellation signature} {ρ : SiteRelocation}

include hMGU

/-- **Symmetry**: a relocation that exchanges the two children sends the arrows over `(A ⊗ B)^⊥, Λ`
to those over `(B ⊗ A)^⊥, Λ'`. M0 twice, and exchange. -/
theorem IsArrow.tensor_symm (hh : IsArrow (((Formula.tensor A B).dual, v) :: Λ) h)
    (hρ : Moves ρ ((A.dual, child v .left) :: (B.dual, child v .right) :: Λ)
      ((A.dual, child v' .right) :: (B.dual, child v' .left) :: Λ')) :
    IsArrow (((Formula.tensor B A).dual, v') :: Λ') (ρ.relocate h) :=
  (isArrow_par_iff hMGU).mp ((((isArrow_par_iff hMGU).mpr hh).relocate hρ).perm
    (List.Perm.swap _ _ _))

/-- **And the admissible ones.** -/
theorem IsAdmissibleArrow.tensor_symm
    (hh : IsAdmissibleArrow (((Formula.tensor A B).dual, v) :: Λ) h)
    (hρ : Moves ρ ((A.dual, child v .left) :: (B.dual, child v .right) :: Λ)
      ((A.dual, child v' .right) :: (B.dual, child v' .left) :: Λ')) :
    IsAdmissibleArrow (((Formula.tensor B A).dual, v') :: Λ') (ρ.relocate h) :=
  (isAdmissibleArrow_par_iff hMGU).mp ((((isAdmissibleArrow_par_iff hMGU).mpr hh).relocate hρ).perm
    (List.Perm.swap _ _ _))

/-- **An arrow over `((A ⊗ B) ⊗ C)^⊥, Λ`** is an arrow over the three duals, at their addresses. -/
theorem isArrow_tensor_left_iff :
    IsArrow (((Formula.tensor (.tensor A B) C).dual, v) :: Λ) h ↔
      IsArrow ((A.dual, child (child v .left) .left) :: (B.dual, child (child v .left) .right) ::
        (C.dual, child v .right) :: Λ) h :=
  (isArrow_par_iff (C := (Formula.tensor A B).dual) (D := C.dual) hMGU).symm.trans
    (isArrow_par_iff (C := A.dual) (D := B.dual) hMGU).symm

theorem isAdmissibleArrow_tensor_left_iff :
    IsAdmissibleArrow (((Formula.tensor (.tensor A B) C).dual, v) :: Λ) h ↔
      IsAdmissibleArrow ((A.dual, child (child v .left) .left) ::
        (B.dual, child (child v .left) .right) :: (C.dual, child v .right) :: Λ) h :=
  (isAdmissibleArrow_par_iff (C := (Formula.tensor A B).dual) (D := C.dual) hMGU).symm.trans
    (isAdmissibleArrow_par_iff (C := A.dual) (D := B.dual) hMGU).symm

/-- **And an arrow over `(A ⊗ (B ⊗ C))^⊥, Λ`.** -/
theorem isArrow_tensor_right_iff :
    IsArrow (((Formula.tensor A (.tensor B C)).dual, v) :: Λ) h ↔
      IsArrow ((A.dual, child v .left) :: (B.dual, child (child v .right) .left) ::
        (C.dual, child (child v .right) .right) :: Λ) h := by
  have p₁ : ((A.dual, child v .left) :: ((Formula.tensor B C).dual, child v .right) :: Λ).Perm
      (((Formula.tensor B C).dual, child v .right) :: (A.dual, child v .left) :: Λ) :=
    List.Perm.swap _ _ _
  have p₂ : ((B.dual, child (child v .right) .left) :: (C.dual, child (child v .right) .right) ::
      (A.dual, child v .left) :: Λ).Perm
      ((A.dual, child v .left) :: (B.dual, child (child v .right) .left) ::
        (C.dual, child (child v .right) .right) :: Λ) :=
    ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
  have e₁ := isArrow_par_iff (C := A.dual) (D := (Formula.tensor B C).dual) (w := v) (Γ := Λ)
    (Φ := h) hMGU
  have e₂ := isArrow_par_iff (C := B.dual) (D := C.dual) (w := child v .right)
    (Γ := (A.dual, child v .left) :: Λ) (Φ := h) hMGU
  exact ⟨fun hh => (e₂.mpr ((e₁.mpr hh).perm p₁)).perm p₂,
    fun hh => e₁.mp ((e₂.mp (hh.perm p₂.symm)).perm p₁.symm)⟩

theorem isAdmissibleArrow_tensor_right_iff :
    IsAdmissibleArrow (((Formula.tensor A (.tensor B C)).dual, v) :: Λ) h ↔
      IsAdmissibleArrow ((A.dual, child v .left) :: (B.dual, child (child v .right) .left) ::
        (C.dual, child (child v .right) .right) :: Λ) h := by
  have p₁ : ((A.dual, child v .left) :: ((Formula.tensor B C).dual, child v .right) :: Λ).Perm
      (((Formula.tensor B C).dual, child v .right) :: (A.dual, child v .left) :: Λ) :=
    List.Perm.swap _ _ _
  have p₂ : ((B.dual, child (child v .right) .left) :: (C.dual, child (child v .right) .right) ::
      (A.dual, child v .left) :: Λ).Perm
      ((A.dual, child v .left) :: (B.dual, child (child v .right) .left) ::
        (C.dual, child (child v .right) .right) :: Λ) :=
    ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
  have e₁ := isAdmissibleArrow_par_iff (C := A.dual) (D := (Formula.tensor B C).dual) (w := v)
    (Γ := Λ) (Φ := h) hMGU
  have e₂ := isAdmissibleArrow_par_iff (C := B.dual) (D := C.dual) (w := child v .right)
    (Γ := (A.dual, child v .left) :: Λ) (Φ := h) hMGU
  exact ⟨fun hh => (e₂.mpr ((e₁.mpr hh).perm p₁)).perm p₂,
    fun hh => e₁.mp ((e₂.mp (hh.perm p₂.symm)).perm p₁.symm)⟩

/-- **Associativity**: a relocation that moves the three factors sends the arrows over
`((A ⊗ B) ⊗ C)^⊥, Λ` to those over `(A ⊗ (B ⊗ C))^⊥, Λ'`. M0, four times. -/
theorem IsArrow.tensor_assoc (hh : IsArrow (((Formula.tensor (.tensor A B) C).dual, v) :: Λ) h)
    (hρ : Moves ρ ((A.dual, child (child v .left) .left) ::
        (B.dual, child (child v .left) .right) :: (C.dual, child v .right) :: Λ)
      ((A.dual, child v' .left) :: (B.dual, child (child v' .right) .left) ::
        (C.dual, child (child v' .right) .right) :: Λ')) :
    IsArrow (((Formula.tensor A (.tensor B C)).dual, v') :: Λ') (ρ.relocate h) :=
  (isArrow_tensor_right_iff hMGU).mpr (((isArrow_tensor_left_iff hMGU).mp hh).relocate hρ)

theorem IsAdmissibleArrow.tensor_assoc
    (hh : IsAdmissibleArrow (((Formula.tensor (.tensor A B) C).dual, v) :: Λ) h)
    (hρ : Moves ρ ((A.dual, child (child v .left) .left) ::
        (B.dual, child (child v .left) .right) :: (C.dual, child v .right) :: Λ)
      ((A.dual, child v' .left) :: (B.dual, child (child v' .right) .left) ::
        (C.dual, child (child v' .right) .right) :: Λ')) :
    IsAdmissibleArrow (((Formula.tensor A (.tensor B C)).dual, v') :: Λ') (ρ.relocate h) :=
  (isAdmissibleArrow_tensor_right_iff hMGU).mpr
    (((isAdmissibleArrow_tensor_left_iff hMGU).mp hh).relocate hρ)

/-- **And back.** -/
theorem IsArrow.tensor_assoc_symm
    (hh : IsArrow (((Formula.tensor A (.tensor B C)).dual, v) :: Λ) h)
    (hρ : Moves ρ ((A.dual, child v .left) :: (B.dual, child (child v .right) .left) ::
        (C.dual, child (child v .right) .right) :: Λ)
      ((A.dual, child (child v' .left) .left) :: (B.dual, child (child v' .left) .right) ::
        (C.dual, child v' .right) :: Λ')) :
    IsArrow (((Formula.tensor (.tensor A B) C).dual, v') :: Λ') (ρ.relocate h) :=
  (isArrow_tensor_left_iff hMGU).mpr (((isArrow_tensor_right_iff hMGU).mp hh).relocate hρ)

theorem IsAdmissibleArrow.tensor_assoc_symm
    (hh : IsAdmissibleArrow (((Formula.tensor A (.tensor B C)).dual, v) :: Λ) h)
    (hρ : Moves ρ ((A.dual, child v .left) :: (B.dual, child (child v .right) .left) ::
        (C.dual, child (child v .right) .right) :: Λ)
      ((A.dual, child (child v' .left) .left) :: (B.dual, child (child v' .left) .right) ::
        (C.dual, child v' .right) :: Λ')) :
    IsAdmissibleArrow (((Formula.tensor (.tensor A B) C).dual, v') :: Λ') (ρ.relocate h) :=
  (isAdmissibleArrow_tensor_left_iff hMGU).mpr
    (((isAdmissibleArrow_tensor_right_iff hMGU).mp hh).relocate hρ)

/-- **An arrow over `A^⊥, B^⊥ ⅋ C, Λ`** is an arrow over `A^⊥, B^⊥, C, Λ`, with the last two at the
children. -/
theorem isArrow_curried_iff :
    IsArrow ((A.dual, a) :: (.par B.dual C, q) :: Λ) h ↔
      IsArrow ((A.dual, a) :: (B.dual, child q .left) :: (C, child q .right) :: Λ) h := by
  have p₁ : ((A.dual, a) :: (Formula.par B.dual C, q) :: Λ).Perm
      ((.par B.dual C, q) :: (A.dual, a) :: Λ) := List.Perm.swap _ _ _
  have p₂ : ((B.dual, child q .left) :: (C, child q .right) :: (A.dual, a) :: Λ).Perm
      ((A.dual, a) :: (B.dual, child q .left) :: (C, child q .right) :: Λ) :=
    ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
  have e := isArrow_par_iff (C := B.dual) (D := C) (w := q) (Γ := (A.dual, a) :: Λ) (Φ := h) hMGU
  exact ⟨fun hh => (e.mpr (hh.perm p₁)).perm p₂, fun hh => (e.mp (hh.perm p₂.symm)).perm p₁.symm⟩

theorem isAdmissibleArrow_curried_iff :
    IsAdmissibleArrow ((A.dual, a) :: (.par B.dual C, q) :: Λ) h ↔
      IsAdmissibleArrow ((A.dual, a) :: (B.dual, child q .left) :: (C, child q .right) :: Λ) h := by
  have p₁ : ((A.dual, a) :: (Formula.par B.dual C, q) :: Λ).Perm
      ((.par B.dual C, q) :: (A.dual, a) :: Λ) := List.Perm.swap _ _ _
  have p₂ : ((B.dual, child q .left) :: (C, child q .right) :: (A.dual, a) :: Λ).Perm
      ((A.dual, a) :: (B.dual, child q .left) :: (C, child q .right) :: Λ) :=
    ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
  have e := isAdmissibleArrow_par_iff (C := B.dual) (D := C) (w := q) (Γ := (A.dual, a) :: Λ)
    (Φ := h) hMGU
  exact ⟨fun hh => (e.mpr (hh.perm p₁)).perm p₂, fun hh => (e.mp (hh.perm p₂.symm)).perm p₁.symm⟩

/-- **Currying**: a relocation that moves the three entries sends the arrows over
`(A ⊗ B)^⊥, C, Λ` to those over `A^⊥, B^⊥ ⅋ C, Λ'`. M0, twice. -/
theorem IsArrow.curry (hh : IsArrow (((Formula.tensor A B).dual, x) :: (C, c) :: Λ) h)
    (hρ : Moves ρ ((A.dual, child x .left) :: (B.dual, child x .right) :: (C, c) :: Λ)
      ((A.dual, a) :: (B.dual, child q .left) :: (C, child q .right) :: Λ')) :
    IsArrow ((A.dual, a) :: (.par B.dual C, q) :: Λ') (ρ.relocate h) :=
  (isArrow_curried_iff hMGU).mpr
    (((isArrow_par_iff (C := A.dual) (D := B.dual) hMGU).mpr hh).relocate hρ)

theorem IsAdmissibleArrow.curry
    (hh : IsAdmissibleArrow (((Formula.tensor A B).dual, x) :: (C, c) :: Λ) h)
    (hρ : Moves ρ ((A.dual, child x .left) :: (B.dual, child x .right) :: (C, c) :: Λ)
      ((A.dual, a) :: (B.dual, child q .left) :: (C, child q .right) :: Λ')) :
    IsAdmissibleArrow ((A.dual, a) :: (.par B.dual C, q) :: Λ') (ρ.relocate h) :=
  (isAdmissibleArrow_curried_iff hMGU).mpr
    (((isAdmissibleArrow_par_iff (C := A.dual) (D := B.dual) hMGU).mpr hh).relocate hρ)

/-- **And back.** -/
theorem IsArrow.uncurry (hh : IsArrow ((A.dual, a) :: (.par B.dual C, q) :: Λ) h)
    (hρ : Moves ρ ((A.dual, a) :: (B.dual, child q .left) :: (C, child q .right) :: Λ)
      ((A.dual, child x .left) :: (B.dual, child x .right) :: (C, c) :: Λ')) :
    IsArrow (((Formula.tensor A B).dual, x) :: (C, c) :: Λ') (ρ.relocate h) :=
  (isArrow_par_iff (C := A.dual) (D := B.dual) hMGU).mp
    (((isArrow_curried_iff hMGU).mp hh).relocate hρ)

theorem IsAdmissibleArrow.uncurry
    (hh : IsAdmissibleArrow ((A.dual, a) :: (.par B.dual C, q) :: Λ) h)
    (hρ : Moves ρ ((A.dual, a) :: (B.dual, child q .left) :: (C, child q .right) :: Λ)
      ((A.dual, child x .left) :: (B.dual, child x .right) :: (C, c) :: Λ')) :
    IsAdmissibleArrow (((Formula.tensor A B).dual, x) :: (C, c) :: Λ') (ρ.relocate h) :=
  (isAdmissibleArrow_par_iff (C := A.dual) (D := B.dual) hMGU).mp
    (((isAdmissibleArrow_curried_iff hMGU).mp hh).relocate hρ)

end Relocations

/-! ## Naturality along the factors -/

section Natural

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C E E' C' D' D : Formula} {w w' v v' : SequentVertex} {Γ Γ' Δ Δ' Ξ Ξ' Λ Λ' Θ : Placement}
  {f g h k : RawConstellation signature} {ρ : SiteRelocation}

/-- **Two addresses of an apart placement, and their children.** -/
theorem placedApart_two_children_iff :
    PlacedApart ((C, child w .left) :: (D, child w .right) :: (C', child v .left) ::
      (D', child v .right) :: Θ) ↔ PlacedApart ((E, w) :: (E', v) :: Θ) := by
  have p : ((E, w) :: (C', child v .left) :: (D', child v .right) :: Θ : Placement).Perm
      ((C', child v .left) :: (D', child v .right) :: (E, w) :: Θ) :=
    (List.perm_middle (l₁ := [(C', child v .left), (D', child v .right)]) (a := (E, w))
      (l₂ := Θ)).symm
  have e₁ : PlacedApart ((C, child w .left) :: (D, child w .right) :: (C', child v .left) ::
      (D', child v .right) :: Θ) ↔
      PlacedApart ((E, w) :: (C', child v .left) :: (D', child v .right) :: Θ) :=
    placedApart_children_iff
  have e₂ : PlacedApart ((C', child v .left) :: (D', child v .right) :: (E, w) :: Θ) ↔
      PlacedApart ((E', v) :: (E, w) :: Θ) := placedApart_children_iff
  exact e₁.trans (⟨fun h => placedApart_perm (List.Perm.swap _ _ _) (e₂.mp (placedApart_perm p h)),
    fun h => placedApart_perm p.symm (e₂.mpr (placedApart_perm (List.Perm.swap _ _ _) h))⟩)

/-- **The cuts of a tensor, one after the other, relocated**: for `f` over `(A, a), Γ`, `g` over
`(B, b), Δ` and `h` over `(A^⊥, a'), (B^⊥, b'), Λ`, the cut of `h` with `g` and then with `f`
commutes with a relocation that moves the four cut addresses, up to the sites of plain rays. -/
theorem two_comps_relocate {a a' b b' a₁ a₁' b₁ b₁' : SequentVertex}
    (hap : PlacedApart ((A, a) :: (A, a') :: (B, b) :: (B, b') :: (Γ ++ (Δ ++ Λ))))
    (hf : placed ((A, a) :: Γ) f) (hg : placed ((B, b) :: Δ) g)
    (hh : placed ((A.dual, a') :: (B.dual, b') :: Λ) h) (ha : ρ.MovesBelow a a₁)
    (ha' : ρ.MovesBelow a' a₁') (hb : ρ.MovesBelow b b₁) (hb' : ρ.MovesBelow b' b₁') :
    PlainSiteEquivalent
      (wiredCut hMGU A a₁ a₁' (ρ.relocate f)
        (wiredCut hMGU B b₁ b₁' (ρ.relocate g) (ρ.relocate h)))
      (ρ.relocate (wiredCut hMGU A a a' f (wiredCut hMGU B b b' g h))) := by
  have hap₁ : PlacedApart ((B, b) :: (B, b') :: (Δ ++ ((A.dual, a') :: Λ))) := by
    have h₁ : PlacedApart ((A, a') :: (B, b) :: (B, b') :: (Δ ++ Λ)) := by
      refine placedApart_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.sublist_append_right _ _))))
    have p : ((A, a') :: (B, b) :: (B, b') :: (Δ ++ Λ)).Perm
        ((B, b) :: (B, b') :: (Δ ++ ((A, a') :: Λ))) :=
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).trans
        ((List.perm_middle.symm.cons _).cons _)
    refine placedApart_of_snd_sublist ?_ (placedApart_perm p h₁)
    simp only [List.map_cons, List.map_append]
    exact List.Sublist.refl _
  have hap₂ : PlacedApart ((A, a) :: (A, a') :: (Γ ++ (Δ ++ Λ))) := by
    refine placedApart_of_snd_sublist ?_ hap
    simp only [List.map_cons, List.map_append]
    exact .cons_cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
  have hh' : placed ((B.dual, b') :: (A.dual, a') :: Λ) h := placed_perm (List.Perm.swap _ _ _) hh
  have hX : placed ((A.dual, a') :: (Δ ++ Λ)) (wiredCut hMGU B b b' g h) :=
    placed_perm List.perm_middle (wiredCut_mem hMGU hap₁ hg hh')
  have e₁ := comp_relocate_single hMGU hap₂ hf hX ha ha'
  have e₂ := comp_relocate_single hMGU hap₁ hg hh' hb hb'
  exact (comp_congr hMGU (PlainSiteEquivalent.refl _) e₂).trans e₁

/-- **The symmetry is natural along the factors**: for a relocation that exchanges the children of
`w` and of `v`, the cut of the exchanged union with the exchanged arrow is the relocated cut, up to
the sites of plain rays. No admissibility. By P1, on both sides. -/
theorem tensor_symm_natural
    (hap : PlacedApart ((.tensor A B, w) :: (.tensor A B, v) :: (Γ ++ (Λ ++ Δ))))
    (hf : IsArrow ((A, child w .left) :: Γ) f) (hg : IsArrow ((B, child w .right) :: Δ) g)
    (hh : IsArrow (((Formula.tensor A B).dual, v) :: Λ) h)
    (hwl : ρ.MovesBelow (child w .left) (child w' .right))
    (hwr : ρ.MovesBelow (child w .right) (child w' .left))
    (hvl : ρ.MovesBelow (child v .left) (child v' .right))
    (hvr : ρ.MovesBelow (child v .right) (child v' .left))
    (hΓ : Moves ρ Γ Γ') (hΔ : Moves ρ Δ Δ') (hΛ : Moves ρ Λ Λ') :
    PlainSiteEquivalent
      (wiredCut hMGU (.tensor B A) w' v' ((ρ.relocate g).disjointUnion (ρ.relocate f))
        (ρ.relocate h))
      (ρ.relocate (wiredCut hMGU (.tensor A B) w v (f.disjointUnion g) h)) := by
  -- the addresses, at the children and moved
  have hapc : PlacedApart ((A, child w .left) :: (B, child w .right) :: (A, child v .left) ::
      (B, child v .right) :: (Γ ++ (Λ ++ Δ))) := placedApart_two_children_iff.mpr hap
  have hapm : PlacedApart ((A, child w' .right) :: (B, child w' .left) :: (A, child v' .right) ::
      (B, child v' .left) :: (Γ' ++ (Λ' ++ Δ'))) :=
    (Moves.cons A hwl (.cons B hwr (.cons A hvl (.cons B hvr (hΓ.append (hΛ.append hΔ)))))
      ).placedApart hapc
  have hap' : PlacedApart ((.tensor B A, w') :: (.tensor B A, v') :: (Δ' ++ (Λ' ++ Γ'))) := by
    refine (placedApart_two_children_iff (C := B) (D := A) (C' := B) (D' := A)).mp
      (placedApart_perm ?_ hapm)
    have q : (Γ' ++ (Λ' ++ Δ')).Perm (Δ' ++ (Λ' ++ Γ')) := by
      refine List.perm_append_comm.trans ((List.perm_append_comm.append_right Γ').trans ?_)
      rw [List.append_assoc]
    exact (List.Perm.swap _ _ _).trans (.cons _ (.cons _ ((List.Perm.swap _ _ _).trans
      (.cons _ (.cons _ q)))))
  -- the arrow, over the two duals
  have hh' : placed ((A.dual, child v .left) :: (B.dual, child v .right) :: Λ) h :=
    ((isArrow_par_iff (C := A.dual) (D := B.dual) hMGU).mpr hh).mem
  have hρh : IsArrow (((Formula.tensor B A).dual, v') :: Λ') (ρ.relocate h) :=
    hh.tensor_symm hMGU (.cons A.dual hvl (.cons B.dual hvr hΛ))
  -- the two sides, as two cuts
  have e₁ := (wiredCut_tensor hMGU hap hf.mem hg.mem hh.mem).2
  have e₂ := (wiredCut_tensor hMGU hap' ((Moves.cons B hwr hΔ).placed_iff.mpr hg.mem)
    ((Moves.cons A hwl hΓ).placed_iff.mpr hf.mem) hρh.mem).1
  have hap₄ : PlacedApart ((A, child w .left) :: (A, child v .left) :: (B, child w .right) ::
      (B, child v .right) :: (Γ ++ (Δ ++ Λ))) := by
    have q : (Γ ++ (Λ ++ Δ)).Perm (Γ ++ (Δ ++ Λ)) := List.perm_append_comm.append_left Γ
    exact placedApart_perm (.cons _ ((List.Perm.swap _ _ _).trans (.cons _ (.cons _
      (.cons _ q))))) hapc
  have e₃ := two_comps_relocate hMGU hap₄ hf.mem hg.mem hh' hwl hvl hwr hvr
  exact ((PlainSiteEquivalent.of_equivalent e₂).trans e₃).trans
    ((PlainSiteEquivalent.of_equivalent e₁).relocate ρ).symm

/-- **Two cuts, one after the other, are a member.** -/
theorem two_comps_mem {a a' b b' : SequentVertex}
    (hap : PlacedApart ((A, a) :: (A, a') :: (B, b) :: (B, b') :: (Γ ++ (Δ ++ Λ))))
    (hf : placed ((A, a) :: Γ) f) (hg : placed ((B, b) :: Δ) g)
    (hh : placed ((A.dual, a') :: (B.dual, b') :: Λ) h) :
    placed (Γ ++ (Δ ++ Λ)) (wiredCut hMGU A a a' f (wiredCut hMGU B b b' g h)) := by
  have hap₁ : PlacedApart ((B, b) :: (B, b') :: (Δ ++ ((A.dual, a') :: Λ))) := by
    have h₁ : PlacedApart ((A, a') :: (B, b) :: (B, b') :: (Δ ++ Λ)) := by
      refine placedApart_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.sublist_append_right _ _))))
    have p : ((A, a') :: (B, b) :: (B, b') :: (Δ ++ Λ)).Perm
        ((B, b) :: (B, b') :: (Δ ++ ((A, a') :: Λ))) :=
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).trans
        ((List.perm_middle.symm.cons _).cons _)
    refine placedApart_of_snd_sublist ?_ (placedApart_perm p h₁)
    simp only [List.map_cons, List.map_append]
    exact List.Sublist.refl _
  have hap₂ : PlacedApart ((A, a) :: (A, a') :: (Γ ++ (Δ ++ Λ))) := by
    refine placedApart_of_snd_sublist ?_ hap
    simp only [List.map_cons, List.map_append]
    exact .cons_cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
  exact wiredCut_mem hMGU hap₂ hf (placed_perm List.perm_middle
    (wiredCut_mem hMGU hap₁ hg (placed_perm (List.Perm.swap _ _ _) hh)))

/-- **The addresses of three factors bracketed to the left**, at two addresses. -/
theorem apart_left_iff {A' B' : Formula} :
    PlacedApart ((A, child (child w .left) .left) :: (A', child (child v .left) .left) ::
      (B, child (child w .left) .right) :: (B', child (child v .left) .right) ::
      (C, child w .right) :: (C', child v .right) :: Θ) ↔ PlacedApart ((E, w) :: (E', v) :: Θ) := by
  have e₁ : PlacedApart ((A, child w .left) :: (C, child w .right) :: (A', child v .left) ::
      (C', child v .right) :: Θ) ↔ PlacedApart ((E, w) :: (E', v) :: Θ) :=
    placedApart_two_children_iff
  have e₂ : PlacedApart ((A, child (child w .left) .left) :: (B, child (child w .left) .right) ::
      (A', child (child v .left) .left) :: (B', child (child v .left) .right) ::
      (C, child w .right) :: (C', child v .right) :: Θ) ↔
      PlacedApart ((A, child w .left) :: (A', child v .left) :: (C, child w .right) ::
        (C', child v .right) :: Θ) := placedApart_two_children_iff
  exact ⟨fun h => e₁.mp (placedApart_perm (.cons _ (List.Perm.swap _ _ _))
      (e₂.mp (placedApart_perm (.cons _ (List.Perm.swap _ _ _)) h))),
    fun h => placedApart_perm (.cons _ (List.Perm.swap _ _ _))
      (e₂.mpr (placedApart_perm (.cons _ (List.Perm.swap _ _ _)) (e₁.mpr h)))⟩

/-- **And to the right.** -/
theorem apart_right_iff {A' B' : Formula} :
    PlacedApart ((A, child w .left) :: (A', child v .left) ::
      (B, child (child w .right) .left) :: (B', child (child v .right) .left) ::
      (C, child (child w .right) .right) :: (C', child (child v .right) .right) :: Θ) ↔
      PlacedApart ((E, w) :: (E', v) :: Θ) := by
  have e₁ : PlacedApart ((A, child w .left) :: (C, child w .right) :: (A', child v .left) ::
      (C', child v .right) :: Θ) ↔ PlacedApart ((E, w) :: (E', v) :: Θ) :=
    placedApart_two_children_iff
  have e₂ : PlacedApart ((B, child (child w .right) .left) ::
      (C, child (child w .right) .right) :: (B', child (child v .right) .left) ::
      (C', child (child v .right) .right) :: (A, child w .left) :: (A', child v .left) :: Θ) ↔
      PlacedApart ((C, child w .right) :: (C', child v .right) :: (A, child w .left) ::
        (A', child v .left) :: Θ) := placedApart_two_children_iff
  have p₁ : ((A, child w .left) :: (C, child w .right) :: (A', child v .left) ::
      (C', child v .right) :: Θ : Placement).Perm
      ((C, child w .right) :: (C', child v .right) :: (A, child w .left) ::
        (A', child v .left) :: Θ) :=
    (List.Perm.swap _ _ _).trans (.cons _ ((List.perm_middle (l₁ := [(A, child w .left),
      (A', child v .left)]) (a := (C', child v .right)) (l₂ := Θ))))
  have p₂ : ((A, child w .left) :: (A', child v .left) :: (B, child (child w .right) .left) ::
      (B', child (child v .right) .left) :: (C, child (child w .right) .right) ::
      (C', child (child v .right) .right) :: Θ : Placement).Perm
      ((B, child (child w .right) .left) :: (C, child (child w .right) .right) ::
        (B', child (child v .right) .left) :: (C', child (child v .right) .right) ::
        (A, child w .left) :: (A', child v .left) :: Θ) := by
    refine (List.perm_append_comm (l₁ := [(A, child w .left), (A', child v .left)])
      (l₂ := [(B, child (child w .right) .left), (B', child (child v .right) .left),
        (C, child (child w .right) .right), (C', child (child v .right) .right)])).append_right Θ
      |>.trans ?_
    exact .cons _ (List.Perm.swap _ _ _)
  exact ⟨fun h => e₁.mp (placedApart_perm p₁.symm (e₂.mp (placedApart_perm p₂ h))),
    fun h => placedApart_perm p₂.symm (e₂.mpr (placedApart_perm p₁ (e₁.mpr h)))⟩

/-- **The cut of three factors bracketed to the left is three cuts**, up to presentation. P1,
twice. -/
theorem wiredCut_tensor_left
    (hap : PlacedApart ((.tensor (.tensor A B) C, w) :: (.tensor (.tensor A B) C, v) ::
      (Γ ++ (Δ ++ (Ξ ++ Λ)))))
    (hf : placed ((A, child (child w .left) .left) :: Γ) f)
    (hg : placed ((B, child (child w .left) .right) :: Δ) g)
    (hk : placed ((C, child w .right) :: Ξ) k)
    (hh : IsArrow (((Formula.tensor (.tensor A B) C).dual, v) :: Λ) h) :
    (wiredCut hMGU (.tensor (.tensor A B) C) w v ((f.disjointUnion g).disjointUnion k)
      h).PresentationEquivalent
      (wiredCut hMGU A (child (child w .left) .left) (child (child v .left) .left) f
        (wiredCut hMGU B (child (child w .left) .right) (child (child v .left) .right) g
          (wiredCut hMGU C (child w .right) (child v .right) k h))) := by
  have b : PlacedApart ((.tensor A B, child w .left) :: (C, child w .right) ::
      (.tensor A B, child v .left) :: (C, child v .right) :: (Γ ++ (Δ ++ (Ξ ++ Λ)))) :=
    placedApart_two_children_iff.mpr hap
  have b' : PlacedApart ((.tensor A B, child w .left) :: (.tensor A B, child v .left) ::
      (Γ ++ (Δ ++ (Ξ ++ Λ)))) := b.sublist (.cons_cons _ (.cons _ (.cons_cons _ (.cons _
        (List.Sublist.refl _)))))
  have hap₁ : PlacedApart ((.tensor (.tensor A B) C, w) :: (.tensor (.tensor A B) C, v) ::
      ((Γ ++ Δ) ++ (Λ ++ Ξ))) := by
    refine placedApart_perm (.cons _ (.cons _ ?_)) hap
    rw [List.append_assoc]
    exact (List.perm_append_comm.append_left Δ).append_left Γ
  have hap₂ : PlacedApart ((C, child w .right) :: (C, child v .right) ::
      (Ξ ++ (((Formula.tensor A B).dual, child v .left) :: Λ))) := by
    have b₁ : PlacedApart ((C, child w .right) :: (.tensor A B, child v .left) ::
        (C, child v .right) :: (Ξ ++ Λ)) := b.sublist (.cons _ (.cons_cons _ (.cons_cons _
          (.cons_cons _ ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))))))
    have q : ((C, child w .right) :: (.tensor A B, child v .left) :: (C, child v .right) ::
        (Ξ ++ Λ) : Placement).Perm ((C, child w .right) :: (C, child v .right) ::
          (Ξ ++ ((.tensor A B, child v .left) :: Λ))) :=
      .cons _ ((List.Perm.swap _ _ _).trans (.cons _ List.perm_middle.symm))
    refine placedApart_of_snd_sublist ?_ (placedApart_perm q b₁)
    simp only [List.map_cons, List.map_append]
    exact List.Sublist.refl _
  have hap₃ : PlacedApart ((.tensor A B, child w .left) :: (.tensor A B, child v .left) ::
      (Γ ++ ((Ξ ++ Λ) ++ Δ))) :=
    placedApart_perm (.cons _ (.cons _ (List.perm_append_comm.append_left Γ))) b'
  have hapT : PlacedApart ((.tensor A B, child w .left) :: (Γ ++ Δ)) :=
    b'.sublist (.cons_cons _ (.cons _ ((List.Sublist.refl Γ).append
      (List.sublist_append_left Δ _))))
  have hfg : placed ((.tensor A B, child w .left) :: (Γ ++ Δ)) (f.disjointUnion g) :=
    placed_tensor hMGU hapT hf hg
  have hh' : placed ((C.dual, child v .right) :: ((Formula.tensor A B).dual, child v .left) :: Λ)
      h := placed_perm (List.Perm.swap _ _ _)
    ((isArrow_par_iff (C := (Formula.tensor A B).dual) (D := C.dual) hMGU).mpr hh).mem
  have hY : placed (((Formula.tensor A B).dual, child v .left) :: (Ξ ++ Λ))
      (wiredCut hMGU C (child w .right) (child v .right) k h) :=
    placed_perm List.perm_middle (wiredCut_mem hMGU hap₂ hk hh')
  obtain ⟨e₁⟩ := (wiredCut_tensor hMGU hap₁ hfg hk hh.mem).2
  obtain ⟨e₂⟩ := (wiredCut_tensor hMGU hap₃ hf hg hY).2
  exact ⟨e₁.trans e₂⟩

/-- **And of three factors bracketed to the right.** -/
theorem wiredCut_tensor_right
    (hap : PlacedApart ((.tensor A (.tensor B C), w) :: (.tensor A (.tensor B C), v) ::
      (Γ ++ (Δ ++ (Ξ ++ Λ)))))
    (hf : placed ((A, child w .left) :: Γ) f)
    (hg : placed ((B, child (child w .right) .left) :: Δ) g)
    (hk : placed ((C, child (child w .right) .right) :: Ξ) k)
    (hh : IsArrow (((Formula.tensor A (.tensor B C)).dual, v) :: Λ) h) :
    (wiredCut hMGU (.tensor A (.tensor B C)) w v (f.disjointUnion (g.disjointUnion k))
      h).PresentationEquivalent
      (wiredCut hMGU A (child w .left) (child v .left) f
        (wiredCut hMGU B (child (child w .right) .left) (child (child v .right) .left) g
          (wiredCut hMGU C (child (child w .right) .right) (child (child v .right) .right) k
            h))) := by
  have b : PlacedApart ((A, child w .left) :: (.tensor B C, child w .right) ::
      (A, child v .left) :: (.tensor B C, child v .right) :: (Γ ++ (Δ ++ (Ξ ++ Λ)))) :=
    placedApart_two_children_iff.mpr hap
  have hap₁ : PlacedApart ((.tensor A (.tensor B C), w) :: (.tensor A (.tensor B C), v) ::
      (Γ ++ (Λ ++ (Δ ++ Ξ)))) := by
    refine placedApart_perm (.cons _ (.cons _ (List.Perm.append_left Γ ?_))) hap
    rw [← List.append_assoc]
    exact List.perm_append_comm
  have hap₂ : PlacedApart ((.tensor B C, child w .right) :: (.tensor B C, child v .right) ::
      (Δ ++ (((A.dual, child v .left) :: Λ) ++ Ξ))) := by
    have b₁ : PlacedApart ((.tensor B C, child w .right) :: (A, child v .left) ::
        (.tensor B C, child v .right) :: (Δ ++ (Ξ ++ Λ))) := b.sublist (.cons _ (.cons_cons _
          (.cons_cons _ (.cons_cons _ (List.sublist_append_right _ _)))))
    have q : ((.tensor B C, child w .right) :: (A, child v .left) ::
        (.tensor B C, child v .right) :: (Δ ++ (Ξ ++ Λ)) : Placement).Perm
        ((.tensor B C, child w .right) :: (.tensor B C, child v .right) ::
          (Δ ++ (((A, child v .left) :: Λ) ++ Ξ))) := by
      refine .cons _ ((List.Perm.swap _ _ _).trans (.cons _ ?_))
      refine List.perm_middle.symm.trans (List.Perm.append_left Δ ?_)
      exact (List.perm_append_comm (l₁ := Ξ) (l₂ := Λ)).cons _
    refine placedApart_of_snd_sublist ?_ (placedApart_perm q b₁)
    simp only [List.map_cons, List.map_append]
    exact List.Sublist.refl _
  have hapT : PlacedApart ((.tensor B C, child w .right) :: (Δ ++ Ξ)) := by
    refine placedApart_of_snd_sublist ?_ b
    simp only [List.map_cons, List.map_append]
    exact .cons _ (.cons_cons _ (.cons _ (.cons _ (((List.Sublist.refl _).append
      (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)))))
  have hgk : placed ((.tensor B C, child w .right) :: (Δ ++ Ξ)) (g.disjointUnion k) :=
    placed_tensor hMGU hapT hg hk
  have hh' : placed (((Formula.tensor B C).dual, child v .right) :: ((A.dual, child v .left) :: Λ))
      h := placed_perm (List.Perm.swap _ _ _)
    ((isArrow_par_iff (C := A.dual) (D := (Formula.tensor B C).dual) hMGU).mpr hh).mem
  obtain ⟨e₁⟩ := (wiredCut_tensor hMGU hap₁ hf hgk hh.mem).2
  obtain ⟨e₂⟩ := wiredCut_congr_equivalent hMGU (B := A) (b := child w .left)
    (b' := child v .left) ⟨RawConstellation.PresentationEquiv.refl f⟩
    (wiredCut_tensor hMGU hap₂ hg hk hh').2
  exact ⟨e₁.trans e₂⟩

/-- **Three cuts, one after the other, relocated**, up to the sites of plain rays. -/
theorem three_comps_relocate {a a' b b' c c' a₁ a₁' b₁ b₁' c₁ c₁' : SequentVertex}
    (hap : PlacedApart ((A, a) :: (A, a') :: (B, b) :: (B, b') :: (C, c) :: (C, c') ::
      (Γ ++ (Δ ++ (Ξ ++ Λ)))))
    (hf : placed ((A, a) :: Γ) f) (hg : placed ((B, b) :: Δ) g) (hk : placed ((C, c) :: Ξ) k)
    (hh : placed ((A.dual, a') :: (B.dual, b') :: (C.dual, c') :: Λ) h)
    (ha : ρ.MovesBelow a a₁) (ha' : ρ.MovesBelow a' a₁') (hb : ρ.MovesBelow b b₁)
    (hb' : ρ.MovesBelow b' b₁') (hc : ρ.MovesBelow c c₁) (hc' : ρ.MovesBelow c' c₁') :
    PlainSiteEquivalent
      (wiredCut hMGU A a₁ a₁' (ρ.relocate f) (wiredCut hMGU B b₁ b₁' (ρ.relocate g)
        (wiredCut hMGU C c₁ c₁' (ρ.relocate k) (ρ.relocate h))))
      (ρ.relocate (wiredCut hMGU A a a' f (wiredCut hMGU B b b' g
        (wiredCut hMGU C c c' k h)))) := by
  have hap₁ : PlacedApart ((B, b) :: (B, b') :: (C, c) :: (C, c') ::
      (Δ ++ (Ξ ++ ((A.dual, a') :: Λ)))) := by
    have h₁ : PlacedApart ((A, a') :: (B, b) :: (B, b') :: (C, c) :: (C, c') ::
        (Δ ++ (Ξ ++ Λ))) := hap.sublist (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
          (.cons_cons _ (.cons_cons _ (List.sublist_append_right _ _)))))))
    have q : ((A, a') :: (B, b) :: (B, b') :: (C, c) :: (C, c') :: (Δ ++ (Ξ ++ Λ)) :
        Placement).Perm ((B, b) :: (B, b') :: (C, c) :: (C, c') ::
          (Δ ++ (Ξ ++ ((A, a') :: Λ)))) := by
      refine (List.perm_middle (l₁ := [(B, b), (B, b'), (C, c), (C, c')]) (a := (A, a'))
        (l₂ := Δ ++ (Ξ ++ Λ))).symm.trans ?_
      refine .cons _ (.cons _ (.cons _ (.cons _ ?_)))
      exact List.perm_middle.symm.trans (List.perm_middle.symm.append_left Δ)
    refine placedApart_of_snd_sublist ?_ (placedApart_perm q h₁)
    simp only [List.map_cons, List.map_append]
    exact List.Sublist.refl _
  have hap₂ : PlacedApart ((A, a) :: (A, a') :: (Γ ++ (Δ ++ (Ξ ++ Λ)))) :=
    hap.sublist (.cons_cons _ (.cons_cons _ (.cons _ (.cons _ (.cons _ (.cons _
      (List.Sublist.refl _)))))))
  have hh' : placed ((B.dual, b') :: (C.dual, c') :: (A.dual, a') :: Λ) h :=
    placed_perm ((List.Perm.swap _ _ _).trans (.cons _ (List.Perm.swap _ _ _))) hh
  have e₁ := two_comps_relocate hMGU hap₁ hg hk hh' hb hb' hc hc'
  have hZ : placed ((A.dual, a') :: (Δ ++ (Ξ ++ Λ)))
      (wiredCut hMGU B b b' g (wiredCut hMGU C c c' k h)) :=
    placed_perm ((List.perm_middle.append_left Δ).trans List.perm_middle)
      (two_comps_mem hMGU hap₁ hg hk hh')
  exact (comp_congr hMGU (PlainSiteEquivalent.refl _) e₁).trans
    (comp_relocate_single hMGU hap₂ hf hZ ha ha')

/-- **The associativity is natural along the factors**: for a relocation that moves the three
factors at `w` and at `v`, from bracketed to the left to bracketed to the right, the cut of the
rebracketed union with the moved arrow is the relocated cut, up to the sites of plain rays. No
admissibility. By P1, twice on each side. -/
theorem tensor_assoc_natural
    (hap : PlacedApart ((.tensor (.tensor A B) C, w) :: (.tensor (.tensor A B) C, v) ::
      (Γ ++ (Δ ++ (Ξ ++ Λ)))))
    (hf : IsArrow ((A, child (child w .left) .left) :: Γ) f)
    (hg : IsArrow ((B, child (child w .left) .right) :: Δ) g)
    (hk : IsArrow ((C, child w .right) :: Ξ) k)
    (hh : IsArrow (((Formula.tensor (.tensor A B) C).dual, v) :: Λ) h)
    (hwA : ρ.MovesBelow (child (child w .left) .left) (child w' .left))
    (hwB : ρ.MovesBelow (child (child w .left) .right) (child (child w' .right) .left))
    (hwC : ρ.MovesBelow (child w .right) (child (child w' .right) .right))
    (hvA : ρ.MovesBelow (child (child v .left) .left) (child v' .left))
    (hvB : ρ.MovesBelow (child (child v .left) .right) (child (child v' .right) .left))
    (hvC : ρ.MovesBelow (child v .right) (child (child v' .right) .right))
    (hΓ : Moves ρ Γ Γ') (hΔ : Moves ρ Δ Δ') (hΞ : Moves ρ Ξ Ξ') (hΛ : Moves ρ Λ Λ') :
    PlainSiteEquivalent
      (wiredCut hMGU (.tensor A (.tensor B C)) w' v'
        ((ρ.relocate f).disjointUnion ((ρ.relocate g).disjointUnion (ρ.relocate k)))
        (ρ.relocate h))
      (ρ.relocate (wiredCut hMGU (.tensor (.tensor A B) C) w v
        ((f.disjointUnion g).disjointUnion k) h)) := by
  have hapc := (apart_left_iff (A := A) (A' := A) (B := B) (B' := B) (C := C) (C' := C)).mpr hap
  have hapm := (Moves.cons A hwA (.cons A hvA (.cons B hwB (.cons B hvB (.cons C hwC (.cons C hvC
    (hΓ.append (hΔ.append (hΞ.append hΛ))))))))).placedApart hapc
  have hap' : PlacedApart ((.tensor A (.tensor B C), w') :: (.tensor A (.tensor B C), v') ::
      (Γ' ++ (Δ' ++ (Ξ' ++ Λ')))) := apart_right_iff.mp hapm
  have hh' := ((isArrow_tensor_left_iff hMGU).mp hh).mem
  have hρh : IsArrow (((Formula.tensor A (.tensor B C)).dual, v') :: Λ') (ρ.relocate h) :=
    hh.tensor_assoc hMGU (.cons A.dual hvA (.cons B.dual hvB (.cons C.dual hvC hΛ)))
  have e₁ := PlainSiteEquivalent.of_equivalent
    (wiredCut_tensor_left hMGU hap hf.mem hg.mem hk.mem hh)
  have e₂ := PlainSiteEquivalent.of_equivalent (wiredCut_tensor_right hMGU hap'
    ((Moves.cons A hwA hΓ).placed_iff.mpr hf.mem) ((Moves.cons B hwB hΔ).placed_iff.mpr hg.mem)
    ((Moves.cons C hwC hΞ).placed_iff.mpr hk.mem) hρh)
  have e₃ := three_comps_relocate hMGU hapc hf.mem hg.mem hk.mem hh' hwA hvA hwB hvB hwC hvC
  exact (e₂.trans e₃).trans (e₁.relocate ρ).symm

end Natural

end TranscendentalSyntax.MLL.ProbeMultiplicative
