import Probe.PolycategoryCategory

/-!
# Probe (research only, #58 C3): currying, on the category of admissible morphisms (P5)

Track P, stage P5, third part. A morphism `A ⊗ B → C` at the roots is an arrow over `A^⊥, B^⊥, C`,
with the first two at the children of the root `0`, and a morphism `A → B^⊥ ⅋ C` is one with the
last two at the children of the root `1` (M0, twice). So the relocation `curryReloc` sends the one
to the other (`rootCurry`), and `uncurryReloc` back (`rootUncurry`):
- for all morphisms, and for the admissible ones (`rootCurry_isMorphism`, `rootCurry_isAdmissible`,
  and back);
- they are inverse **on the nose** (`rootUncurry_rootCurry`, `rootCurry_rootUncurry`).

**Naturality**, up to `PlainSiteEquivalent`, for `f : A ⊗ B → C` admissible:
- in `A` (`rootCurry_natural_left`): `a ⊗ B` then `f`, curried, is `a` then `f` curried, for every
  morphism `a : A' → A`;
- in `C` (`rootCurry_natural_right`): `f` then `c`, curried, is `f` curried and then `B^⊥ ⅋ c`, for
  every morphism `c : C → C'`.

Both use the step of the cut at a tensor (P1; on the side of the par, `wiredCut_par_union`, the same
by (CO)), the unit law at `B^⊥`, for which `f` must be admissible at that entry, and (EQ).
`rootCurry_laws` collects them for the admissible morphisms, with `B^⊥ ⅋ C` for the internal hom.
Naturality in `B` is not proved; by hand, it is a consequence of the universal property of the
cotensor in the polycategory (`Probe/PolycategoryTensor.lean`).

`hMGU` appears where a composite or M0 does. **Not claimed:** units of the tensor; any law not in
`CurryingLaws`. Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL
without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves)
open ProbeFrozenCut (IsMorphism IsAdmissible AdmissibleAt AllArrows AdmissibleArrows placed_perm
  placedApart_perm placedApart_of_snd_sublist wiredCut wiredCut_mem wiredCut_congr_equivalent
  wiredCut_swap rootComp rootOut rootIn rootOut_moves rootIn_moves rootIdent rootIdent_isAdmissible
  exists_moves relocate_back movesBelow_of_moves_pair)

/-! ## The cut of a par with a union -/

section Par

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {w v : SequentVertex} {Γ Δ Λ : Placement} {P Q G : RawConstellation signature}

/-- **The `⅋`/`⊗` step, wired**: for `G` over `(C ⅋ D, w), Λ`, and `P` over `(C^⊥, v.left), Γ` and
`Q` over `(D^⊥, v.right), Δ`, the wired cut along `C ⅋ D` of `G` with the union `P ⊎ Q` is the two
wired cuts of `G`, with `P` along `C` and then with `Q` along `D`, up to presentation. The wired
step `wiredCut_tensor`, read on the other side by (CO). -/
theorem wiredCut_par_union
    (hap : PlacedApart ((.par C D, w) :: (.par C D, v) :: (Λ ++ (Γ ++ Δ))))
    (hG : IsArrow ((.par C D, w) :: Λ) G) (hP : IsArrow ((C.dual, child v .left) :: Γ) P)
    (hQ : IsArrow ((D.dual, child v .right) :: Δ) Q) :
    (wiredCut hMGU (.par C D) w v G (P.disjointUnion Q)).PresentationEquivalent
      (wiredCut hMGU D (child w .right) (child v .right)
        (wiredCut hMGU C (child w .left) (child v .left) G P) Q) := by
  -- the addresses
  have b : PlacedApart ((C, child w .left) :: (D, child w .right) :: (C, child v .left) ::
      (D, child v .right) :: (Λ ++ (Γ ++ Δ))) := placedApart_two_children_iff.mpr hap
  have hap₂ : PlacedApart ((.tensor C.dual D.dual, v) :: (.tensor C.dual D.dual, w) ::
      (Γ ++ (Λ ++ Δ))) := by
    have q : ((.par C D, w) :: (.par C D, v) :: (Λ ++ (Γ ++ Δ)) : Placement).Perm
        ((.par C D, v) :: (.par C D, w) :: (Γ ++ (Λ ++ Δ))) := by
      refine (List.Perm.swap _ _ _).trans (.cons _ (.cons _ ?_))
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right Δ
    refine placedApart_of_snd_sublist ?_ (placedApart_perm q hap)
    simp only [List.map_cons, List.map_append]
    exact List.Sublist.refl _
  have hapT : PlacedApart ((.tensor C.dual D.dual, v) :: (Γ ++ Δ)) := by
    refine placedApart_of_snd_sublist ?_ hap
    simp only [List.map_cons, List.map_append]
    exact .cons _ (.cons_cons _ (List.sublist_append_right _ _))
  have hap₃ : PlacedApart ((C, child w .left) :: (C, child v .left) ::
      (((D, child w .right) :: Λ) ++ Γ)) := by
    have b₁ : PlacedApart ((C, child w .left) :: (D, child w .right) :: (C, child v .left) ::
        (Λ ++ Γ)) := by
      refine placedApart_of_snd_sublist ?_ b
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ ((List.Sublist.refl _).append
        (List.sublist_append_left _ _)))))
    exact placedApart_perm (.cons _ (List.Perm.swap _ _ _)) b₁
  have hap₄ : PlacedApart ((D, child w .right) :: (D, child v .right) :: ((Λ ++ Γ) ++ Δ)) := by
    rw [List.append_assoc]
    exact b.sublist (.cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _))))
  -- the arrows
  have hPQ : placed ((.tensor C.dual D.dual, v) :: (Γ ++ Δ)) (P.disjointUnion Q) :=
    placed_tensor hMGU hapT hP.mem hQ.mem
  have hG' : placed (((Formula.tensor C.dual D.dual).dual, w) :: Λ) G := by
    show placed ((Formula.par C.dual.dual D.dual.dual, w) :: Λ) G
    rw [Formula.dual_dual, Formula.dual_dual]
    exact hG.mem
  have hG₂ : placed ((C, child w .left) :: ((D, child w .right) :: Λ)) G :=
    ((isArrow_par_iff hMGU).mpr hG).mem
  have hX : placed ((D, child w .right) :: (Λ ++ Γ))
      (wiredCut hMGU C (child w .left) (child v .left) G P) :=
    wiredCut_mem hMGU (Γ := (D, child w .right) :: Λ) hap₃ hG₂ hP.mem
  obtain ⟨e₁⟩ := wiredCut_swap hMGU hap hG.mem hPQ
  obtain ⟨e₂⟩ := (wiredCut_tensor hMGU hap₂ hP.mem hQ.mem hG').1
  obtain ⟨e₃⟩ := wiredCut_congr_equivalent hMGU (B := D.dual) (b := child v .right)
    (b' := child w .right) ⟨RawConstellation.PresentationEquiv.refl Q⟩
    (wiredCut_swap hMGU (Γ := (D, child w .right) :: Λ) hap₃ hG₂ hP.mem)
  obtain ⟨e₄⟩ := wiredCut_swap hMGU hap₄ hX hQ.mem
  exact ⟨((e₁.trans e₂).trans e₃.symm).trans e₄.symm⟩

end Par

/-! ## Currying at the roots -/

section Curry

theorem exists_curryReloc : ∃ κ : SiteRelocation,
    κ.MovesBelow (child (0, []) .left) (0, []) ∧
      κ.MovesBelow (child (0, []) .right) (child (1, []) .left) ∧
        κ.MovesBelow (1, []) (child (1, []) .right) := by
  obtain ⟨κ, hκ⟩ := exists_moves
    (Θ := [(.atom 0, child (0, []) .left), (.atom 0, child (0, []) .right), (.atom 0, (1, []))])
    (Θ' := [(.atom 0, (0, [])), (.atom 0, child (1, []) .left), (.atom 0, child (1, []) .right)])
    rfl (placedApart_of_apartB (by decide)) (placedApart_of_apartB (by decide))
  cases hκ with
  | cons _ h₁ t =>
    cases t with
    | cons _ h₂ t =>
      cases t with
      | cons _ h₃ _ => exact ⟨κ, h₁, h₂, h₃⟩

theorem exists_uncurryReloc : ∃ κ : SiteRelocation,
    κ.MovesBelow (0, []) (child (0, []) .left) ∧
      κ.MovesBelow (child (1, []) .left) (child (0, []) .right) ∧
        κ.MovesBelow (child (1, []) .right) (1, []) := by
  obtain ⟨κ, hκ⟩ := exists_moves
    (Θ := [(.atom 0, (0, [])), (.atom 0, child (1, []) .left), (.atom 0, child (1, []) .right)])
    (Θ' := [(.atom 0, child (0, []) .left), (.atom 0, child (0, []) .right), (.atom 0, (1, []))])
    rfl (placedApart_of_apartB (by decide)) (placedApart_of_apartB (by decide))
  cases hκ with
  | cons _ h₁ t =>
    cases t with
    | cons _ h₂ t =>
      cases t with
      | cons _ h₃ _ => exact ⟨κ, h₁, h₂, h₃⟩

/-- **The relocation of currying**: `A^⊥` from the left child of the root `0` to the root `0`, `B^⊥`
from its right child to the left child of the root `1`, and `C` from the root `1` to its right
child. -/
noncomputable def curryReloc : SiteRelocation := Classical.choose exists_curryReloc

/-- **And back.** -/
noncomputable def uncurryReloc : SiteRelocation := Classical.choose exists_uncurryReloc

/-- **Currying**, at the roots: `(A ⊗ B → C)` to `(A → B^⊥ ⅋ C)`, by a relocation. -/
noncomputable def rootCurry (f : RawConstellation signature) : RawConstellation signature :=
  curryReloc.relocate f

noncomputable def rootUncurry (f : RawConstellation signature) : RawConstellation signature :=
  uncurryReloc.relocate f

variable {A A' B C C' : Formula} {f g a c : RawConstellation signature}

theorem curryReloc_moves (A B C : Formula) : Moves curryReloc
    [(A.dual, child (0, []) .left), (B.dual, child (0, []) .right), (C, (1, []))]
    [(A.dual, (0, [])), (B.dual, child (1, []) .left), (C, child (1, []) .right)] :=
  have h := Classical.choose_spec exists_curryReloc
  .cons _ h.1 (.cons _ h.2.1 (.cons _ h.2.2 .nil))

theorem uncurryReloc_moves (A B C : Formula) : Moves uncurryReloc
    [(A.dual, (0, [])), (B.dual, child (1, []) .left), (C, child (1, []) .right)]
    [(A.dual, child (0, []) .left), (B.dual, child (0, []) .right), (C, (1, []))] :=
  have h := Classical.choose_spec exists_uncurryReloc
  .cons _ h.1 (.cons _ h.2.1 (.cons _ h.2.2 .nil))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **A morphism `A ⊗ B → C` is an arrow over `A^⊥, B^⊥, C`**, at the children of the root `0`. -/
theorem isArrow_of_tensor_morphism (hf : IsMorphism (.tensor A B) C (0, []) (1, []) f) :
    IsArrow [(A.dual, child (0, []) .left), (B.dual, child (0, []) .right), (C, (1, []))] f :=
  (isArrow_par_iff (C := A.dual) (D := B.dual) hMGU).mpr (isMorphism_iff_isArrow.mp hf)

include hMGU in
/-- **A morphism `A → B^⊥ ⅋ C` is an arrow over `A^⊥, B^⊥, C`**, at the children of the root
`1`. -/
theorem isArrow_of_par_morphism (hf : IsMorphism A (.par B.dual C) (0, []) (1, []) f) :
    IsArrow [(A.dual, (0, [])), (B.dual, child (1, []) .left), (C, child (1, []) .right)] f :=
  (isArrow_curried_iff hMGU).mp (isMorphism_iff_isArrow.mp hf)

include hMGU in
theorem rootCurry_isMorphism (hf : IsMorphism (.tensor A B) C (0, []) (1, []) f) :
    IsMorphism A (.par B.dual C) (0, []) (1, []) (rootCurry f) :=
  isMorphism_iff_isArrow.mpr ((isMorphism_iff_isArrow.mp hf).curry hMGU (curryReloc_moves A B C))

include hMGU in
theorem rootCurry_isAdmissible (hf : IsAdmissible (.tensor A B) C (0, []) (1, []) f) :
    IsAdmissible A (.par B.dual C) (0, []) (1, []) (rootCurry f) :=
  isAdmissible_iff_isAdmissibleArrow.mpr
    ((isAdmissible_iff_isAdmissibleArrow.mp hf).curry hMGU (curryReloc_moves A B C))

include hMGU in
theorem rootUncurry_isMorphism (hf : IsMorphism A (.par B.dual C) (0, []) (1, []) f) :
    IsMorphism (.tensor A B) C (0, []) (1, []) (rootUncurry f) :=
  isMorphism_iff_isArrow.mpr
    ((isMorphism_iff_isArrow.mp hf).uncurry hMGU (uncurryReloc_moves A B C))

include hMGU in
theorem rootUncurry_isAdmissible (hf : IsAdmissible A (.par B.dual C) (0, []) (1, []) f) :
    IsAdmissible (.tensor A B) C (0, []) (1, []) (rootUncurry f) :=
  isAdmissible_iff_isAdmissibleArrow.mpr
    ((isAdmissible_iff_isAdmissibleArrow.mp hf).uncurry hMGU (uncurryReloc_moves A B C))

include hMGU in
/-- **The two are inverse, on the nose.** -/
theorem rootUncurry_rootCurry (hf : IsMorphism (.tensor A B) C (0, []) (1, []) f) :
    rootUncurry (rootCurry f) = f :=
  relocate_back (curryReloc_moves A B C) (uncurryReloc_moves A B C)
    (isArrow_of_tensor_morphism hMGU hf).mem.1.2

include hMGU in
theorem rootCurry_rootUncurry (hf : IsMorphism A (.par B.dual C) (0, []) (1, []) f) :
    rootCurry (rootUncurry f) = f :=
  relocate_back (uncurryReloc_moves A B C) (curryReloc_moves A B C)
    (isArrow_of_par_morphism hMGU hf).mem.1.2

theorem rootIn_movesBelow : rootIn.MovesBelow (0, []) (3, []) ∧ rootIn.MovesBelow (1, []) (1, []) :=
  movesBelow_of_moves_pair (rootIn_moves (.atom 0) (.atom 0))

theorem rootOut_movesBelow :
    rootOut.MovesBelow (0, []) (0, []) ∧ rootOut.MovesBelow (1, []) (2, []) :=
  movesBelow_of_moves_pair (rootOut_moves (.atom 0) (.atom 0))

/-- **Currying is natural in `A`**: for a morphism `a : A' → A` and `f : A ⊗ B → C`, admissible, the
composite of `a ⊗ B` with `f`, curried, is the composite of `a` with `f` curried. By P1, the unit
law at `B^⊥`, and (EQ). -/
theorem rootCurry_natural_left (ha : IsMorphism A' A (0, []) (1, []) a)
    (hf : IsAdmissible (.tensor A B) C (0, []) (1, []) f) :
    PlainSiteEquivalent
      (rootCurry (rootComp hMGU (.tensor A B) (tensorMor a (rootIdent B)) f))
      (rootComp hMGU A a (rootCurry f)) := by
  have hf₀ := isArrow_of_tensor_morphism hMGU hf.morphism
  -- the operands of the composition
  have hX : IsMorphism A' A (child (0, []) .left) (child (2, []) .left)
      (putAt (child (0, []) .left) (child (2, []) .left) a) :=
    putAt_isMorphism ha (apart_of_apartB (by decide))
  have hY : IsMorphism B B (child (0, []) .right) (child (2, []) .right)
      (putAt (child (0, []) .right) (child (2, []) .right) (rootIdent B)) :=
    putAt_isMorphism (rootIdent_isMorphism B) (apart_of_apartB (by decide))
  have hout : rootOut.relocate (tensorMor a (rootIdent B)) =
      (putAt (child (0, []) .left) (child (2, []) .left) a).disjointUnion
        (putAt (child (0, []) .right) (child (2, []) .right) (rootIdent B)) := by
    rw [tensorMor_eq ha (rootIdent_isMorphism B), SiteRelocation.relocate_disjointUnion,
      relocate_putAt ha (apart_of_apartB (by decide)) (rootOut_movesBelow.1.child .left)
        (rootOut_movesBelow.2.child .left),
      relocate_putAt (rootIdent_isMorphism B) (apart_of_apartB (by decide))
        (rootOut_movesBelow.1.child .right) (rootOut_movesBelow.2.child .right)]
  have hF : IsArrow (((Formula.tensor A B).dual, ((3 : Nat), [])) :: [(C, (1, []))])
      (rootIn.relocate f) := (isMorphism_iff_isArrow.mp hf.morphism).relocate (rootIn_moves _ _)
  have hmF : Moves rootIn
      [(A.dual, child (0, []) .left), (B.dual, child (0, []) .right), (C, (1, []))]
      [(A.dual, child (3, []) .left), (B.dual, child (3, []) .right), (C, (1, []))] :=
    .cons _ (rootIn_movesBelow.1.child .left) (.cons _ (rootIn_movesBelow.1.child .right)
      (.cons _ rootIn_movesBelow.2 .nil))
  have hF₀ := hf₀.relocate hmF
  -- the tensor step
  have e₁ := (wiredCut_tensor hMGU (C := A) (D := B) (w := (2, [])) (v := (3, []))
    (Γ := [(A'.dual, child (0, []) .left)]) (Λ := [(C, (1, []))])
    (Δ := [(B.dual, child (0, []) .right)])
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_append, List.map_nil]; decide))
    (placed_perm (List.Perm.swap _ _ _) hX.mem) (placed_perm (List.Perm.swap _ _ _) hY.mem)
    hF.mem).2
  -- the unit law at `B^⊥`
  have hB : AdmissibleAt B.dual (child (3, []) .right) (rootIn.relocate f) :=
    (ProbeFrozenCut.admissibleAt_relocate hf₀.mem.1.2 (rootIn_movesBelow.1.child .right)).mpr
      (admissibleAt_par_iff.mp hf.input).2
  obtain ⟨ρ, hρ⟩ := exists_moves
    (Θ := [(A.dual, child (3, []) .left), (B.dual, child (3, []) .right), (C, (1, []))])
    (Θ' := [(A.dual, child (3, []) .left), (B.dual, child (0, []) .right), (C, (1, []))]) rfl
    hF₀.apart (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
  have hρ' : Moves ρ ((B.dual, child (3, []) .right) :: [(A.dual, child (3, []) .left),
      (C, (1, []))]) ((B.dual, child (0, []) .right) :: [(A.dual, child (3, []) .left),
      (C, (1, []))]) := by
    cases hρ with
    | cons _ h₁ t =>
      cases t with
      | cons _ h₂ t => exact .cons _ h₂ (.cons _ h₁ t)
  have e₂ := identity_comp hMGU (A := B.dual) (x := child (2, []) .right)
    (y := child (0, []) .right) (w := child (3, []) .right)
    (Γ := [(A.dual, child (3, []) .left), (C, (1, []))])
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
    (hF₀.perm (List.Perm.swap _ _ _)) hB hρ'
  rw [← etaWires_dual B (child (0, []) .right) (child (2, []) .right), Formula.dual_dual] at e₂
  rw [putAt_rootIdent (x := child (0, []) .right) (y := child (2, []) .right) B
    (apart_of_apartB (by decide))] at hout e₁
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := wiredCut_congr_equivalent hMGU (B := A) (b := child (2, []) .left)
    (b' := child (3, []) .left) (f := putAt (child (0, []) .left) (child (2, []) .left) a)
    ⟨RawConstellation.PresentationEquiv.refl _⟩ e₂
  -- moved to the roots
  have hG : IsArrow ((A.dual, child (3, []) .left) :: [(B.dual, child (0, []) .right),
      (C, (1, []))]) (ρ.relocate (rootIn.relocate f)) := hF₀.relocate hρ
  obtain ⟨σ₁, h₁⟩ := exists_moves
    (Θ := [(A, child (2, []) .left), (A'.dual, child (0, []) .left)])
    (Θ' := [(A, (2, [])), (A'.dual, (0, []))]) rfl
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
  obtain ⟨σ₂, h₂⟩ := exists_moves
    (Θ := [(A.dual, child (3, []) .left), (B.dual, child (0, []) .right), (C, (1, []))])
    (Θ' := [(A.dual, (3, [])), (B.dual, child (1, []) .left), (C, child (1, []) .right)]) rfl
    hG.apart (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
  have e₃ := comp_equivariant hMGU (A := A) (w := child (2, []) .left) (v := child (3, []) .left)
    (w₁ := (2, [])) (v₁ := (3, [])) (Γ := [(A'.dual, child (0, []) .left)])
    (Δ := [(B.dual, child (0, []) .right), (C, (1, []))]) (Γ' := [(A'.dual, (0, []))])
    (Δ' := [(B.dual, child (1, []) .left), (C, child (1, []) .right)]) (σ := curryReloc)
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_append, List.map_nil]; decide))
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_append, List.map_nil]; decide))
    ((isMorphism_iff_isArrow.mp hX).perm (List.Perm.swap _ _ _)) hG h₁ h₂
    (curryReloc_moves A' B C)
  -- the operands are those of the composition at the roots
  have k₁ : σ₁.relocate (putAt (child (0, []) .left) (child (2, []) .left) a) =
      rootOut.relocate a := by
    rw [relocate_putAt ha (apart_of_apartB (by decide)) (movesBelow_of_moves_pair h₁).2
      (movesBelow_of_moves_pair h₁).1]
    exact putAt_eq ha rootOut_movesBelow.1 rootOut_movesBelow.2
  have k₂ : σ₂.relocate (ρ.relocate (rootIn.relocate f)) = rootIn.relocate (rootCurry f) := by
    obtain ⟨τ₁, t₁⟩ := exists_moves (Θ := [(A.dual, child (0, []) .left),
        (B.dual, child (0, []) .right), (C, (1, []))])
      (Θ' := [(A.dual, child (3, []) .left), (B.dual, child (0, []) .right), (C, (1, []))]) rfl
      hf₀.apart hG.apart
    obtain ⟨τ, t⟩ := exists_moves (Θ := [(A.dual, child (0, []) .left),
        (B.dual, child (0, []) .right), (C, (1, []))])
      (Θ' := [(A.dual, (3, [])), (B.dual, child (1, []) .left), (C, child (1, []) .right)]) rfl
      hf₀.apart (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
    have hmC : Moves rootIn
        [(A.dual, (0, [])), (B.dual, child (1, []) .left), (C, child (1, []) .right)]
        [(A.dual, (3, [])), (B.dual, child (1, []) .left), (C, child (1, []) .right)] :=
      .cons _ rootIn_movesBelow.1 (.cons _ (rootIn_movesBelow.2.child .left)
        (.cons _ (rootIn_movesBelow.2.child .right) .nil))
    rw [hf₀.relocate_relocate hmF hρ t₁, hf₀.relocate_relocate t₁ h₂ t]
    exact (hf₀.relocate_relocate (curryReloc_moves A B C) hmC t).symm
  rw [k₁, k₂] at e₃
  have e₄ : PlainSiteEquivalent (rootComp hMGU (.tensor A B) (tensorMor a (rootIdent B)) f)
      (wiredCut hMGU A (child (2, []) .left) (child (3, []) .left)
        (putAt (child (0, []) .left) (child (2, []) .left) a)
        (ρ.relocate (rootIn.relocate f))) := by
    unfold rootComp
    rw [hout]
    exact PlainSiteEquivalent.of_equivalent ⟨e₁.trans e₂⟩
  exact (e₄.relocate curryReloc).trans e₃.symm

/-- **Currying is natural in `C`**: for `f : A ⊗ B → C`, admissible, and a morphism `c : C → C'`,
the composite of `f` with `c`, curried, is the composite of `f` curried with `B^⊥ ⅋ c`. By the
`⅋`/`⊗` step, the unit law at `B^⊥`, and (EQ). -/
theorem rootCurry_natural_right (hf : IsAdmissible (.tensor A B) C (0, []) (1, []) f)
    (hc : IsMorphism C C' (0, []) (1, []) c) :
    PlainSiteEquivalent (rootCurry (rootComp hMGU C f c))
      (rootComp hMGU (.par B.dual C) (rootCurry f) (tensorMor (rootIdent B.dual) c)) := by
  have hf₀ := isArrow_of_tensor_morphism hMGU hf.morphism
  -- the operands of the composition on the right
  have hP : IsMorphism B.dual B.dual (child (3, []) .left) (child (1, []) .left)
      (putAt (child (3, []) .left) (child (1, []) .left) (rootIdent B.dual)) :=
    putAt_isMorphism (rootIdent_isMorphism B.dual) (apart_of_apartB (by decide))
  have hQ : IsMorphism C C' (child (3, []) .right) (child (1, []) .right)
      (putAt (child (3, []) .right) (child (1, []) .right) c) :=
    putAt_isMorphism hc (apart_of_apartB (by decide))
  have hin : rootIn.relocate (tensorMor (rootIdent B.dual) c) =
      (putAt (child (3, []) .left) (child (1, []) .left) (rootIdent B.dual)).disjointUnion
        (putAt (child (3, []) .right) (child (1, []) .right) c) := by
    rw [tensorMor_eq (rootIdent_isMorphism B.dual) hc, SiteRelocation.relocate_disjointUnion,
      relocate_putAt (rootIdent_isMorphism B.dual) (apart_of_apartB (by decide))
        (rootIn_movesBelow.1.child .left) (rootIn_movesBelow.2.child .left),
      relocate_putAt hc (apart_of_apartB (by decide)) (rootIn_movesBelow.1.child .right)
        (rootIn_movesBelow.2.child .right)]
  have hmG : Moves rootOut
      [(A.dual, (0, [])), (B.dual, child (1, []) .left), (C, child (1, []) .right)]
      [(A.dual, (0, [])), (B.dual, child (2, []) .left), (C, child (2, []) .right)] :=
    .cons _ rootOut_movesBelow.1 (.cons _ (rootOut_movesBelow.2.child .left)
      (.cons _ (rootOut_movesBelow.2.child .right) .nil))
  have hcf := hf₀.relocate (curryReloc_moves A B C)
  have hG₀ : IsArrow [(A.dual, (0, [])), (B.dual, child (2, []) .left), (C, child (2, []) .right)]
      (rootOut.relocate (rootCurry f)) := hcf.relocate hmG
  have hG : IsArrow ((.par B.dual C, ((2 : Nat), [])) :: [(A.dual, (0, []))])
      (rootOut.relocate (rootCurry f)) :=
    ((isArrow_curried_iff hMGU).mpr hG₀).perm (List.Perm.swap _ _ _)
  -- the par step
  have hQ' : IsArrow ((C.dual, child (3, []) .right) :: [(C', child (1, []) .right)])
      (putAt (child (3, []) .right) (child (1, []) .right) c) := isMorphism_iff_isArrow.mp hQ
  have hP' : IsArrow ((B.dual.dual, child (3, []) .left) :: [(B.dual, child (1, []) .left)])
      (putAt (child (3, []) .left) (child (1, []) .left) (rootIdent B.dual)) :=
    isMorphism_iff_isArrow.mp hP
  obtain ⟨e₁⟩ := wiredCut_par_union hMGU (C := B.dual) (D := C) (w := (2, [])) (v := (3, []))
    (Λ := [(A.dual, (0, []))]) (Γ := [(B.dual, child (1, []) .left)])
    (Δ := [(C', child (1, []) .right)])
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_append, List.map_nil]; decide))
    hG hP' hQ'
  -- the unit law at `B^⊥`
  have hB : AdmissibleAt B.dual (child (2, []) .left) (rootOut.relocate (rootCurry f)) :=
    (ProbeFrozenCut.admissibleAt_relocate hcf.mem.1.2 (rootOut_movesBelow.2.child .left)).mpr
      ((ProbeFrozenCut.admissibleAt_relocate hf₀.mem.1.2
        (Classical.choose_spec exists_curryReloc).2.1).mpr (admissibleAt_par_iff.mp hf.input).2)
  have hG₁ : IsArrow ((B.dual, child (2, []) .left) :: [(C, child (2, []) .right),
      (A.dual, (0, []))]) (rootOut.relocate (rootCurry f)) :=
    hG₀.perm ((List.Perm.swap _ _ _).trans (.cons _ (List.Perm.swap _ _ _)))
  obtain ⟨ρ, hρ⟩ := exists_moves
    (Θ := [(B.dual, child (2, []) .left), (C, child (2, []) .right), (A.dual, (0, []))])
    (Θ' := [(B.dual, child (1, []) .left), (C, child (2, []) .right), (A.dual, (0, []))]) rfl
    hG₁.apart (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
  have e₂ := comp_identity hMGU (A := B.dual) (w := child (2, []) .left)
    (x := child (3, []) .left) (y := child (1, []) .left)
    (Γ := [(C, child (2, []) .right), (A.dual, (0, []))])
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide)) hG₁ hB hρ
  rw [← putAt_rootIdent (x := child (3, []) .left) (y := child (1, []) .left) B.dual
    (apart_of_apartB (by decide))] at e₂
  obtain ⟨e₂⟩ := wiredCut_congr_equivalent hMGU (B := C) (b := child (2, []) .right)
    (b' := child (3, []) .right) (g := putAt (child (3, []) .right) (child (1, []) .right) c) e₂
    ⟨RawConstellation.PresentationEquiv.refl _⟩
  -- the composition on the left, curried
  have hmO : Moves rootOut
      [(A.dual, child (0, []) .left), (B.dual, child (0, []) .right), (C, (1, []))]
      [(A.dual, child (0, []) .left), (B.dual, child (0, []) .right), (C, (2, []))] :=
    .cons _ (rootOut_movesBelow.1.child .left) (.cons _ (rootOut_movesBelow.1.child .right)
      (.cons _ rootOut_movesBelow.2 .nil))
  have hO := hf₀.relocate hmO
  have hO' : IsArrow ((C, ((2 : Nat), [])) :: [(A.dual, child (0, []) .left),
      (B.dual, child (0, []) .right)]) (rootOut.relocate f) :=
    hO.perm ((List.perm_append_singleton (C, ((2 : Nat), [])) [(A.dual, child (0, []) .left),
      (B.dual, child (0, []) .right)]))
  have hI : IsMorphism C C' (3, []) (1, []) (rootIn.relocate c) :=
    isMorphism_iff_isArrow.mpr ((isMorphism_iff_isArrow.mp hc).relocate (rootIn_moves _ _))
  obtain ⟨σ₁, h₁⟩ := exists_moves
    (Θ := [(C, (2, [])), (A.dual, child (0, []) .left), (B.dual, child (0, []) .right)])
    (Θ' := [(C, child (2, []) .right), (A.dual, (0, [])), (B.dual, child (1, []) .left)]) rfl
    hO'.apart (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
  obtain ⟨σ₂, h₂⟩ := exists_moves (Θ := [(C.dual, (3, [])), (C', (1, []))])
    (Θ' := [(C.dual, child (3, []) .right), (C', child (1, []) .right)]) rfl hI.apart hQ.apart
  have e₃ := comp_equivariant hMGU (A := C) (w := (2, [])) (v := (3, []))
    (w₁ := child (2, []) .right) (v₁ := child (3, []) .right)
    (Γ := [(A.dual, child (0, []) .left), (B.dual, child (0, []) .right)]) (Δ := [(C', (1, []))])
    (Γ' := [(A.dual, (0, [])), (B.dual, child (1, []) .left)])
    (Δ' := [(C', child (1, []) .right)]) (σ := curryReloc)
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_append, List.map_nil]; decide))
    (placedApart_of_apartB (by simp only [List.map_cons, List.map_append, List.map_nil]; decide))
    hO' (isMorphism_iff_isArrow.mp hI) h₁ h₂ (curryReloc_moves A B C')
  -- the operands agree
  have k₂ : σ₂.relocate (rootIn.relocate c) =
      putAt (child (3, []) .right) (child (1, []) .right) c := by
    rw [← putAt_eq hc rootIn_movesBelow.1 rootIn_movesBelow.2]
    exact relocate_putAt hc (apart_of_apartB (by decide)) (movesBelow_of_moves_pair h₂).1
      (movesBelow_of_moves_pair h₂).2
  have k₁ : σ₁.relocate (rootOut.relocate f) =
      ρ.relocate (rootOut.relocate (rootCurry f)) := by
    obtain ⟨τ, t⟩ := exists_moves (Θ := [(A.dual, child (0, []) .left),
        (B.dual, child (0, []) .right), (C, (1, []))])
      (Θ' := [(A.dual, (0, [])), (B.dual, child (1, []) .left), (C, child (2, []) .right)]) rfl
      hf₀.apart (placedApart_of_apartB (by simp only [List.map_cons, List.map_nil]; decide))
    obtain ⟨τ₁, t₁⟩ := exists_moves (Θ := [(A.dual, child (0, []) .left),
        (B.dual, child (0, []) .right), (C, (1, []))])
      (Θ' := [(A.dual, (0, [])), (B.dual, child (2, []) .left), (C, child (2, []) .right)]) rfl
      hf₀.apart hG₀.apart
    have hs : Moves σ₁
        [(A.dual, child (0, []) .left), (B.dual, child (0, []) .right), (C, (2, []))]
        [(A.dual, (0, [])), (B.dual, child (1, []) .left), (C, child (2, []) .right)] := by
      cases h₁ with
      | cons _ hC t' =>
        cases t' with
        | cons _ hA t' =>
          cases t' with
          | cons _ hB' _ => exact .cons _ hA (.cons _ hB' (.cons _ hC .nil))
    have hr : Moves ρ
        [(A.dual, (0, [])), (B.dual, child (2, []) .left), (C, child (2, []) .right)]
        [(A.dual, (0, [])), (B.dual, child (1, []) .left), (C, child (2, []) .right)] := by
      cases hρ with
      | cons _ hB' t' =>
        cases t' with
        | cons _ hC t' =>
          cases t' with
          | cons _ hA _ => exact .cons _ hA (.cons _ hB' (.cons _ hC .nil))
    rw [hf₀.relocate_relocate hmO hs t]
    have e : rootOut.relocate (rootCurry f) = τ₁.relocate f :=
      hf₀.relocate_relocate (curryReloc_moves A B C) hmG t₁
    rw [e, hf₀.relocate_relocate t₁ hr t]
  rw [k₁, k₂] at e₃
  have e₄ : PlainSiteEquivalent
      (rootComp hMGU (.par B.dual C) (rootCurry f) (tensorMor (rootIdent B.dual) c))
      (wiredCut hMGU C (child (2, []) .right) (child (3, []) .right)
        (ρ.relocate (rootOut.relocate (rootCurry f)))
        (putAt (child (3, []) .right) (child (1, []) .right) c)) := by
    unfold rootComp
    rw [hin]
    exact PlainSiteEquivalent.of_equivalent ⟨e₁.trans e₂⟩
  exact e₃.symm.trans e₄.symm

/-- **The laws of currying**, with no quotient: a bijection between the arrows from `tensor A B` to
`C` and those from `A` to `hom B C`, with inverses on the nose, natural in `A` and in `C`. -/
structure CurryingLaws {Obj Arr : Type} (Hom : Obj → Obj → Arr → Prop) (Same : Arr → Arr → Prop)
    (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr) (tensor : Obj → Obj → Obj)
    (tensorArr : Arr → Arr → Arr) (hom : Obj → Obj → Obj) (homArr : Obj → Arr → Arr)
    (curry uncurry : Arr → Arr) : Prop where
  curry_mem : ∀ {A B C f}, Hom (tensor A B) C f → Hom A (hom B C) (curry f)
  uncurry_mem : ∀ {A B C f}, Hom A (hom B C) f → Hom (tensor A B) C (uncurry f)
  curry_congr : ∀ {f f'}, Same f f' → Same (curry f) (curry f')
  uncurry_congr : ∀ {f f'}, Same f f' → Same (uncurry f) (uncurry f')
  uncurry_curry : ∀ {A B C f}, Hom (tensor A B) C f → uncurry (curry f) = f
  curry_uncurry : ∀ {A B C f}, Hom A (hom B C) f → curry (uncurry f) = f
  natural_left : ∀ {A A' B C a f}, Hom A' A a → Hom (tensor A B) C f →
    Same (curry (comp (tensor A B) (tensorArr a (ident B)) f)) (comp A a (curry f))
  natural_right : ∀ {A B C C' f c}, Hom (tensor A B) C f → Hom C C' c →
    Same (curry (comp C f c)) (comp (hom B C) (curry f) (homArr B c))

/-- **The currying of the admissible morphisms**: from `A ⊗ B → C` to `A → B^⊥ ⅋ C`. -/
theorem rootCurry_laws : CurryingLaws AdmissibleArrows PlainSiteEquivalent (rootComp hMGU) rootIdent
    Formula.tensor tensorMor (fun B C => .par B.dual C) (fun B c => tensorMor (rootIdent B.dual) c)
    rootCurry rootUncurry where
  curry_mem hf := rootCurry_isAdmissible hMGU hf
  uncurry_mem hf := rootUncurry_isAdmissible hMGU hf
  curry_congr e := e.relocate curryReloc
  uncurry_congr e := e.relocate uncurryReloc
  uncurry_curry hf := rootUncurry_rootCurry hMGU hf.morphism
  curry_uncurry hf := rootCurry_rootUncurry hMGU hf.morphism
  natural_left ha hf := rootCurry_natural_left hMGU ha.morphism hf
  natural_right hf hc := rootCurry_natural_right hMGU hf hc.morphism

end Curry

end TranscendentalSyntax.MLL.ProbeMultiplicative
