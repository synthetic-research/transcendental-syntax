import Experiments.LocalisedStellar.KernelRepresentability
import Experiments.LocalisedStellar.ArrowStarPolycategory

/-!
# The localised stellar model: all arrows up to the kernel of `N`, a `∗`-polycategory

`LocalisedStellar.ArrowStarPolycategory` makes the classes of arrows over the root placements into
Shulman's `X`-ary `∗`-polycategory for `X = {0} × N` (Definition 7.2 of arXiv 1806.06082, as
transcribed in `LocalisedStellar.StarPolycategoryLaws`): all arrows without the identities, the
admissible arrows with them. Here the hom-sets of all arrows are divided further by `~N` (`KerNorm`,
`LocalisedStellar.NormalisationKernel`), and the result is compared with the admissible arrows. In
the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**All arrows up to `~N`, with units** (`kernelArrows_rightStarUnits`).
- `HomN Γ` is the hom-set of all arrows over the root placement of `Γ` divided by `KerRel`, `~N` on
  representatives (`kerSetoid`). The operations pass to the classes: the action `homActN`, well
  defined because `N` commutes with naming (`norm_named`, `kerNorm_act`); the composition
  `homCompN`, the wired cut after naming (`kerNorm_repComp`, from `kerNorm_wiredCut`); and the
  identity `homIdentN`, the canonical identity at the roots `0` and `1`.
- Without the identities the laws pass along the quotient map (`kernelArrows_rightStar`, through
  `RightStarPolycategory.of_surjective`). For the arrows up to the equality the unit law holds
  exactly at the admissible entries; up to `~N` it holds for all arrows
  (`kerNorm_repComp_unit_left`, `kerNorm_repComp_unit_right`, from `kerNorm_unit` through
  `kerNorm_unit_moved`). Shulman's unit axioms, literally: `kernelArrows_unit_left_last`,
  `kernelArrows_unit_right_first`.

**`N` is an isomorphism onto the admissible arrows** (`kernelIso`, a `StarIsoUnits`). The class of
`f` up to `~N` goes to the class of `N f`, an admissible arrow (`kernelToAdmissible`, `normHom`),
well defined because `~N` is the kernel of `N`; the inverse is the inclusion of the admissible
arrows (`admissibleToKernel`, `admissibleHom`). They are inverse, since every arrow is `~N` to its
normal form and `N` is the identity on admissible arrows, up to presentation; the map commutes with
the action (`norm_act`), the composition (`norm_comp`, through `norm_repComp`) and the identities.
At the empty list the map keeps each representative (`kernelIso_nil`): every arrow over the empty
placement is admissible (`isAdmissibleArrow_nil`). The chosen tensor and cotensor at the roots, a
tensor and a cotensor for the admissible arrows up to the equality and for all arrows up to `~N`
(`rootTensor_isTensor`, `rootTensor_isTensorN`, `rootCotensor_isCotensor`,
`rootCotensor_isCotensorN`), correspond under the map (`kernelIso_tensor`, `kernelIso_tensor_inv`,
`kernelIso_cotensor`, `kernelIso_cotensor_inv`), and so does composing with them
(`kernelIso_comp_tensor`, `kernelIso_comp_cotensor`).

**Not claimed.** The passage from `X = {0} × N` to `N × N` (Shulman's Theorem 7.9) is not built;
nor are coherence laws, freeness, or units of the tensor. Nothing is claimed of the `(0, 0)`-ary
hom-set beyond `kernelIso_nil`.

`hMGU` is taken by every statement, as its first explicit argument: it is intrinsic, since `N` and
the cuts execute.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.KernelRepresentability`, `LocalisedStellar.NormalisationKernel`,
`LocalisedStellar.ArrowStarPolycategory` and `LocalisedStellar.StarPolycategoryLaws`, through their
theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryKernelStar.lean`, of branch `research/c3-v0-multiplicative` at 97f7640, unchanged
but for these.
- Names: the probe's `compRep` is `repComp`, as in `LocalisedStellar.ArrowStarPolycategory`, with
  `repComp_placement`, `repComp_operands`, `kerNorm_repComp`, `norm_repComp`,
  `kerNorm_repComp_unit_left` and `kerNorm_repComp_unit_right` named after it; the probes' `Moves`
  is `MovesPlacement`.
- Library forms: `exists_movesPlacement` for `exists_moves`; `MovesPlacement.relocate_comp_eq` and
  `MovesPlacement.relocate_self` for `IsArrow.relocate_relocate` and `IsArrow.relocate_self`;
  `PlainSiteEquivalent.wiredCut` for `comp_congr`; `placedApart_of_addresses` for the placement that
  `placedApart_of_snd_perm` gives. The hom-sets and operations of
  `LocalisedStellar.ArrowStarPolycategory` take `hMGU` explicitly (`Hom hMGU K`, `homAct hMGU K`,
  `ClosedClass.isArrow hMGU K`). The tactic `idx_nodup` is local to this module, as there, with the
  core's `List.zipIdx_map_snd` for `map_snd_zipIdx`.
- `RightStarPolycategory.of_surjective` and `StarIsoUnits` are those of
  `LocalisedStellar.StarPolycategoryLaws` (layer 15d).
- Not ported, as no promoted result uses them: the lemmas on `StarIsoUnits` (`toFun_injective`,
  `invFun_injective`, `inv_act`, `inv_comp`, `inv_ident`), `kerNorm_rootPlacement`, `clsN_eq_iff`,
  `clsN_cls_eq_iff`, `homActN_clsN`, `homCompN_clsN`, `kernelToAdmissible_cls`,
  `admissibleToKernel_cls`, `admissibleToKernel_eq_iff`, `norm_nil`, `kerNorm_nil`,
  `clsN_nil_eq_iff` and `kernelIso_nil_inv`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-- **Distinct indices**, for lists built from lists with their indices and single entries: the
membership conditions are linear, and `omega` decides them. -/
local macro "idx_nodup" : tactic => `(tactic| (
  simp only [List.map_append, List.map_cons, List.map_nil, List.zipIdx_map_snd, List.nodup_append,
    List.nodup_cons, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
    List.nodup_nil, or_false, not_false_eq_true, and_true, true_and, List.length_append,
    List.length_cons, List.length_nil, cutIdx]
  repeat' (first | exact List.nodup_range' | apply And.intro)
  all_goals first | exact List.nodup_range' | (intro a ha b hb; omega) | omega))

/-! ## `N` and the operations of P8 -/

section Naming

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Γ Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula} {Q : List (Formula × Nat)}
  {f f' g g' : RawConstellation signature}

/-- **`N` commutes with naming**, up to the sites of plain rays: a naming is a relocation of the
roots. -/
theorem norm_named (hf : IsArrow (rootsAt Γ.zipIdx) f) (hQ : Q.map Prod.fst = Γ)
    (hn : (Q.map Prod.snd).Nodup) :
    PlainSiteEquivalent (norm hMGU (rootsAt Q) (named Q f))
      (named Q (norm hMGU (rootsAt Γ.zipIdx) f)) :=
  norm_relocate hMGU hf (named_moves' hQ hn)

/-- **`~N` passes through a naming.** -/
theorem kerNorm_named (hf : IsArrow (rootsAt Γ.zipIdx) f) (hf' : IsArrow (rootsAt Γ.zipIdx) f')
    (hQ : Q.map Prod.fst = Γ) (hn : (Q.map Prod.snd).Nodup)
    (e : KerNorm hMGU (rootsAt Γ.zipIdx) f f') :
    KerNorm hMGU (rootsAt Q) (named Q f) (named Q f') :=
  (norm_named hMGU hf hQ hn).trans ((e.relocate _).trans (norm_named hMGU hf' hQ hn).symm)

/-- **The placement of a composite, as the cut leaves it**, is its root placement. -/
theorem repComp_placement (Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula) :
    rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) ++
      rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
        Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length)) =
      rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0 := by
  rw [rootPlacement_eq_rootsAt, zipIdx_four, ← rootsAt_append]
  simp only [List.append_assoc]

/-- **The operands of a composite, named and with their cut entries first.** -/
theorem repComp_operands (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f) :
    IsArrow ((A, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) : SequentVertex)) ::
        rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length)) (named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) f) ∧
      IsArrow ((A.dual, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []) : SequentVertex)) ::
        rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
          Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length))) (named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) g) :=
  ⟨(hf.naming (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂)).perm
      (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂),
    (hg.naming (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂)).perm
      (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)⟩

/-- **`~N` is a congruence for the composition of P8.** -/
theorem kerNorm_repComp (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hg' : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g')
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    (hf' : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f')
    (eg : KerNorm hMGU (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g g')
    (ef : KerNorm hMGU (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f f') :
    KerNorm hMGU (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f)
      (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g' f') := by
  obtain ⟨hF, hG⟩ := repComp_operands hg hf
  obtain ⟨hF', hG'⟩ := repComp_operands hg' hf'
  have eF := kerNorm_perm hMGU (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (hf.naming (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (hf'.naming (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (kerNorm_named hMGU hf hf' (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) ef)
  have eG := kerNorm_perm hMGU (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (hg.naming (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (hg'.naming (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (kerNorm_named hMGU hg hg' (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) eg)
  have h := kerNorm_wiredCut hMGU (repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) hF hF' hG hG' eF eG
  rw [repComp_placement] at h
  exact h

/-- **`N` commutes with the composition of P8**, up to the sites of plain rays. -/
theorem norm_repComp (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f) :
    PlainSiteEquivalent (norm hMGU (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0)
        (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f))
      (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ (norm hMGU (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
        (norm hMGU (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)) := by
  obtain ⟨hF, hG⟩ := repComp_operands hg hf
  have h := norm_wiredCut hMGU (repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) hF hG
  rw [repComp_placement] at h
  refine h.trans (PlainSiteEquivalent.wiredCut hMGU ?_ ?_)
  · exact (norm_perm hMGU (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂).symm hF).trans
      (norm_named hMGU hf (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  · exact (norm_perm hMGU (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂).symm hG).trans
      (norm_named hMGU hg (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))

end Naming

/-! ## The unit laws for all arrows, up to `~N` -/

section Units

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The canonical identity is a unit up to `~N`, with the entry moved to the identity's far
end**: the form of `kerNorm_unit` that the unit laws of P8 use. -/
theorem kerNorm_unit_moved {C : Formula} {w x y : SequentVertex} {Γ : Placement}
    {F : RawConstellation signature} {σ : SiteRelocation} (hF : IsArrow ((C, w) :: Γ) F)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hσ : MovesPlacement σ ((C, w) :: Γ) ((C, y) :: Γ)) :
    KerNorm hMGU ((C, y) :: Γ) (wiredCut hMGU C w x F (etaWires C.dual x y)) (σ.relocate F) := by
  have hZ : IsArrow ((C, y) :: Γ) (wiredCut hMGU C w x F (etaWires C.dual x y)) :=
    (cutIdentity_isArrow hMGU hap hF).perm (List.perm_append_singleton _ _)
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := (C, y) :: Γ) (Θ' := (C, w) :: Γ) rfl hZ.apart
    hF.apart [] fun _ _ _ hc =>
      absurd hc List.not_mem_nil
  have e₁ := kerNorm_unit hMGU (List.Perm.refl _) hF hap hρ
  have e₂ : KerNorm hMGU ((C, y) :: Γ)
      (σ.relocate (ρ.relocate (wiredCut hMGU C w x F (etaWires C.dual x y)))) (σ.relocate F) :=
    (norm_relocate hMGU (hZ.relocate hρ) hσ).trans
      ((e₁.relocate _).trans (norm_relocate hMGU hF hσ).symm)
  obtain ⟨τ, hτ, -⟩ := exists_movesPlacement (Θ := (C, y) :: Γ) (Θ' := (C, y) :: Γ) rfl hZ.apart
    hZ.apart [] fun _ _ _ hc =>
      absurd hc List.not_mem_nil
  rw [hρ.relocate_comp_eq hσ hτ hZ.mem.1.2, hτ.relocate_self hZ.mem.1.2] at e₂
  exact e₂

variable {A : Formula} {Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula} {f : RawConstellation signature}

/-- **The left unit law of P8, for all arrows, up to `~N`.** -/
theorem kerNorm_repComp_unit_left (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f) :
    KerNorm hMGU (rootPlacement (Δ₁ ++ Δ₂ ++ [A] ++ []) 0)
      (repComp hMGU A [A] [] Δ₁ Δ₂ (etaWires A (0, []) (1, [])) f)
      (named (ListIso.unitLeft Δ₁ Δ₂ A).pos f) := by
  have hR : rightNames A [A] [] Δ₁ Δ₂ =
      [(A, Δ₁.length + Δ₂.length), (A.dual, cutIdx Δ₁ Δ₂ [A] [] + 1)] := by
    simp [rightNames]
  have hpos : (ListIso.unitLeft Δ₁ Δ₂ A).pos =
      Δ₁.zipIdx ++ (A, Δ₁.length + Δ₂.length) :: Δ₂.zipIdx Δ₁.length := by
    simp [ListIso.unitLeft, ListIso.cast, ListIso.swap]
  have eη : etaWires A ((Δ₁.length + Δ₂.length, []) : SequentVertex)
      (cutIdx Δ₁ Δ₂ [A] [] + 1, []) =
      etaWires A.dual (cutIdx Δ₁ Δ₂ [A] [] + 1, []) (Δ₁.length + Δ₂.length, []) := by
    rw [etaWires_dual, Formula.dual_dual]
  have hab : Δ₁.length + Δ₂.length ≠ cutIdx Δ₁ Δ₂ [A] [] + 1 := by
    unfold cutIdx
    simp only [List.length_cons, List.length_nil]
    omega
  rw [repComp_eq, hR, named_etaWires hab, eη, hpos]
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := rootsAt (leftNames A [A] [] Δ₁ Δ₂))
    (Θ' := rootsAt (Δ₁.zipIdx ++ (A, Δ₁.length + Δ₂.length) :: Δ₂.zipIdx Δ₁.length))
    (by simp [map_fst_rootsAt, leftNames]) (rootsAt_apart (leftNames_nodup A [A] [] Δ₁ Δ₂))
    (rootsAt_apart (by idx_nodup)) [] fun _ _ _ hc =>
      absurd hc List.not_mem_nil
  have hnQ : ((Δ₁.zipIdx ++ (A, Δ₁.length + Δ₂.length) :: Δ₂.zipIdx Δ₁.length).map
      Prod.snd).Nodup := by idx_nodup
  rw [← relocate_named hf (map_fst_leftNames A [A] [] Δ₁ Δ₂) (by simp)
    (leftNames_nodup A [A] [] Δ₁ Δ₂) hnQ hρ]
  have hρ' := moves_cut_front (by
    rw [leftNames, rootsAt_append, rootsAt_cons] at hρ
    rw [rootsAt_append, rootsAt_cons] at hρ
    exact hρ) (by simp [rootsAt])
  rw [← rootsAt_append] at hρ'
  have hF := (hf.naming (map_fst_leftNames A [A] [] Δ₁ Δ₂) (leftNames_nodup A [A] [] Δ₁ Δ₂)).perm
    (rootsAt_leftNames_perm A [A] [] Δ₁ Δ₂)
  have hap := rootsAt_apart_cut₃ (A := A) (B := A) (C := A) (a := cutIdx Δ₁ Δ₂ [A] [])
    (b := cutIdx Δ₁ Δ₂ [A] [] + 1) (c := Δ₁.length + Δ₂.length)
    (X := Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) (by idx_nodup)
  have e := kerNorm_unit_moved hMGU hF hap hρ'
  have hZ := (cutIdentity_isArrow hMGU hap hF).perm (List.perm_append_singleton _ _)
  refine kerNorm_perm hMGU ?_ hZ (hF.relocate hρ') e
  rw [rootPlacement_eq_rootsAt]
  simp only [List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, List.length_append,
    rootsAt_append, rootsAt_cons, Nat.zero_add, List.append_nil]
  exact (List.perm_append_singleton _ _).symm.trans (List.Perm.of_eq (by simp [rootsAt]))

/-- **The right unit law of P8, for all arrows, up to `~N`**: the identity on the left of the cut,
exchanged by (CO). -/
theorem kerNorm_repComp_unit_right (hf : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) f) :
    KerNorm hMGU (rootPlacement ([] ++ [A.dual] ++ Ψ₁ ++ Ψ₂) 0)
      (repComp hMGU A Ψ₁ Ψ₂ [] [A.dual] f (etaWires A (0, []) (1, [])))
      (named (ListIso.unitRight Ψ₁ Ψ₂ A.dual).pos f) := by
  have hL : leftNames A Ψ₁ Ψ₂ [] [A.dual] = [(A, cutIdx [] [A.dual] Ψ₁ Ψ₂), (A.dual, 0)] := by
    simp [leftNames]
  have hpos : (ListIso.unitRight Ψ₁ Ψ₂ A.dual).pos =
      Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++ (A.dual, 0) ::
        Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length) := by
    simp [ListIso.unitRight, ListIso.cast, ListIso.swap]
  have hab : cutIdx [] [A.dual] Ψ₁ Ψ₂ ≠ 0 := by
    unfold cutIdx
    simp only [List.length_cons, List.length_nil]
    omega
  rw [repComp_eq, hL, named_etaWires hab, hpos]
  have hR : rightNames A Ψ₁ Ψ₂ [] [A.dual] =
      Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++
        (A.dual, cutIdx [] [A.dual] Ψ₁ Ψ₂ + 1) ::
          Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length) := rfl
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := rootsAt (rightNames A Ψ₁ Ψ₂ [] [A.dual]))
    (Θ' := rootsAt (Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++ (A.dual, 0) ::
        Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length)))
    (by simp [map_fst_rootsAt, rightNames]) (rootsAt_apart (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual]))
    (rootsAt_apart (by idx_nodup)) [] fun _ _ _ hc =>
      absurd hc List.not_mem_nil
  have hnQ : ((Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++ (A.dual, 0) ::
      Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length)).map
        Prod.snd).Nodup := by idx_nodup
  rw [← relocate_named hf (map_fst_rightNames A Ψ₁ Ψ₂ [] [A.dual]) (by simp)
    (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual]) hnQ hρ]
  have hρ' := moves_cut_front (by
    rw [hR, rootsAt_append, rootsAt_cons] at hρ
    rw [rootsAt_append, rootsAt_cons] at hρ
    exact hρ) (by simp [rootsAt])
  rw [← rootsAt_append] at hρ'
  have hF := (hf.naming (map_fst_rightNames A Ψ₁ Ψ₂ [] [A.dual])
    (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual])).perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ [] [A.dual])
  have hap := rootsAt_apart_cut₃ (A := A.dual) (B := A.dual) (C := A.dual)
    (a := cutIdx [] [A.dual] Ψ₁ Ψ₂ + 1) (b := cutIdx [] [A.dual] Ψ₁ Ψ₂) (c := 0)
    (X := Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++
      Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length)) (by idx_nodup)
  have e := kerNorm_unit_moved hMGU hF hap hρ'
  rw [Formula.dual_dual] at e
  -- the identity on the left, exchanged
  have hE : IsArrow ((A, ((cutIdx [] [A.dual] Ψ₁ Ψ₂, []) : SequentVertex)) ::
      [(A.dual, ((0, []) : SequentVertex))])
      (etaWires A (cutIdx [] [A.dual] Ψ₁ Ψ₂, []) (0, [])) := by
    have h := (etaWires_isAdmissibleArrow A.dual
      (hap.tail.head (A.dual, ((0, []) : SequentVertex)) List.mem_cons_self)).arrow
    rw [Formula.dual_dual] at h
    exact h
  have hc := comp_comm hMGU (A := A)
    (w := ((cutIdx [] [A.dual] Ψ₁ Ψ₂, []) : SequentVertex))
    (v := ((cutIdx [] [A.dual] Ψ₁ Ψ₂ + 1, []) : SequentVertex))
    (placedApart_of_addresses hap) hE hF
  have hZ := (cutIdentity_isArrow hMGU hap hF).perm (List.perm_append_singleton _ _)
  rw [Formula.dual_dual] at hZ
  refine kerNorm_perm hMGU ?_ ?_ (hF.relocate hρ')
    ((kerNorm_of_same hMGU (PlainSiteEquivalent.of_equivalent hc)).trans e)
  · rw [rootPlacement_eq_rootsAt]
    simp only [List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, List.length_append,
      List.length_cons, List.length_nil, rootsAt_append, rootsAt_cons, Nat.zero_add,
      List.nil_append]
    exact List.Perm.of_eq (by simp [rootsAt])
  · exact (IsArrow.congr (PlainSiteEquivalent.of_equivalent hc)).mpr hZ

end Units

/-! ## All arrows up to `~N`: P8's hom-sets of all arrows, divided by `~N` -/

section KernelHom

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Γ' : List Formula} {f g : RawConstellation signature}

/-- **`~N` on P8's classes of all arrows over the root placement of `Γ`.** It does not depend on
the representatives, since it contains the equality (`kerNorm_of_same`). -/
def KerRel (Γ : List Formula) :
    Hom hMGU (isArrow_closed hMGU) Γ → Hom hMGU (isArrow_closed hMGU) Γ → Prop :=
  Quotient.lift₂ (fun f g => KerNorm hMGU (rootPlacement Γ 0) f.1 g.1) fun _ _ _ _ e₁ e₂ =>
    propext ⟨fun h => ((kerNorm_of_same hMGU (Θ := rootPlacement Γ 0) e₁).symm.trans h).trans
        (kerNorm_of_same hMGU e₂),
      fun h => ((kerNorm_of_same hMGU (Θ := rootPlacement Γ 0) e₁).trans h).trans
        (kerNorm_of_same hMGU e₂).symm⟩

theorem kerRel_equivalence (Γ : List Formula) : Equivalence (KerRel hMGU Γ) where
  refl a := Quotient.inductionOn a fun _ => PlainSiteEquivalent.refl _
  symm {a b} := Quotient.inductionOn₂ a b fun _ _ h => PlainSiteEquivalent.symm h
  trans {a b c} := Quotient.inductionOn₃ a b c fun _ _ _ h h' => PlainSiteEquivalent.trans h h'

/-- **The setoid of `~N`**, on P8's hom-set of all arrows. -/
def kerSetoid (Γ : List Formula) : Setoid (Hom hMGU (isArrow_closed hMGU) Γ) :=
  ⟨KerRel hMGU Γ, kerRel_equivalence hMGU Γ⟩

/-- **All arrows over the root placement of `Γ`, up to `~N`**: P8's `Hom` of all arrows, divided
by `~N`. -/
def HomN (Γ : List Formula) : Type := Quotient (kerSetoid hMGU Γ)

/-- **The class up to `~N` of a class up to the equality.** -/
def clsN (a : Hom hMGU (isArrow_closed hMGU) Γ) : HomN hMGU Γ := Quotient.mk (kerSetoid hMGU Γ) a

@[elab_as_elim]
theorem homN_ind {P : HomN hMGU Γ → Prop}
    (h : ∀ f (hf : IsArrow (rootPlacement Γ 0) f),
      P (clsN hMGU ((isArrow_closed hMGU).laws.cls hf)))
    (a : HomN hMGU Γ) : P a :=
  Quotient.ind (fun b => (isArrow_closed hMGU).laws.arrows_ind
    (P := fun b => P (clsN hMGU b)) h b) a

/-- **`~N` is a congruence for P8's action**, on representatives: a naming is a relocation, which
`N` commutes with (`kerNorm_named`). -/
theorem kerNorm_act (σ : ListIso Γ Γ') (hf : IsArrow (rootPlacement Γ 0) f)
    (hg : IsArrow (rootPlacement Γ 0) g) (e : KerNorm hMGU (rootPlacement Γ 0) f g) :
    KerNorm hMGU (rootPlacement Γ' 0) (named σ.pos f) (named σ.pos g) := by
  simp only [rootPlacement_eq_rootsAt] at hf hg e ⊢
  exact kerNorm_perm hMGU (σ.perm.map _) (hf.naming σ.fst σ.nodup) (hg.naming σ.fst σ.nodup)
    (kerNorm_named hMGU hf hg σ.fst σ.nodup e)

theorem kerRel_homAct (σ : ListIso Γ Γ') {a b : Hom hMGU (isArrow_closed hMGU) Γ}
    (e : KerRel hMGU Γ a b) :
    KerRel hMGU Γ' (homAct hMGU (isArrow_closed hMGU) σ a)
      (homAct hMGU (isArrow_closed hMGU) σ b) := by
  revert e
  refine (isArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  refine (isArrow_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
  exact kerNorm_act hMGU σ hf hg

/-- **`~N` is a congruence for P8's composition** (`kerNorm_repComp`). -/
theorem kerRel_homComp (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    {b b' : Hom hMGU (isArrow_closed hMGU) (Ψ₁ ++ A.dual :: Ψ₂)}
    {a a' : Hom hMGU (isArrow_closed hMGU) (Δ₁ ++ A :: Δ₂)}
    (eb : KerRel hMGU _ b b') (ea : KerRel hMGU _ a a') :
    KerRel hMGU _ (homComp hMGU (isArrow_closed hMGU) A b a)
      (homComp hMGU (isArrow_closed hMGU) A b' a') := by
  revert eb ea
  refine (isArrow_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
  refine (isArrow_closed hMGU).laws.arrows_ind (fun g' hg' => ?_) b'
  refine (isArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  refine (isArrow_closed hMGU).laws.arrows_ind (fun f' hf' => ?_) a'
  intro eg ef
  have eg' : KerNorm hMGU (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g g' := by
    rw [← rootPlacement_eq_rootsAt]
    exact eg
  have ef' : KerNorm hMGU (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f f' := by
    rw [← rootPlacement_eq_rootsAt]
    exact ef
  exact kerNorm_repComp hMGU ((isArrow_closed hMGU).isArrow hMGU hg)
    ((isArrow_closed hMGU).isArrow hMGU hg') ((isArrow_closed hMGU).isArrow hMGU hf)
    ((isArrow_closed hMGU).isArrow hMGU hf') eg' ef'

/-- **The action, up to `~N`**: P8's action on classes. -/
noncomputable def homActN (σ : ListIso Γ Γ') : HomN hMGU Γ → HomN hMGU Γ' :=
  Quotient.lift (fun a => clsN hMGU (homAct hMGU (isArrow_closed hMGU) σ a)) fun _ _ e =>
    Quotient.sound (kerRel_homAct hMGU σ e)

/-- **The composition, up to `~N`**: P8's composition on classes, the wired cut after naming. -/
noncomputable def homCompN (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    HomN hMGU (Ψ₁ ++ A.dual :: Ψ₂) → HomN hMGU (Δ₁ ++ A :: Δ₂) →
      HomN hMGU (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  Quotient.lift₂ (fun b a => clsN hMGU (homComp hMGU (isArrow_closed hMGU) A b a))
    fun _ _ _ _ eb ea => Quotient.sound (kerRel_homComp hMGU A eb ea)

/-- **The identities, up to `~N`**: P8's canonical identity `etaWires A` at the roots `0` and
`1`. -/
noncomputable def homIdentN (A : Formula) : HomN hMGU [A, A.dual] :=
  clsN hMGU (homIdent hMGU (isArrow_closed hMGU) (fun A => (etaWires_roots_admissible A).arrow) A)

/-- **Target 1, without the identities**: all arrows up to `~N` satisfy Shulman's Definition 7.2
for `X = {0} × N`, as transcribed, transferred from P8's `arrows_rightStar` along the quotient
map, which commutes with the operations by definition. -/
theorem kernelArrows_rightStar :
    RightStarPolycategory Formula.dual (HomN hMGU) (homActN hMGU) (homCompN hMGU) :=
  (arrows_rightStar hMGU).of_surjective (clsN hMGU) (fun b => Quotient.exists_rep b)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)

/-- **Target 1**: with the canonical identities. The unit laws hold for all arrows up to `~N`
(`kerNorm_repComp_unit_left`, `kerNorm_repComp_unit_right`, from `kerNorm_unit`). -/
theorem kernelArrows_rightStarUnits :
    RightStarPolycategoryUnits Formula.dual (HomN hMGU) (homActN hMGU) (homCompN hMGU)
      (homIdentN hMGU) where
  toRightStarPolycategory := kernelArrows_rightStar hMGU
  unit_left := fun A _ _ a => by
    refine homN_ind hMGU (fun f hf => ?_) a
    exact Quotient.sound (kerNorm_repComp_unit_left hMGU ((isArrow_closed hMGU).isArrow hMGU hf))
  unit_right := fun A _ _ a => by
    refine homN_ind hMGU (fun f hf => ?_) a
    exact Quotient.sound (kerNorm_repComp_unit_right hMGU ((isArrow_closed hMGU).isArrow hMGU hf))

/-- **Shulman's left unit axiom, literally**, for all arrows up to `~N`: when `A` is the last entry
of `f`, `1_A ∘ f = f`. -/
theorem kernelArrows_unit_left_last (A : Formula) {Δ₁ : List Formula}
    (a : HomN hMGU (Δ₁ ++ [A])) :
    homCompN hMGU A (Ψ₁ := [A]) (Ψ₂ := []) (homIdentN hMGU A) a =
      homActN hMGU (ListIso.ofEq (by simp)) a :=
  (kernelArrows_rightStarUnits hMGU).unit_left_last A a

/-- **Shulman's right unit axiom, literally**: when `A•` is the first entry of `f`,
`f ∘ 1_A = f`. -/
theorem kernelArrows_unit_right_first (A : Formula) {Ψ₂ : List Formula}
    (a : HomN hMGU ([] ++ A.dual :: Ψ₂)) :
    homCompN hMGU A (Δ₁ := []) (Δ₂ := [A.dual]) a (homIdentN hMGU A) =
      homActN hMGU (ListIso.ofEq (by simp)) a :=
  (kernelArrows_rightStarUnits hMGU).unit_right_first A a

end KernelHom

/-! ## Target 2: `N` is an isomorphism onto the admissible arrows -/

section Iso

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Γ' : List Formula} {f g : RawConstellation signature}

/-- **`N` on P8's classes of all arrows**: the class of `N f`, an admissible arrow
(`norm_isAdmissibleArrow`). -/
noncomputable def normHom (Γ : List Formula) :
    Hom hMGU (isArrow_closed hMGU) Γ → Hom hMGU (isAdmissibleArrow_closed hMGU) Γ :=
  Quotient.lift (fun f => (isAdmissibleArrow_closed hMGU).laws.cls
      (norm_isAdmissibleArrow hMGU (Θ := rootPlacement Γ 0) f.2))
    fun _ _ e => (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ (norm_congr hMGU e)

/-- **The map of the isomorphism**: the class of `f` up to `~N` goes to the class of `N f` up to
the equality. It is well defined because `~N` is the kernel of `N`. -/
noncomputable def kernelToAdmissible : HomN hMGU Γ → Hom hMGU (isAdmissibleArrow_closed hMGU) Γ :=
  Quotient.lift (normHom hMGU Γ) fun a b => by
    refine (isArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
    refine (isArrow_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
    exact fun e => (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ e

/-- **The inclusion of the admissible arrows**, on P8's classes. -/
noncomputable def admissibleHom (Γ : List Formula) :
    Hom hMGU (isAdmissibleArrow_closed hMGU) Γ → Hom hMGU (isArrow_closed hMGU) Γ :=
  Quotient.lift (fun f => (isArrow_closed hMGU).laws.cls (Θ := rootPlacement Γ 0) f.2.arrow)
    fun _ _ e => (isArrow_closed hMGU).laws.cls_eq _ _ e

/-- **The inverse**: an admissible arrow, up to `~N`. -/
noncomputable def admissibleToKernel (a : Hom hMGU (isAdmissibleArrow_closed hMGU) Γ) :
    HomN hMGU Γ :=
  clsN hMGU (admissibleHom hMGU Γ a)

/-- **`N` commutes with P8's action**, up to the sites of plain rays. -/
theorem norm_act (σ : ListIso Γ Γ') (hf : IsArrow (rootPlacement Γ 0) f) :
    PlainSiteEquivalent (norm hMGU (rootPlacement Γ' 0) (named σ.pos f))
      (named σ.pos (norm hMGU (rootPlacement Γ 0) f)) := by
  simp only [rootPlacement_eq_rootsAt] at hf ⊢
  exact (norm_perm hMGU (σ.perm.map _) (hf.naming σ.fst σ.nodup)).symm.trans
    (norm_named hMGU hf σ.fst σ.nodup)

/-- **`N` commutes with P8's composition**, over the root placements. -/
theorem norm_comp {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (hg : IsArrow (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0) g)
    (hf : IsArrow (rootPlacement (Δ₁ ++ A :: Δ₂) 0) f) :
    PlainSiteEquivalent (norm hMGU (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0)
        (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f))
      (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ (norm hMGU (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0) g)
        (norm hMGU (rootPlacement (Δ₁ ++ A :: Δ₂) 0) f)) := by
  have h := norm_repComp hMGU (A := A) (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
    (by rw [← rootPlacement_eq_rootsAt]; exact hg) (by rw [← rootPlacement_eq_rootsAt]; exact hf)
  rw [← rootPlacement_eq_rootsAt, ← rootPlacement_eq_rootsAt] at h
  exact h

/-- **Target 2: `N` is an isomorphism of `∗`-polycategories with units**, from all arrows up to
`~N` onto the admissible arrows up to the equality (P8's `admissibleArrows_rightStarUnits`), with
the inclusion of the admissible arrows as its inverse. -/
noncomputable def kernelIso :
    StarIsoUnits Formula.dual (HomN hMGU) (Hom hMGU (isAdmissibleArrow_closed hMGU)) (homActN hMGU)
      (homAct hMGU (isAdmissibleArrow_closed hMGU)) (homCompN hMGU)
      (homComp hMGU (isAdmissibleArrow_closed hMGU)) (homIdentN hMGU)
      (homIdent hMGU (isAdmissibleArrow_closed hMGU) etaWires_roots_admissible) where
  toFun := kernelToAdmissible hMGU
  invFun := admissibleToKernel hMGU
  left_inv := fun a => by
    refine homN_ind hMGU (fun f hf => ?_) a
    exact Quotient.sound (PlainSiteEquivalent.of_equivalent (norm_idem hMGU hf))
  right_inv := fun b => by
    refine (isAdmissibleArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) b
    exact (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _
      (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU hf))
  map_act := fun σ a => by
    refine homN_ind hMGU (fun f hf => ?_) a
    exact (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ (norm_act hMGU σ hf)
  map_comp := fun A _ _ _ _ b a => by
    refine homN_ind hMGU (fun g hg => ?_) b
    refine homN_ind hMGU (fun f hf => ?_) a
    exact (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ (norm_comp hMGU hg hf)
  map_ident := fun A =>
    (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _
      (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU (etaWires_roots_admissible A)))

end Iso

/-! ## The `(0, 0)`-ary hom-set -/

section Nil

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {f g : RawConstellation signature}

/-- **Every arrow over the empty placement is admissible**: admissibility is asked at the
entries, and there are none. -/
theorem isAdmissibleArrow_nil (hf : IsArrow [] f) : IsAdmissibleArrow [] f :=
  ⟨hf, fun _ h => nomatch h⟩

/-- **And the isomorphism keeps each representative**: the class of `f` up to `~N` goes to the
class of `f` itself, an admissible arrow; the inverse is the inclusion. -/
theorem kernelIso_nil (hf : IsArrow (rootPlacement [] 0) f) :
    (kernelIso hMGU).toFun (clsN hMGU ((isArrow_closed hMGU).laws.cls hf)) =
      (isAdmissibleArrow_closed hMGU).laws.cls (Θ := rootPlacement [] 0)
        (isAdmissibleArrow_nil hf) := rfl

end Nil

/-! ## The chosen tensors and cotensors correspond -/

section Representable

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (C D : Formula)

/-- **The roots `0`, `1`, `2` are apart.** -/
theorem roots_apart₃ {P Q R : Formula} :
    PlacedApart [(P, ((0, []) : SequentVertex)), (Q, ((1, []) : SequentVertex)),
      (R, ((2, []) : SequentVertex))] :=
  rootsAt_apart (l := [(P, 0), (Q, 1), (R, 2)]) (by simp)

/-- **The chosen tensor of `C` and `D`, at the roots**: the wires of `C ⊗ D` over the root
placement of `C ⊗ D, C^⊥, D^⊥`, a tensor for the admissible arrows (`tensorArrow_isTensor`). -/
theorem rootTensor_isTensor :
    IsTensor (arrowData hMGU IsAdmissibleArrow) C D (.tensor C D) (1, []) (2, []) (0, [])
      (tensorArrow C D (1, []) (2, []) (0, [])) :=
  tensorArrow_isTensor hMGU roots_apart₃

/-- **The same arrow is a tensor for all arrows up to `~N`** (`isTensorN_of_isTensor`). -/
theorem rootTensor_isTensorN :
    IsTensorN hMGU C D (.tensor C D) (1, []) (2, []) (0, [])
      (tensorArrow C D (1, []) (2, []) (0, [])) :=
  isTensorN_of_isTensor hMGU (rootTensor_isTensor hMGU C D)

/-- **Its class up to `~N`.** -/
noncomputable def tensorClassN : HomN hMGU [.tensor C D, C.dual, D.dual] :=
  clsN hMGU ((isArrow_closed hMGU).laws.cls (Θ := rootPlacement [.tensor C D, C.dual, D.dual] 0)
    (rootTensor_isTensorN hMGU C D).over)

/-- **Its class up to the equality, among the admissible arrows.** -/
noncomputable def tensorClass :
    Hom hMGU (isAdmissibleArrow_closed hMGU) [.tensor C D, C.dual, D.dual] :=
  (isAdmissibleArrow_closed hMGU).laws.cls (Θ := rootPlacement [.tensor C D, C.dual, D.dual] 0)
    (rootTensor_isTensor hMGU C D).over

/-- **The chosen tensors correspond**: the isomorphism sends the one class to the other, and its
inverse sends it back. -/
theorem kernelIso_tensor : (kernelIso hMGU).toFun (tensorClassN hMGU C D) = tensorClass hMGU C D :=
  (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _
    (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU (rootTensor_isTensor hMGU C D).over))

theorem kernelIso_tensor_inv :
    (kernelIso hMGU).invFun (tensorClass hMGU C D) = tensorClassN hMGU C D :=
  rfl

/-- **Composing with the chosen tensor corresponds on the two sides**: at its entry `C ⊗ D`, with
any arrow over `Ψ₁, (C ⊗ D)^⊥, Ψ₂`. -/
theorem kernelIso_comp_tensor {Ψ₁ Ψ₂ : List Formula}
    (g : HomN hMGU (Ψ₁ ++ (Formula.tensor C D).dual :: Ψ₂)) :
    (kernelIso hMGU).toFun
        (homCompN hMGU (.tensor C D) (Δ₁ := []) (Δ₂ := [C.dual, D.dual]) g
          (tensorClassN hMGU C D)) =
      homComp hMGU (isAdmissibleArrow_closed hMGU) (.tensor C D) ((kernelIso hMGU).toFun g)
        (tensorClass hMGU C D) := by
  rw [(kernelIso hMGU).map_comp]
  exact congrArg _ (kernelIso_tensor hMGU C D)

/-- **The chosen cotensor of `C` and `D`, at the roots**: the wires of `C ⅋ D` over the root
placement of `(C ⅋ D)^⊥, C, D` (`tensorArrow_isCotensor`). -/
theorem rootCotensor_isCotensor :
    IsCotensor (arrowData hMGU IsAdmissibleArrow) C D (.par C D) (1, []) (2, []) (0, [])
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) :=
  tensorArrow_isCotensor hMGU roots_apart₃

theorem rootCotensor_isCotensorN :
    IsCotensorN hMGU C D (.par C D) (1, []) (2, []) (0, [])
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) :=
  isCotensorN_of_isCotensor hMGU (rootCotensor_isCotensor hMGU C D)

noncomputable def cotensorClassN : HomN hMGU [(Formula.par C D).dual, C, D] :=
  clsN hMGU ((isArrow_closed hMGU).laws.cls (Θ := rootPlacement [(Formula.par C D).dual, C, D] 0)
    (rootCotensor_isCotensorN hMGU C D).over)

noncomputable def cotensorClass :
    Hom hMGU (isAdmissibleArrow_closed hMGU) [(Formula.par C D).dual, C, D] :=
  (isAdmissibleArrow_closed hMGU).laws.cls (Θ := rootPlacement [(Formula.par C D).dual, C, D] 0)
    (rootCotensor_isCotensor hMGU C D).over

/-- **The chosen cotensors correspond.** -/
theorem kernelIso_cotensor :
    (kernelIso hMGU).toFun (cotensorClassN hMGU C D) = cotensorClass hMGU C D :=
  (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ (PlainSiteEquivalent.of_equivalent
    (norm_equivalent hMGU (rootCotensor_isCotensor hMGU C D).over))

theorem kernelIso_cotensor_inv :
    (kernelIso hMGU).invFun (cotensorClass hMGU C D) = cotensorClassN hMGU C D :=
  rfl

/-- **Composing with the chosen cotensor corresponds on the two sides**: at its entry
`(C ⅋ D)^⊥`, with any arrow over `Ψ₁, C ⅋ D, Ψ₂`. -/
theorem kernelIso_comp_cotensor {Ψ₁ Ψ₂ : List Formula}
    (g : HomN hMGU (Ψ₁ ++ (Formula.par C D).dual.dual :: Ψ₂)) :
    (kernelIso hMGU).toFun (homCompN hMGU (Formula.par C D).dual (Δ₁ := []) (Δ₂ := [C, D]) g
        (cotensorClassN hMGU C D)) =
      homComp hMGU (isAdmissibleArrow_closed hMGU) (Formula.par C D).dual ((kernelIso hMGU).toFun g)
        (cotensorClass hMGU C D) := by
  rw [(kernelIso hMGU).map_comp]
  exact congrArg _ (kernelIso_cotensor hMGU C D)

end Representable

end TranscendentalSyntax.MLL.LocalisedStellar
