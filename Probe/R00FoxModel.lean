import Probe.R00Fox
import Experiments.LocalisedStellar.KernelStarPolycategory

/-!
# Research probe (#58, C3): R00's admissible arrows as a `StarPoly` with a cotensor

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

`Probe/R00Fox.lean` proves Fox's theorem and Theorem T's reduction for any right-sided
`∗`-polycategory with units and a cotensor. Here they are instantiated with R00's admissible
arrows up to `PlainSiteEquivalent` (main's `admissibleArrows_rightStarUnits`, `admStar`), under the
library's assumption `hMGU`.

**The cotensor at the level of classes** (`admCotensor`). Main proves that `C ⅋ D` is a cotensor
for arrows at any apart addresses (`tensorArrow_isCotensor`, Shulman's Definition 2.9 read
entries-only), and fixes its class at the roots (`cotensorClass`). What the abstract theory needs
is the bijection of `homComp` with that class on the hom-sets `P(; Λ, C ⅋ D) → P(; Λ, C, D)`. The
bridge (`cotensor_inj`, `cotensor_surj`): Shulman's composite is the wired cut of the two
representatives named at the roots (`repComp`); the named cotensor is the cotensor's arrow at the
composite's addresses (`named_rootCotensor`, by `relocate_etaWires`); the wired cut commutes up to
presentation (`comp_comm`); main's entries-only bijection applies there; and naming is undone by a
relocation (`relocate_named`, `named_zipIdx`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **R00's admissible `∗`-polycategory** (main's `admissibleArrows_rightStarUnits`), bundled: the
admissible arrows over root placements, up to `PlainSiteEquivalent`, with Shulman's action,
composition and identities. -/
noncomputable def admStar : StarPoly Formula where
  dual := Formula.dual
  Hom := Hom hMGU (isAdmissibleArrow_closed hMGU)
  act := homAct hMGU (isAdmissibleArrow_closed hMGU)
  comp := homComp hMGU (isAdmissibleArrow_closed hMGU)
  ident := homIdent hMGU (isAdmissibleArrow_closed hMGU) etaWires_roots_admissible
  laws := admissibleArrows_rightStarUnits hMGU

/-- **The root cotensor, named as the second operand of a composite along `C ⅋ D`**, is the
cotensor's arrow at the composite's addresses. -/
theorem named_rootCotensor (C D : Formula) (Λ : List Formula) :
    named (rightNames (.par C D) [] [C, D] Λ []) (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) =
      tensorArrow C.dual D.dual (Λ.length, [])
        (Λ.length + 1, []) (cutIdx Λ [] [] [C, D] + 1, []) := by
  have hρ := named_moves (Q := rightNames (.par C D) [] [C, D] Λ [])
    (rightNames_nodup (.par C D) [] [C, D] Λ [])
  unfold named
  generalize moveRel _ _ = ρ at hρ ⊢
  simp only [rightNames, List.zipIdx_nil, List.nil_append, List.zipIdx_cons, List.map_cons,
    List.map_nil, rootsAt] at hρ
  cases hρ with
  | cons _ h₀ t =>
    cases t with
    | cons _ h₁ t =>
      cases t with
      | cons _ h₂ t =>
        unfold tensorArrow
        rw [SiteRelocation.relocate_disjointUnion, relocate_etaWires _ h₁ (h₀.child .left),
          relocate_etaWires _ h₂ (h₀.child .right)]
        rfl

/-- **Distinct indices**, for lists built from lists with their indices and single entries (main's
local `idx_nodup`). -/
local macro "idx_nodup" : tactic => `(tactic| (
  simp only [List.map_append, List.map_cons, List.map_nil, List.zipIdx_map_snd, List.nodup_append,
    List.nodup_cons, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
    List.nodup_nil, or_false, not_false_eq_true, and_true, true_and, List.length_append,
    List.length_cons, List.length_nil, cutIdx]
  repeat' (first | exact List.nodup_range' | apply And.intro)
  all_goals first | exact List.nodup_range' | (intro a ha b hb; omega) | omega))

/-- **The entries of the cotensor's bijection, apart**: `(C ⅋ D)^⊥` at `p`, `C ⅋ D` at `v`, `C`
and `D` at `a` and `b`, and `Λ` at its roots. -/
theorem cotensor_apart (C D : Formula) (Λ : List Formula) :
    PlacedApart (((Formula.par C D).dual, ((cutIdx Λ [] [] [C, D] + 1, []) : SequentVertex)) ::
      (Formula.par C D, ((cutIdx Λ [] [] [C, D], []) : SequentVertex)) ::
      (C, ((Λ.length, []) : SequentVertex)) :: (D, ((Λ.length + 1, []) : SequentVertex)) ::
      rootsAt (Λ.zipIdx ++ ([] : List Formula).zipIdx Λ.length)) :=
  rootsAt_apart (l := ((Formula.par C D).dual, cutIdx Λ [] [] [C, D] + 1) ::
    (Formula.par C D, cutIdx Λ [] [] [C, D]) :: (C, Λ.length) :: (D, Λ.length + 1) ::
    (Λ.zipIdx ++ ([] : List Formula).zipIdx Λ.length)) (by idx_nodup)

/-- **A relocation back from a naming** to the root placement. -/
theorem exists_unname {Γ : List Formula} {Q : List (Formula × Nat)} (hQ : Q.map Prod.fst = Γ)
    (hn : (Q.map Prod.snd).Nodup) :
    ∃ ρ : SiteRelocation, MovesPlacement ρ (rootsAt Q) (rootsAt Γ.zipIdx) := by
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement (Θ := rootsAt Q) (Θ' := rootsAt Γ.zipIdx)
    (by rw [map_fst_rootsAt, map_fst_rootsAt, hQ, List.zipIdx_map_fst]) (rootsAt_apart hn)
    (rootsAt_apart (zipIdx_nodup Γ 0)) [] fun _ _ _ hc => absurd hc List.not_mem_nil
  exact ⟨ρ, hρ⟩

/-- **Undoing a naming**: such a relocation takes the named arrow back to the arrow. -/
theorem unname {Γ : List Formula} {Q : List (Formula × Nat)} {ρ : SiteRelocation}
    (hρ : MovesPlacement ρ (rootsAt Q) (rootsAt Γ.zipIdx)) {f : RawConstellation signature}
    (hf : IsArrow (rootsAt Γ.zipIdx) f) (hQ : Q.map Prod.fst = Γ) (hn : (Q.map Prod.snd).Nodup) :
    ρ.relocate (named Q f) = f :=
  (relocate_named hf hQ (List.zipIdx_map_fst 0 Γ) hn (zipIdx_nodup Γ 0) hρ).trans
    (named_zipIdx hf rfl)

variable {hMGU}

/-- **The cotensor's class in a composite**: Shulman's composite of an arrow `h` with the class of
the cotensor is the class of the wired cut, at the composite's addresses, of the cotensor's arrow
with `h` named, up to `PlainSiteEquivalent` (by `comp_comm`). -/
theorem repComp_cotensor (C D : Formula) (Λ : List Formula) {f : RawConstellation signature}
    (hf : IsAdmissibleArrow (rootPlacement (Λ ++ [Formula.par C D]) 0) f) :
    PlainSiteEquivalent
      (repComp hMGU (.par C D) [] [C, D] Λ [] (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) f)
      (wiredCut hMGU (Formula.par C D).dual (cutIdx Λ [] [] [C, D] + 1, [])
        (cutIdx Λ [] [] [C, D], [])
        (tensorArrow C.dual D.dual (Λ.length, []) (Λ.length + 1, []) (cutIdx Λ [] [] [C, D] + 1, []))
        (named (leftNames (.par C D) [] [C, D] Λ []) f)) := by
  have K := isAdmissibleArrow_closed hMGU
  have hg : IsAdmissibleArrow (rootPlacement [(Formula.par C D).dual, C, D] 0)
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) := (rootCotensor_isCotensor hMGU C D).over
  have hF := K.perm (rootsAt_leftNames_perm (.par C D) [] [C, D] Λ [])
    (ClosedClass.named_over hMGU K hf (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ []))
  have hG := K.perm (rootsAt_rightNames_perm (.par C D) [] [C, D] Λ [])
    (ClosedClass.named_over hMGU K hg (map_fst_rightNames (.par C D) [] [C, D] Λ [])
      (rightNames_nodup (.par C D) [] [C, D] Λ []))
  have e := comp_comm hMGU (repComp_apart (.par C D) [] [C, D] Λ []) hF.arrow hG.arrow
  rw [repComp_eq, ← named_rootCotensor C D Λ]
  exact PlainSiteEquivalent.of_equivalent e

/-- **Composing with the cotensor's class is injective** on `P(; Λ, C ⅋ D)`. -/
theorem cotensor_inj (C D : Formula) (Λ : List Formula)
    (h h' : Hom hMGU (isAdmissibleArrow_closed hMGU) (Λ ++ [Formula.par C D]))
    (e : homComp hMGU (isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := []) (Ψ₂ := [C, D])
        (Δ₁ := Λ) (Δ₂ := []) (cotensorClass hMGU C D) h =
      homComp hMGU (isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := []) (Ψ₂ := [C, D])
        (Δ₁ := Λ) (Δ₂ := []) (cotensorClass hMGU C D) h') : h = h' := by
  have K := isAdmissibleArrow_closed hMGU
  obtain ⟨⟨f, hf⟩, rfl⟩ := Quotient.exists_rep h
  obtain ⟨⟨f', hf'⟩, rfl⟩ := Quotient.exists_rep h'
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (Formula.par C D).dual :: [C, D]) 0)
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) := (rootCotensor_isCotensor hMGU C D).over
  have e₀ := ((homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := [])
    (Ψ₂ := [C, D]) (Δ₁ := Λ) (Δ₂ := []) hg hf).symm.trans e).trans
    (homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := []) (Ψ₂ := [C, D])
      (Δ₁ := Λ) (Δ₂ := []) hg hf')
  have e₁ := (K.laws.cls_eq_iff _ _).mp e₀
  have e₂ : PlainSiteEquivalent
      (wiredCut hMGU (Formula.par C D).dual (cutIdx Λ [] [] [C, D] + 1, [])
        (cutIdx Λ [] [] [C, D], [])
        (tensorArrow C.dual D.dual (Λ.length, []) (Λ.length + 1, []) (cutIdx Λ [] [] [C, D] + 1, []))
        (named (leftNames (.par C D) [] [C, D] Λ []) f))
      (wiredCut hMGU (Formula.par C D).dual (cutIdx Λ [] [] [C, D] + 1, [])
        (cutIdx Λ [] [] [C, D], [])
        (tensorArrow C.dual D.dual (Λ.length, []) (Λ.length + 1, []) (cutIdx Λ [] [] [C, D] + 1, []))
        (named (leftNames (.par C D) [] [C, D] Λ []) f')) :=
    ((repComp_cotensor C D Λ hf).symm.trans e₁).trans (repComp_cotensor C D Λ hf')
  have hT := tensorArrow_isCotensor hMGU (C := C) (D := D)
    (a := (Λ.length, [])) (b := (Λ.length + 1, [])) (p := (cutIdx Λ [] [] [C, D] + 1, []))
    (rootsAt_apart (l := [((Formula.par C D).dual, cutIdx Λ [] [] [C, D] + 1), (C, Λ.length),
      (D, Λ.length + 1)]) (by idx_nodup))
  have hF := K.perm (rootsAt_leftNames_perm (.par C D) [] [C, D] Λ [])
    (ClosedClass.named_over hMGU K hf (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ []))
  have hF' := K.perm (rootsAt_leftNames_perm (.par C D) [] [C, D] Λ [])
    (ClosedClass.named_over hMGU K hf' (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ []))
  have e₃ : PlainSiteEquivalent (named (leftNames (.par C D) [] [C, D] Λ []) f)
      (named (leftNames (.par C D) [] [C, D] Λ []) f') :=
    hT.injective (cotensor_apart C D Λ) hF hF' e₂
  obtain ⟨ρ, hρ⟩ := exists_unname (map_fst_leftNames (.par C D) [] [C, D] Λ [])
    (leftNames_nodup (.par C D) [] [C, D] Λ [])
  have e₄ := e₃.relocate ρ
  rw [unname hρ (ClosedClass.isArrow hMGU K hf) (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ []),
    unname hρ (ClosedClass.isArrow hMGU K hf') (map_fst_leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ [])] at e₄
  exact K.laws.cls_eq hf hf' e₄

/-- **Composing with the cotensor's class is surjective** onto `P(; Λ, C, D)`. -/
theorem cotensor_surj (C D : Formula) (Λ : List Formula)
    (k : Hom hMGU (isAdmissibleArrow_closed hMGU) (Λ ++ [] ++ [] ++ [C, D])) :
    ∃ h : Hom hMGU (isAdmissibleArrow_closed hMGU) (Λ ++ [Formula.par C D]),
      homComp hMGU (isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := []) (Ψ₂ := [C, D])
        (Δ₁ := Λ) (Δ₂ := []) (cotensorClass hMGU C D) h = k := by
  have K := isAdmissibleArrow_closed hMGU
  obtain ⟨⟨k₀, hk₀⟩, rfl⟩ := Quotient.exists_rep k
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (Formula.par C D).dual :: [C, D]) 0)
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) := (rootCotensor_isCotensor hMGU C D).over
  have hT := tensorArrow_isCotensor hMGU (C := C) (D := D)
    (a := (Λ.length, [])) (b := (Λ.length + 1, [])) (p := (cutIdx Λ [] [] [C, D] + 1, []))
    (rootsAt_apart (l := [((Formula.par C D).dual, cutIdx Λ [] [] [C, D] + 1), (C, Λ.length),
      (D, Λ.length + 1)]) (by idx_nodup))
  have hperm : (rootPlacement (Λ ++ [] ++ [] ++ [C, D]) 0).Perm
      ((C, ((Λ.length, []) : SequentVertex)) :: (D, ((Λ.length + 1, []) : SequentVertex)) ::
        rootsAt (Λ.zipIdx ++ ([] : List Formula).zipIdx Λ.length)) := by
    rw [rootPlacement_eq_rootsAt]
    simp only [List.append_nil, List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, rootsAt,
      List.map_append, List.map_cons, List.map_nil, Nat.zero_add]
    exact List.perm_append_comm
  obtain ⟨h₁, hh₁, e₁⟩ := hT.surjective (cotensor_apart C D Λ) (K.perm hperm hk₀)
  obtain ⟨ρ, hρ⟩ := exists_unname (map_fst_leftNames (.par C D) [] [C, D] Λ [])
    (leftNames_nodup (.par C D) [] [C, D] Λ [])
  have hQ : IsAdmissibleArrow (rootsAt (leftNames (.par C D) [] [C, D] Λ [])) h₁ :=
    K.perm (rootsAt_leftNames_perm (.par C D) [] [C, D] Λ []).symm hh₁
  have hh₀ : IsAdmissibleArrow (rootPlacement (Λ ++ [Formula.par C D]) 0) (ρ.relocate h₁) := by
    rw [rootPlacement_eq_rootsAt]
    exact K.relocate hρ hQ
  have hname : named (leftNames (.par C D) [] [C, D] Λ []) (ρ.relocate h₁) = h₁ := by
    have hm := named_moves (Q := leftNames (.par C D) [] [C, D] Λ [])
      (leftNames_nodup (.par C D) [] [C, D] Λ [])
    rw [map_fst_leftNames] at hm
    unfold named
    rw [map_fst_leftNames, SiteRelocation.relocate_comp]
    exact (hρ.comp hm).relocate_self hQ.arrow.mem.1.2
  refine ⟨K.laws.cls hh₀, ?_⟩
  have e₂ := repComp_cotensor (hMGU := hMGU) C D Λ hh₀
  rw [hname] at e₂
  exact (homComp_cls hMGU (K := isAdmissibleArrow_closed hMGU) (.par C D) (Ψ₁ := [])
    (Ψ₂ := [C, D]) (Δ₁ := Λ) (Δ₂ := []) hg hh₀).trans (K.laws.cls_eq _ hk₀ (e₂.trans e₁))

variable (hMGU)

/-- **R00's admissible arrows have a cotensor at the level of classes**: `C ⅋ D`, with main's
`cotensorClass`. -/
noncomputable def admCotensor : Cotensor (admStar hMGU) where
  par := Formula.par
  cot := cotensorClass hMGU
  inj := fun C D Λ h h' e => cotensor_inj C D Λ h h' e
  surj := fun C D Λ k => cotensor_surj C D Λ k

/-- **Theorem F in R00** (agent K, §3.4): in the category `C` of commutative `⅋`-comonoids of R00's
admissible `∗`-polycategory and comonoid morphisms, `A ⅋ B` with `π₁` and `π₂` is a product of
`A` and `B`; the pairing is `⟨f, g⟩ = (f ⅋ g) ∘ δ_Γ`, and it is the unique comonoid morphism
with these projections. -/
theorem fox_R00 (X Y : CObj (admStar hMGU)) :
    IsCMor ((admCotensor hMGU).parObj X Y) X ((admCotensor hMGU).proj₁ X Y) ∧
      IsCMor ((admCotensor hMGU).parObj X Y) Y ((admCotensor hMGU).proj₂ X Y) ∧
      ∀ (Γ : CObj (admStar hMGU)) (f : (admStar hMGU).Hom [Formula.dual Γ.carrier, X.carrier])
        (g : (admStar hMGU).Hom [Formula.dual Γ.carrier, Y.carrier]),
        IsCMor Γ X f → IsCMor Γ Y g →
          IsCMor Γ ((admCotensor hMGU).parObj X Y) ((admCotensor hMGU).pair Γ f g) ∧
            (admStar hMGU).ucomp ((admCotensor hMGU).proj₁ X Y) ((admCotensor hMGU).pair Γ f g) =
              f ∧
            (admStar hMGU).ucomp ((admCotensor hMGU).proj₂ X Y) ((admCotensor hMGU).pair Γ f g) =
              g ∧
            ∀ h, IsCMor Γ ((admCotensor hMGU).parObj X Y) h →
              (admStar hMGU).ucomp ((admCotensor hMGU).proj₁ X Y) h = f →
              (admStar hMGU).ucomp ((admCotensor hMGU).proj₂ X Y) h = g →
                h = (admCotensor hMGU).pair Γ f g :=
  (admCotensor hMGU).fox X Y

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
