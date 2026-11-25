import Probe.PolycategoryInterpStars

/-!
# Probe (research only, #58 C3): the tensor rule on representatives (P9 d′, step 13)

Track P. Every result is [Lean]. This proves `TensorRule` of `Probe/PolycategoryInterpStars.lean`,
so item 2 of Conjecture A holds unconditionally (`GDeriv.interp_eq_axStars`): for every cut-free
derivation `d`, the stars of its axioms relocated to their leaves (`GDeriv.axStars`) are a
sign-tested arrow whose class is the interpretation, an equality in Shulman's hom-set (up to `~ps`).

**The tensor rule** (`tensorRule`), in three steps, `n = |Γ|`, `m = |Δ|`:
- **the cut on `A`** (`tensorCut_left`): `compRep_renamed` names the two members, the tensor's
  arrow at the roots `n`, `n + 3`, `n + 1` (`named_tensorArrow`). The wires of `B` are a bystander
  (`wiredCut_bystander_right`), and the wires of `A` an identity on the right (`comp_identity`).
  The relocations compose (`IsArrow.relocate_relocate`): `f` has `A` at the left child of the root
  `n`, beside the wires of `B`;
- **the cut on `B`** (`tensorCut_right`): the same, with `f` relocated as the bystander
  (`wiredCut_bystander_left`), after the first composite is replaced by its `~ps` form
  (`ProbeFrozenCut.comp_congr`). The naming of the second member moves the relocated `f` entry by
  entry, its child address at the tensor's root included (`moves_getElem?`, `movesBelow_path'`,
  `moves_zipIdx`);
- **the naming by `tensorIso`**, through `tensorIso_pos`, entry by entry again, down to
  `tensorRelLeft` and `tensorRelRight`; the two parts commute in the union.

Scope: the localised stellar model, unchanged; `hMGU` throughout.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (siteColours noSelectedRay_of_apart)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves apart_of_index)
open ProbeFrozenCut (exists_moves AdmissibleAt)

/-! ## Placements of roots and children -/

section Helpers

/-- **A list of indices, then a segment of indices beyond them, has no repetition.** -/
theorem nodup_append_zipIdx {Γ : List Formula} {k : Nat} {l : List Nat} (hl : l.Nodup)
    (hk : ∀ x ∈ l, x < k ∨ k + Γ.length ≤ x) : (l ++ (Γ.zipIdx k).map Prod.snd).Nodup := by
  rw [List.nodup_append]
  refine ⟨hl, zipIdx_nodup Γ k, fun x hx y hy hxy => ?_⟩
  subst hxy
  simp only [List.mem_map] at hy
  obtain ⟨⟨C, i⟩, hi, rfl⟩ := hy
  have := List.mem_zipIdx hi
  rcases hk _ hx with h | h <;> simp only at this h <;> omega

/-- **Entries at distinct roots, before a segment of roots beyond them, are apart.** -/
theorem placedApart_append_zipIdx {l : Placement} {Γ : List Formula} {k : Nat}
    (hl : (l.map fun c => c.2.1).Nodup) (hk : ∀ c ∈ l, c.2.1 < k ∨ k + Γ.length ≤ c.2.1) :
    PlacedApart (l ++ rootsAt (Γ.zipIdx k)) := by
  refine placedApart_of_indices ?_
  show (List.map (fun c => c.2.1) (l ++ rootsAt (Γ.zipIdx k))).Nodup
  rw [List.map_append, map_idx_rootsAt]
  exact nodup_append_zipIdx hl fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hk c hc

/-- **A relocation moving the roots moves the paths below them.** -/
theorem movesBelow_path' {σ : SiteRelocation} {n m : Nat} (h : σ.MovesBelow (n, []) (m, []))
    (π : List Branch) : σ.MovesBelow (n, π) (m, π) := fun π' => by
  have := h (π ++ π')
  simpa using this

/-- **A relocation moving a segment of roots onto another moves its root placement.** -/
theorem moves_zipIdx {ρ : SiteRelocation} :
    ∀ (Γ : List Formula) (k k' : Nat), (∀ i < Γ.length, ρ.MovesBelow (k + i, []) (k' + i, [])) →
      Moves ρ (rootsAt (Γ.zipIdx k)) (rootsAt (Γ.zipIdx k'))
  | [], _, _, _ => .nil
  | C :: Γ, k, k', h => by
      have h₀ := h 0 (by simp)
      simp only [Nat.add_zero] at h₀
      refine .cons C h₀ (moves_zipIdx Γ (k + 1) (k' + 1) fun i hi => ?_)
      have := h (i + 1) (by simp; omega)
      rwa [show k + (i + 1) = k + 1 + i by omega, show k' + (i + 1) = k' + 1 + i by omega] at this

end Helpers


/-! ## The cut on `A` -/

section CutA

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {Γ Δ : List Formula} {f g : RawConstellation signature}

/-- **The tensor's arrow, named at new roots**, is the tensor's arrow at those roots. -/
theorem named_tensorArrow (A B : Formula) {t a b : Nat} (hn : [t, a, b].Nodup) :
    named [(.tensor A B, t), (A.dual, a), (B.dual, b)] (tensorArrow A B (1, []) (2, []) (0, [])) =
      tensorArrow A B (a, []) (b, []) (t, []) := by
  have hm := named_moves (Q := [(.tensor A B, t), (A.dual, a), (B.dual, b)]) (by simpa using hn)
  obtain ⟨-, h₀⟩ := moves_getElem? hm (i := 0) (c := (.tensor A B, ((0, []) : SequentVertex)))
    (c' := (.tensor A B, ((t, []) : SequentVertex))) rfl rfl
  obtain ⟨-, h₁⟩ := moves_getElem? hm (i := 1) (c := (A.dual, ((1, []) : SequentVertex)))
    (c' := (A.dual, ((a, []) : SequentVertex))) rfl rfl
  obtain ⟨-, h₂⟩ := moves_getElem? hm (i := 2) (c := (B.dual, ((2, []) : SequentVertex)))
    (c' := (B.dual, ((b, []) : SequentVertex))) rfl rfl
  unfold named tensorArrow
  rw [SiteRelocation.relocate_disjointUnion,
    show child ((0 : Nat), ([] : List Branch)) .left = ((0, [.left]) : SequentVertex) from rfl,
    show child ((0 : Nat), ([] : List Branch)) .right = ((0, [.right]) : SequentVertex) from rfl,
    CutWiring.relocate_etaWires _ h₁ (movesBelow_path' h₀ [.left]),
    CutWiring.relocate_etaWires _ h₂ (movesBelow_path' h₀ [.right])]
  rfl

/-- **The cut on `A`**: the tensor's arrow composed with `f` along `A` is `f`, with `A` at the left
child of the tensor's root, side by side with the wires of `B`, up to `~ps`. -/
theorem tensorCut_left (hf : SignTestedOver (rootPlacement (A :: Γ) 0) f) :
    PlainSiteEquivalent
      (compRep hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f)
      (((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, child (Γ.length, []) .left) :: rootsAt Γ.zipIdx)).relocate f).disjointUnion
        (CutWiring.etaWires B.dual (Γ.length + 1, []) (child (Γ.length, []) .right))) := by
  have K := signTestedOver_closed hMGU
  have hfA : IsArrow (rootsAt ([] ++ A :: Γ).zipIdx) f := K.isArrow hf
  have hTA : IsArrow (rootsAt ([Formula.tensor A B] ++ A.dual :: [B.dual]).zipIdx)
      (tensorArrow A B (1, []) (2, []) (0, [])) := K.isArrow (tensorArrow_signTestedOver hMGU A B)
  have hnf : (((A, Γ.length + 2) :: Γ.zipIdx).map Prod.snd).Nodup := by
    have := nodup_append_zipIdx (Γ := Γ) (k := 0) (l := [Γ.length + 2]) (by simp)
      (by intro x hx; simp at hx; omega)
    simpa using this
  have e₁ := compRep_renamed (hMGU := hMGU) hTA hfA (Q₁ := []) (Q₂ := Γ.zipIdx)
    (Q₃ := [(.tensor A B, Γ.length)]) (Q₄ := [(B.dual, Γ.length + 1)]) (w := Γ.length + 2)
    (v := Γ.length + 3) rfl (map_fst_zipIdx Γ 0) rfl rfl (by simp [List.zipIdx_append]) rfl rfl
    (by
      have := nodup_append_zipIdx (Γ := Γ) (k := 0)
        (l := [Γ.length, Γ.length + 1, Γ.length + 2, Γ.length + 3]) (by simp)
        (by intro x hx; simp at hx; omega)
      simpa using this.perm List.perm_append_comm)
  simp only [List.nil_append, List.singleton_append] at e₁
  rw [named_tensorArrow A B (by simp)] at e₁
  -- the wires of `B` are a bystander
  have hWB :
      (CutWiring.etaWires B.dual (Γ.length + 1, []) (child (Γ.length, []) .right)).NoSelectedRay
      (siteColours (formulaSites A (Γ.length + 3, []))) :=
    noSelectedRay_of_apart (formulaSites_apart_placed fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> exact apart_of_index (by simp [child]))
      (etaWires_isAdmissibleArrow B (apart_of_index (by simp [child]))).arrow.mem.1.2
  obtain ⟨e₂⟩ := wiredCut_bystander_right hMGU (A := A) (w := (Γ.length + 2, []))
    (v := (Γ.length + 3, [])) (X := named ((A, Γ.length + 2) :: Γ.zipIdx) f)
    (W := CutWiring.etaWires A.dual (Γ.length + 3, []) (child (Γ.length, []) .left)) hWB
  -- the unit law on the right
  have hX := hfA.naming (Q := (A, Γ.length + 2) :: Γ.zipIdx) (by simp) hnf
  have hXA : AdmissibleAt A (Γ.length + 2, []) (named ((A, Γ.length + 2) :: Γ.zipIdx) f) :=
    admissibleAt_named hfA (by simp) hnf (i := 0) rfl rfl
      (hf.admissible.admissible _ List.mem_cons_self)
  have hap : PlacedApart ((A, ((Γ.length + 2, []) : SequentVertex)) ::
      (A, ((Γ.length + 3, []) : SequentVertex)) :: (A, child (Γ.length, []) .left) ::
        rootsAt Γ.zipIdx) := by
    have := nodup_append_zipIdx (Γ := Γ) (k := 0)
      (l := [Γ.length + 2, Γ.length + 3, Γ.length]) (by simp)
      (by intro x hx; simp at hx; omega)
    have h' : ((((A, ((Γ.length + 2, []) : SequentVertex)) ::
        (A, ((Γ.length + 3, []) : SequentVertex)) :: (A, child (Γ.length, []) .left) ::
          rootsAt Γ.zipIdx)).map fun c => c.2.1).Nodup := by
      simpa [map_idx_rootsAt, child] using this
    exact placedApart_of_indices h'
  obtain ⟨ρ, hρ⟩ := exists_moves
    (Θ := (A, ((Γ.length + 2, []) : SequentVertex)) :: rootsAt Γ.zipIdx)
    (Θ' := (A, child (Γ.length, []) .left) :: rootsAt Γ.zipIdx) rfl
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))))
    (hap.sublist (.cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _)))))
  obtain ⟨e₃⟩ := comp_identity hMGU hap hX hXA hρ
  -- the relocations compose
  have e₄ : ρ.relocate (named ((A, Γ.length + 2) :: Γ.zipIdx) f) =
      (moveRel (rootsAt (A :: Γ).zipIdx)
        ((A, child (Γ.length, []) .left) :: rootsAt Γ.zipIdx)).relocate f :=
    IsArrow.relocate_relocate (named_moves' (Γ := A :: Γ) (by simp) hnf) hρ
      (moveRel_moves (exists_moves (by simp [map_fst_rootsAt])
        (rootsAt_apart (zipIdx_nodup _ 0))
        (hap.sublist (.cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _))))))) hfA
  rw [← e₄]
  exact e₁.trans (PlainSiteEquivalent.of_equivalent
    ⟨e₂.trans (e₃.disjointUnion (RawConstellation.PresentationEquiv.refl _))⟩)

end CutA


/-! ## The cut on `B` -/

section CutB

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {Γ Δ : List Formula} {f g : RawConstellation signature}

theorem rootsAt_zipIdx_getElem? (l : List Formula) (k i : Nat) :
    (rootsAt (l.zipIdx k))[i]? = l[i]?.map fun C => (C, ((k + i, []) : SequentVertex)) := by
  simp only [rootsAt, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  rfl

/-- **The cut on `B`**: the first composite cut with `g` along `B` is `g` relocated, with `B` at the
right child of the tensor's root, side by side with `f` relocated, up to `~ps`. -/
theorem tensorCut_right (hf : SignTestedOver (rootPlacement (A :: Γ) 0) f)
    (hg : SignTestedOver (rootPlacement (B :: Δ) 0) g) :
    PlainSiteEquivalent
      (compRep hMGU B (Γ ++ [.tensor A B]) [] [] Δ
        (compRep hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f) g)
      (((moveRel (rootsAt (B :: Δ).zipIdx)
          ((B, (Δ.length + Γ.length, [.right])) :: rootsAt Δ.zipIdx)).relocate g).disjointUnion
        ((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, (Δ.length + Γ.length, [.left])) :: rootsAt (Γ.zipIdx Δ.length))).relocate f)) := by
  have K := signTestedOver_closed hMGU
  have hc₁ := compRep_mem K (Ψ₁ := [.tensor A B]) (Ψ₂ := [B.dual]) (Δ₁ := []) (Δ₂ := Γ)
    (tensorArrow_signTestedOver hMGU A B) hf
  have hc₁A : IsArrow (rootsAt ((Γ ++ [Formula.tensor A B]) ++ B.dual :: []).zipIdx)
      (compRep hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f) := by
    have := K.isArrow hc₁
    simpa using this
  have hgA : IsArrow (rootsAt ([] ++ B :: Δ).zipIdx) g := K.isArrow hg
  have hnQ : (((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
      [(B.dual, Δ.length + Γ.length + 2)]).map Prod.snd).Nodup := by
    have := nodup_append_zipIdx (Γ := Γ ++ [Formula.tensor A B]) (k := Δ.length)
      (l := [Δ.length + Γ.length + 2]) (by simp)
      (by intro x hx; simp at hx; simp only [List.length_append, List.length_singleton]; omega)
    simpa using this.perm List.perm_append_comm
  have hnf : (((B, Δ.length + Γ.length + 1) :: Δ.zipIdx).map Prod.snd).Nodup := by
    have := nodup_append_zipIdx (Γ := Δ) (k := 0) (l := [Δ.length + Γ.length + 1]) (by simp)
      (by intro x hx; simp at hx; omega)
    simpa using this
  have e₁ := compRep_renamed (hMGU := hMGU) hc₁A hgA (Q₁ := []) (Q₂ := Δ.zipIdx)
    (Q₃ := (Γ ++ [Formula.tensor A B]).zipIdx Δ.length) (Q₄ := []) (w := Δ.length + Γ.length + 1)
    (v := Δ.length + Γ.length + 2) rfl (map_fst_zipIdx Δ 0) (map_fst_zipIdx _ _) rfl
    (by simp [List.zipIdx_append]) rfl rfl
    (by
      have := nodup_append_zipIdx (Γ := Δ ++ (Γ ++ [Formula.tensor A B])) (k := 0)
        (l := [Δ.length + Γ.length + 1, Δ.length + Γ.length + 2]) (by simp)
        (by intro x hx; simp at hx; simp only [List.length_append, List.length_singleton]; omega)
      simpa [List.zipIdx_append] using this.perm List.perm_append_comm)
  simp only [List.nil_append] at e₁
  -- the first composite, in its `~ps` form
  have e₂ := ProbeFrozenCut.comp_congr hMGU (B := B) (b := (Δ.length + Γ.length + 1, []))
    (b' := (Δ.length + Γ.length + 2, []))
    (PlainSiteEquivalent.refl (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g))
    (PlainSiteEquivalent.relocate (moveRel (rootsAt (((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
      [(B.dual, Δ.length + Γ.length + 2)]).map Prod.fst).zipIdx)
      (rootsAt ((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]))) (tensorCut_left hMGU (B := B) hf))
  -- the naming of the second member
  have hmQ := named_moves hnQ
  have hT := (moves_getElem? hmQ (i := Γ.length)
    (c := (Formula.tensor A B, ((0 + Γ.length, []) : SequentVertex)))
    (c' := (Formula.tensor A B, ((Δ.length + Γ.length, []) : SequentVertex)))
    (by simp [rootsAt_zipIdx_getElem?])
    (by simp [rootsAt, List.getElem?_append_left])).2
  have hT' : _ := hT
  simp only [Nat.zero_add] at hT'
  have hΓ : ∀ i < Γ.length, (moveRel
      (rootsAt (((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]).map Prod.fst).zipIdx)
      (rootsAt ((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]))).MovesBelow (0 + i, []) (Δ.length + i, []) :=
    fun i hi => (moves_getElem? hmQ (i := i) (c := (Γ[i], ((0 + i, []) : SequentVertex)))
      (c' := (Γ[i], ((Δ.length + i, []) : SequentVertex)))
      (by simp [rootsAt_zipIdx_getElem?, List.getElem?_append_left, hi])
      (by
        rw [rootsAt, List.map_append, List.getElem?_append_left (by simp; omega)]
        simp [List.getElem?_zipIdx, List.getElem?_append_left hi, hi])).2
  have hBd := (moves_getElem? hmQ (i := Γ.length + 1)
    (c := (B.dual, ((0 + (Γ.length + 1), []) : SequentVertex)))
    (c' := (B.dual, ((Δ.length + Γ.length + 2, []) : SequentVertex)))
    (by simp [rootsAt_zipIdx_getElem?])
    (by simp [rootsAt])).2
  simp only [Nat.zero_add] at hBd
  have hmf := Moves.cons A (movesBelow_path' hT' [.left]) (moves_zipIdx Γ 0 Δ.length hΓ)
  -- the second member, named, is `f` relocated and the wires of `B` relocated
  have hapf : PlacedApart ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
      rootsAt (Γ.zipIdx Δ.length)) :=
    placedApart_append_zipIdx (l := [(A, ((Δ.length + Γ.length, [.left]) : SequentVertex))])
      (by simp) (by simp)
  have hτ : Moves (moveRel (rootsAt (A :: Γ).zipIdx)
      ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) :: rootsAt (Γ.zipIdx Δ.length)))
      (rootsAt (A :: Γ).zipIdx)
      ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) :: rootsAt (Γ.zipIdx Δ.length)) :=
    moveRel_moves (exists_moves (by simp [map_fst_rootsAt]) (rootsAt_apart (zipIdx_nodup _ 0)) hapf)
  have hτA : Moves (moveRel (rootsAt (A :: Γ).zipIdx)
      ((A, ((Γ.length, [.left]) : SequentVertex)) :: rootsAt Γ.zipIdx))
      (rootsAt (A :: Γ).zipIdx) ((A, ((Γ.length, [.left]) : SequentVertex)) :: rootsAt Γ.zipIdx) :=
    moveRel_moves (exists_moves (by simp [map_fst_rootsAt]) (rootsAt_apart (zipIdx_nodup _ 0))
      (placedApart_append_zipIdx (l := [(A, ((Γ.length, [.left]) : SequentVertex))]) (by simp)
        (by simp)))
  have hfA : IsArrow (rootsAt (A :: Γ).zipIdx) f := K.isArrow hf
  have eN : (moveRel
      (rootsAt (((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]).map Prod.fst).zipIdx)
      (rootsAt ((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++
        [(B.dual, Δ.length + Γ.length + 2)]))).relocate
      (((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, ((Γ.length, [.left]) : SequentVertex)) :: rootsAt Γ.zipIdx)).relocate
            f).disjointUnion
        (CutWiring.etaWires B.dual (Γ.length + 1, []) (Γ.length, [.right]))) =
      ((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
            rootsAt (Γ.zipIdx Δ.length))).relocate f).disjointUnion
        (CutWiring.etaWires B.dual (Δ.length + Γ.length + 2, [])
          (Δ.length + Γ.length, [.right])) := by
    rw [SiteRelocation.relocate_disjointUnion, IsArrow.relocate_relocate hτA hmf hτ hfA,
      CutWiring.relocate_etaWires _ hBd (movesBelow_path' hT' [.right])]
  have e₂' : PlainSiteEquivalent
      (ProbeFrozenCut.wiredCut hMGU B (Δ.length + Γ.length + 1, []) (Δ.length + Γ.length + 2, [])
        (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g)
        (named ((Γ ++ [Formula.tensor A B]).zipIdx Δ.length ++ [(B.dual, Δ.length + Γ.length + 2)])
          (compRep hMGU A [.tensor A B] [B.dual] [] Γ (tensorArrow A B (1, []) (2, []) (0, [])) f)))
      (ProbeFrozenCut.wiredCut hMGU B (Δ.length + Γ.length + 1, []) (Δ.length + Γ.length + 2, [])
        (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g)
        (((moveRel (rootsAt (A :: Γ).zipIdx)
          ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
            rootsAt (Γ.zipIdx Δ.length))).relocate f).disjointUnion
        (CutWiring.etaWires B.dual (Δ.length + Γ.length + 2, [])
          (Δ.length + Γ.length, [.right])))) := by
    rw [← eN]
    exact e₂
  -- `f` relocated is a bystander
  have hP : ((moveRel (rootsAt (A :: Γ).zipIdx)
      ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
        rootsAt (Γ.zipIdx Δ.length))).relocate f).NoSelectedRay
      (siteColours (formulaSites B (Δ.length + Γ.length + 2, []))) := by
    refine noSelectedRay_of_apart (formulaSites_apart_placed fun d hd => ?_)
      (hfA.relocate hτ).mem.1.2
    rcases List.mem_cons.mp hd with rfl | hd
    · exact apart_of_index (by simp)
    · obtain ⟨⟨C, i⟩, hi, rfl⟩ := List.mem_map.mp hd
      have := List.mem_zipIdx hi
      exact apart_of_index (by simp at this ⊢; omega)
  obtain ⟨e₃⟩ := wiredCut_bystander_left hMGU (A := B) (w := (Δ.length + Γ.length + 1, []))
    (v := (Δ.length + Γ.length + 2, [])) (X := named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g)
    (W := CutWiring.etaWires B.dual (Δ.length + Γ.length + 2, []) (Δ.length + Γ.length, [.right]))
    hP
  -- the unit law on the right, for `g`
  have hX := hgA.naming (Q := (B, Δ.length + Γ.length + 1) :: Δ.zipIdx) (by simp) hnf
  have hXA : AdmissibleAt B (Δ.length + Γ.length + 1, [])
      (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g) :=
    admissibleAt_named hgA (by simp) hnf (i := 0) rfl rfl
      (hg.admissible.admissible _ List.mem_cons_self)
  have hap : PlacedApart ((B, ((Δ.length + Γ.length + 1, []) : SequentVertex)) ::
      (B, ((Δ.length + Γ.length + 2, []) : SequentVertex)) ::
        (B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) :: rootsAt Δ.zipIdx) :=
    placedApart_append_zipIdx (l := [(B, ((Δ.length + Γ.length + 1, []) : SequentVertex)),
      (B, ((Δ.length + Γ.length + 2, []) : SequentVertex)),
      (B, ((Δ.length + Γ.length, [.right]) : SequentVertex))]) (by simp)
      (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl <;> simp <;> omega)
  obtain ⟨ρ, hρ⟩ := exists_moves
    (Θ := (B, ((Δ.length + Γ.length + 1, []) : SequentVertex)) :: rootsAt Δ.zipIdx)
    (Θ' := (B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) :: rootsAt Δ.zipIdx) rfl
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _)))))
    (hap.sublist (.cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _)))))
  obtain ⟨e₄⟩ := comp_identity hMGU hap hX hXA hρ
  have e₅ : ρ.relocate (named ((B, Δ.length + Γ.length + 1) :: Δ.zipIdx) g) =
      (moveRel (rootsAt (B :: Δ).zipIdx)
        ((B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) :: rootsAt Δ.zipIdx)).relocate g :=
    IsArrow.relocate_relocate (named_moves' (Γ := B :: Δ) (by simp) hnf) hρ
      (moveRel_moves (exists_moves (by simp [map_fst_rootsAt])
        (rootsAt_apart (zipIdx_nodup _ 0))
        (hap.sublist (.cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _))))))) hgA
  rw [← e₅]
  exact e₁.trans (e₂'.trans (PlainSiteEquivalent.of_equivalent
    ⟨e₃.trans (e₄.disjointUnion (RawConstellation.PresentationEquiv.refl _))⟩))

end CutB


/-! ## The naming of the tensor rule, and the tensor rule -/

section Rule

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The tensor rule on representatives holds**: the tensor rule's representative is, up to `~ps`,
the union of its two premises relocated. -/
theorem tensorRule : TensorRule hMGU := by
  intro A B Γ Δ f g hf hg
  have K := signTestedOver_closed hMGU
  have hfA : IsArrow (rootsAt (A :: Γ).zipIdx) f := K.isArrow hf
  have hgA : IsArrow (rootsAt (B :: Δ).zipIdx) g := K.isArrow hg
  have e := PlainSiteEquivalent.relocate
    (moveRel (rootsAt ((tensorIso A B Γ Δ).pos.map Prod.fst).zipIdx)
      (rootsAt (tensorIso A B Γ Δ).pos)) (tensorCut_right hMGU hf hg)
  have hmσ := named_moves (tensorIso A B Γ Δ).nodup
  have hpos := tensorIso_pos A B Γ Δ
  have hfst : (tensorIso A B Γ Δ).pos.map Prod.fst = Δ ++ Γ ++ [Formula.tensor A B] := by
    rw [hpos]
    simp
  have hTσ := (moves_getElem? hmσ (i := Δ.length + Γ.length)
    (c := (Formula.tensor A B, ((0 + (Δ.length + Γ.length), []) : SequentVertex)))
    (c' := (Formula.tensor A B, ((0, []) : SequentVertex)))
    (by rw [hfst, rootsAt_zipIdx_getElem?]; simp)
    (by rw [hpos]; simp [rootsAt])).2
  simp only [Nat.zero_add] at hTσ
  have hΔσ : ∀ j < Δ.length, (moveRel (rootsAt ((tensorIso A B Γ Δ).pos.map Prod.fst).zipIdx)
      (rootsAt (tensorIso A B Γ Δ).pos)).MovesBelow (0 + j, []) (Γ.length + 1 + j, []) :=
    fun j hj => (moves_getElem? hmσ (i := j) (c := (Δ[j], ((0 + j, []) : SequentVertex)))
      (c' := (Δ[j], ((Γ.length + 1 + j, []) : SequentVertex)))
      (by
        rw [hfst, rootsAt_zipIdx_getElem?, List.append_assoc, List.getElem?_append_left hj]
        simp [hj])
      (by
        rw [hpos, rootsAt, List.map_append, List.map_append, List.append_assoc,
          List.getElem?_append_left (by simp; omega)]
        simp [hj])).2
  have hΓσ : ∀ i < Γ.length, (moveRel (rootsAt ((tensorIso A B Γ Δ).pos.map Prod.fst).zipIdx)
      (rootsAt (tensorIso A B Γ Δ).pos)).MovesBelow (Δ.length + i, []) (1 + i, []) :=
    fun i hi => by
      have := (moves_getElem? hmσ (i := Δ.length + i)
        (c := (Γ[i], ((0 + (Δ.length + i), []) : SequentVertex)))
        (c' := (Γ[i], ((1 + i, []) : SequentVertex)))
        (by
          rw [hfst, rootsAt_zipIdx_getElem?, List.append_assoc,
            List.getElem?_append_right (by omega),
            List.getElem?_append_left (by omega)]
          simp [hi])
        (by
          rw [hpos, rootsAt, List.map_append, List.map_append,
            List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
          simp [hi])).2
      simpa using this
  have hmg := Moves.cons B (movesBelow_path' hTσ [.right]) (moves_zipIdx Δ 0 (Γ.length + 1) hΔσ)
  have hmf := Moves.cons A (movesBelow_path' hTσ [.left]) (moves_zipIdx Γ Δ.length 1 hΓσ)
  have hρg : Moves (moveRel (rootsAt (B :: Δ).zipIdx)
      ((B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) :: rootsAt Δ.zipIdx))
      (rootsAt (B :: Δ).zipIdx) ((B, ((Δ.length + Γ.length, [.right]) : SequentVertex)) ::
        rootsAt Δ.zipIdx) :=
    moveRel_moves (exists_moves (by simp [map_fst_rootsAt]) (rootsAt_apart (zipIdx_nodup _ 0))
      (placedApart_append_zipIdx (l := [(B, ((Δ.length + Γ.length, [.right]) : SequentVertex))])
        (by simp) (by simp)))
  have hτf : Moves (moveRel (rootsAt (A :: Γ).zipIdx)
      ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) :: rootsAt (Γ.zipIdx Δ.length)))
      (rootsAt (A :: Γ).zipIdx) ((A, ((Δ.length + Γ.length, [.left]) : SequentVertex)) ::
        rootsAt (Γ.zipIdx Δ.length)) :=
    moveRel_moves (exists_moves (by simp [map_fst_rootsAt]) (rootsAt_apart (zipIdx_nodup _ 0))
      (placedApart_append_zipIdx (l := [(A, ((Δ.length + Γ.length, [.left]) : SequentVertex))])
        (by simp) (by simp)))
  have hRg : Moves (tensorRelRight B Γ Δ) (rootsAt (B :: Δ).zipIdx)
      ((B, ((0, [.right]) : SequentVertex)) :: rootsAt (Δ.zipIdx (Γ.length + 1))) := by
    have := moveRel_moves (exists_moves (Θ := rootPlacement (B :: Δ) 0)
      (Θ' := (B, child (0, []) .right) :: rootPlacement Δ (Γ.length + 1))
      (by simp [rootPlacement_eq_rootsAt, map_fst_rootsAt]) (rootPlacement_apart _ 0)
      (by
        rw [rootPlacement_eq_rootsAt]
        exact placedApart_append_zipIdx (l := [(B, child (0, []) .right)]) (by simp)
          (by simp [child])))
    unfold tensorRelRight
    rw [← rootPlacement_eq_rootsAt (B :: Δ) 0, ← rootPlacement_eq_rootsAt Δ (Γ.length + 1)]
    exact this
  have hRf : Moves (tensorRelLeft A Γ) (rootsAt (A :: Γ).zipIdx)
      ((A, ((0, [.left]) : SequentVertex)) :: rootsAt (Γ.zipIdx 1)) := by
    have := moveRel_moves (exists_moves (Θ := rootPlacement (A :: Γ) 0)
      (Θ' := (A, child (0, []) .left) :: rootPlacement Γ 1)
      (by simp [rootPlacement_eq_rootsAt, map_fst_rootsAt]) (rootPlacement_apart _ 0)
      (by
        rw [rootPlacement_eq_rootsAt]
        exact placedApart_append_zipIdx (l := [(A, child (0, []) .left)]) (by simp)
          (by simp [child])))
    unfold tensorRelLeft
    rw [← rootPlacement_eq_rootsAt (A :: Γ) 0, ← rootPlacement_eq_rootsAt Γ 1]
    exact this
  rw [SiteRelocation.relocate_disjointUnion, IsArrow.relocate_relocate hρg hmg hRg hgA,
    IsArrow.relocate_relocate hτf hmf hRf hfA] at e
  exact e.trans (PlainSiteEquivalent.of_equivalent ⟨RawConstellation.disjointUnion_comm _ _⟩)

/-- **Item 2**: for a cut-free derivation, the stars of its axioms, relocated to their leaves, are a
sign-tested arrow whose class is the interpretation, an equality in Shulman's hom-set (up to
`~ps`). -/
theorem GDeriv.interp_eq_axStars {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    ∃ h : SignTestedOver (rootPlacement Γ 0) d.axStars,
      (signTestedOver_closed hMGU).laws.cls h = d.interp hMGU :=
  GDeriv.interp_axStars hMGU (tensorRule hMGU) d hd

end Rule

end TranscendentalSyntax.MLL.ProbeMultiplicative
