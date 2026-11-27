import Probe.R00TypedArrows
import Probe.R00OneStarStatement

/-!
# Research probe (#58, C3): the unary case of K3, given the one-star composite

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

`Probe/R00TypedArrows.lean` gives K3's unary maps `F(t) = [h_t]`, `h_t = [+0(x), −1(t)]`, as arrows
`Yᵢ → Yᵢ′` of `admStar` for `t ∈ M(i, i′)`, faithfully (`typedClass_inj`), with `F(x) = 1_{Yᵢ}`
(`typedClass_X`). Here is the rest of the unary case, given the one-star composite
`T : OneStarCutStatement hMGU` (`Probe/R00OneStarStatement.lean`). Every theorem that needs a
composite takes `T` as an explicit argument and has the suffix `_of`.
- (M2) and (M1) (`typedClass_presEps_of`, `typedClass_presDelta_of`): `F(t)` is a comonoid
  morphism (`typedClass_isCMor_of`).
- `F` preserves composition (`typedClass_comp_of`): `F(t′) ∘ F(t) = F(t′[t/x])`.
- Fullness (`eq_typedClass_of_isCMor_of`): every comonoid morphism `Yᵢ → Yᵢ′` is some `F(t)`.
- The bijection, packaged with faithfulness and identities (`unaryK3_of`).

**The method.** Write `[…]` for the one star `listStar […]`, and `±k(p)` for the site ray
`siteRay _ (.address (k, [])) p`. Shulman's composite of two classes is the class of `repComp` of
representatives (main's `homComp_cls`, by definition), and `repComp` is the wired cut of the
operands named at the composite's roots (`repComp_eq`). Naming a one-star arrow is a table
relocation of its rays (`k3_named_listStar`, `k3_named_two`, `k3_named_three`), so the named
operands are one-star members of the two sides of the cut, and `T` computes their wired cut
(`repComp_oneStar_of`): the free rays of the first star, then those of the second under
`cutSubst u N`. Equal classes are `~ps` (`cls_eq`, `cls_eq_iff`), and `~ps` is a congruence of
`repComp` (`repComp_plainSite_congr`).
- (M2): `ε_{Yᵢ′}` named is `[+2(X)]`, and `ε ∘ h_t = [+0(X)] = ε_{Yᵢ}` (`repComp_discard_of`).
- (M1): `δ ∘ h_q = [+0(X), −1(q), −2(q)]`; `h_q ∘₁ δ = [+0(X), −1(X), −2(q[σ₁])]`, and `h_q`
  composed into its middle entry gives `[+0(X), −1(q[σ₁]), −2(q[σ₂])]`, with `σ₁ = cutSubst X 1`
  and `σ₂ = cutSubst X N`. So `h_q` preserves `δ` exactly when these two are `~ps`
  (`presDelta_cls_iff_of`), which they are for a unary `q`, both being `[+0(X), −1(q), −2(q)]`.
- Composition: `h_{t′} ∘ h_t = [+0(X), −1(t′[t/x])] = h_{t′[t/x]}`, since `t′` is unary.
- Fullness. A representative is one star (`literal_arrow_one_star`), given by the list `rs` of its
  rays up to presentation (`exists_listStar_of_admissible`). By Lemma S, `rs` has one ray `+0(p)`
  and one ray `−1(q)`, with plain payloads, and every other ray is plain
  (`literal_listStar_shape`). (M2) makes `ε ∘ [rs]`, that is `rs` without `−1(q)`, `~ps` to
  `[+0(X)]`; so `rs` has no plain ray and `p` is a variable, renamed to `x`: `[rs]` is `h_{q′}` up
  to presentation (`exists_typedArrow_of_presEps_of`). (M1) on `h_{q′}`: `~ps` of one-star
  constellations matches the site rays at equal sites, so `q′[σ₁] = q′[σ₂]`, and `σ₁`, `σ₂` differ
  on every variable but `x` once `N` is above the variables of `q′[σ₁]`: `q′` is unary
  (`isUnary_of_presDelta_of`). Lemma M at the roots (`typedArrow_isAdmissibleArrow_iff`) puts `q′`
  in `M(i, i′)`.

The hand computations of the composites in L2's brief are the ones Lean checks here, unchanged:
the namings, the cut indices (`1`, `3`, `3`, `3`, `2`) and the results.

The generic helpers carry the prefix `k3_`, against clashes with the other files of the namespace.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

/-! ## Namings, free rays and variable bounds of one-star constellations -/

section Tools

/-- **A one-star arrow, named by a table relocation**: its rays relocated one by one. -/
theorem k3_named_listStar {Γ : List Formula} {Q : List (Formula × Nat)} (hQ : Q.map Prod.fst = Γ)
    {l : List Nat} {hl : l.Nodup}
    (hm : MovesPlacement (tableReloc l hl) (rootsAt Γ.zipIdx) (rootsAt Q))
    {rs : List (Term signature)}
    (hloc : Located (placedSites (rootPlacement Γ 0)) (RawConstellation.ofList [listStar rs])) :
    named Q (RawConstellation.ofList [listStar rs]) =
      RawConstellation.ofList [listStar (rs.map (tableReloc l hl).ray)] := by
  subst hQ
  rw [rootPlacement_eq_rootsAt] at hloc
  unfold named
  rw [MovesPlacement.relocate_eq (moveRel_moves ⟨_, hm⟩) hm hloc]
  show RawConstellation.mapRays _ _ = _
  rw [RawConstellation.mapRays_ofList, List.map_cons, List.map_nil, mapRays_listStar]

/-- **A site ray off the two cut addresses has no colour of the cut.** -/
theorem k3_not_selected_address {j : Nat} {w w' v : SequentVertex} {b : Bool} {p : Term signature}
    (hp : PlainTerm p) (h₁ : v ≠ w) (h₂ : v ≠ w') :
    ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) (siteRay b (.address v) p) := by
  rw [hasSelectedColour_siteRay_iff hp]
  rintro (h | h)
  · exact h₁ (StableSite.address.inj h)
  · exact h₂ (StableSite.address.inj h)

/-- **The free rays of a list**, from those of the list without the cut ray. -/
theorem k3_free_of_eraseIdx {P : Term signature → Prop} {rs : List (Term signature)} {c : Nat}
    (h : ∀ r ∈ rs.eraseIdx c, ¬ P r) : ∀ (p : Nat) (hp : p < rs.length), p ≠ c → ¬ P rs[p] :=
  fun p hp hne => h _ (List.mem_eraseIdx_iff_getElem.mpr ⟨p, hp, hne, rfl⟩)

/-- **Every list of naturals is bounded.** -/
theorem k3_exists_lt_of_list : ∀ l : List Nat, ∃ N, ∀ y ∈ l, y < N
  | [] => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | a :: l => by
      obtain ⟨N, hN⟩ := k3_exists_lt_of_list l
      refine ⟨max (a + 1) N, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · have := hN y hy
        omega

/-- **The variables of a list of rays are bounded.** -/
theorem k3_exists_varBound (rs : List (Term signature)) :
    ∃ N, ∀ r ∈ rs, ∀ y, r.HasVar y → y < N := by
  obtain ⟨N, hN⟩ := k3_exists_lt_of_list (rs.flatMap Term.varList)
  exact ⟨N, fun r hr y hy => hN y (List.mem_flatMap.mpr ⟨r, hr, Term.mem_varList hy⟩)⟩

/-- **A unary term has no variable but `0`**, so its rays are bounded by `1`. -/
theorem k3_varBound_one {b : Bool} {ℓ : StableSite} {w : Term signature}
    (h : ∀ x, w.HasVar x → x = 0) : ∀ y, (siteRay b ℓ w).HasVar y → y < 1 := fun y hy => by
  have := h y (hasVar_of_siteRay hy)
  omega

/-- **The substitution of the second star on a unary term** is the substitution of the payload
for `x`. -/
theorem k3_subst_cutSubst_of_unary {t u : Term signature} (ht : ∀ x, t.HasVar x → x = 0) (N : Nat) :
    Term.subst (cutSubst u N) t = substX t u := by
  unfold substX
  refine Term.subst_congr_hasVar _ _ fun x hx => ?_
  rw [ht x hx]
  rfl

/-- **On `x` the substitution of the second star is the payload.** -/
theorem k3_subst_cutSubst_X (u : Term signature) (N : Nat) : Term.subst (cutSubst u N) X = u := rfl

/-- **A unary term, `x` sent to `x`**: the substitution of the second star changes nothing. -/
theorem k3_subst_cutSubst_X_of_unary {t : Term signature} (ht : ∀ x, t.HasVar x → x = 0) (N : Nat) :
    Term.subst (cutSubst X N) t = t := by
  rw [k3_subst_cutSubst_of_unary ht N]
  unfold substX
  refine (Term.subst_congr_hasVar _ (fun x => .var x) fun x hx => ?_).trans (Term.subst_var t)
  rw [ht x hx]
  rfl

/-- **The substitution of the second star is plain** for a plain payload. -/
theorem k3_plainTerm_cutSubst {u : Term signature} (hu : PlainTerm u) (N y : Nat) :
    PlainTerm (cutSubst u N y) := by
  unfold cutSubst
  split
  · exact hu
  · exact .var _

end Tools

/-! ## Composites of one-star arrows at a negative literal -/

section OneStar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The composite of two one-star arrows at a negative literal**, through the one-star
composite: `repComp` names the operands, and the named operands are the members of `T`. -/
theorem repComp_oneStar_of (T : OneStarCutStatement hMGU) {j : Nat}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {f g : RawConstellation signature}
    (hf : IsAdmissibleArrow (rootPlacement (Δ₁ ++ Formula.negAtom j :: Δ₂) 0) f)
    (hg : IsAdmissibleArrow (rootPlacement (Ψ₁ ++ (Formula.negAtom j).dual :: Ψ₂) 0) g)
    {rs₁ rs₂ : List (Term signature)}
    (ef : named (leftNames (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂) f = RawConstellation.ofList [listStar rs₁])
    (eg : named (rightNames (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂) g = RawConstellation.ofList [listStar rs₂])
    {c₁ c₂ : Nat} (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length) {u : Term signature}
    (hu₁ : rs₁[c₁] = siteRay false (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, [])) u)
    (hu₂ : rs₂[c₂] = siteRay true (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, [])) X)
    (hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, [])
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))) rs₁[p])
    (hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, [])
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))) rs₂[q])
    {N : Nat} (hN : ∀ r ∈ rs₁, ∀ y, r.HasVar y → y < N) :
    (repComp hMGU (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂ g f).PresentationEquivalent
      (RawConstellation.ofList
        [listStar (rs₁.eraseIdx c₁ ++ (rs₂.eraseIdx c₂).map (Term.subst (cutSubst u N)))]) := by
  have K := isAdmissibleArrow_closed hMGU
  have hF := K.perm (rootsAt_leftNames_perm (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU K hf (map_fst_leftNames (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂)
      (leftNames_nodup (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hG := K.perm (rootsAt_rightNames_perm (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU K hg (map_fst_rightNames (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂)
      (rightNames_nodup (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂))
  rw [ef] at hF
  rw [eg] at hG
  rw [repComp_eq, ef, eg]
  exact T (repComp_apart (.negAtom j) Ψ₁ Ψ₂ Δ₁ Δ₂) hc₁ hc₂ hF.arrow.mem hG.arrow.mem hu₁ hu₂
    hfree₁ hfree₂ hN

end OneStar

/-! ## The arrows at a literal, as lists of rays -/

section Literal

/-- **`ε_{Yᵢ}` is `[+0(X)]`.** -/
theorem discardArrow_negAtom (i : Nat) :
    TranscendentalSyntax.MLL.ProbeR00.discardArrow (.negAtom i) =
      RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X]] := by
  rw [listStar_singleton]
  rfl

/-- **`δ_{Yᵢ}` is `[+0(X), −1(X), −2(X)]`.** -/
theorem copyArrow_negAtom (i : Nat) :
    TranscendentalSyntax.MLL.ProbeR00.copyArrow (.negAtom i) =
      RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) X, siteRay false (.address (2, [])) X]] := rfl

/-- **`h_t` is `[+0(X), −1(t)]`.** -/
theorem typedArrow_eq (t : Term signature) :
    typedArrow t = RawConstellation.ofList
      [listStar [siteRay true (.address (0, [])) X, siteRay false (.address (1, [])) t]] := by
  rw [listStar_pair]

theorem discardArrow_negAtom_isAdmissibleArrow (i : Nat) :
    IsAdmissibleArrow (rootPlacement [Formula.atom i] 0)
      (TranscendentalSyntax.MLL.ProbeR00.discardArrow (.negAtom i)) :=
  TranscendentalSyntax.MLL.ProbeR00.discardArrow_isAdmissibleArrow (.negAtom i)

theorem copyArrow_negAtom_isAdmissibleArrow (i : Nat) :
    IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i, .negAtom i] 0)
      (TranscendentalSyntax.MLL.ProbeR00.copyArrow (.negAtom i)) :=
  TranscendentalSyntax.MLL.ProbeR00.copyArrow_isAdmissibleArrow (.negAtom i)

/-- **`ε_{Yᵢ′}`, named as the second operand of `ε ∘ f`**: `[+2(X)]`. -/
theorem named_discard_M2 (i i' : Nat) :
    named (rightNames (.negAtom i') [] [] [.atom i] [])
        (TranscendentalSyntax.MLL.ProbeR00.discardArrow (.negAtom i')) =
      RawConstellation.ofList [listStar [siteRay true (.address (2, [])) X]] := by
  have hm : MovesPlacement (tableReloc [2] (by decide)) (rootsAt [Formula.atom i'].zipIdx)
      (rootsAt (rightNames (.negAtom i') [] [] [.atom i] [])) :=
    .cons _ (tableReloc_movesBelow rfl) .nil
  have hloc := (discardArrow_negAtom_isAdmissibleArrow i').arrow.mem.1.2
  rw [discardArrow_negAtom] at hloc ⊢
  rw [k3_named_listStar (Γ := [Formula.atom i']) rfl hm hloc]
  simp only [List.map_cons, List.map_nil, relocate_siteRay]
  rfl

/-- **A two-ray star at the roots `0, 1`, named at `a, b`.** -/
theorem k3_named_two {C₀ C₁ : Formula} {a b : Nat} (hab : [a, b].Nodup) {b₀ b₁ : Bool}
    {p₀ p₁ : Term signature}
    (hloc : Located (placedSites (rootPlacement [C₀, C₁] 0)) (RawConstellation.ofList
      [listStar [siteRay b₀ (.address (0, [])) p₀, siteRay b₁ (.address (1, [])) p₁]]))
    {Q : List (Formula × Nat)} (hQ : Q = [(C₀, a), (C₁, b)]) :
    named Q (RawConstellation.ofList
        [listStar [siteRay b₀ (.address (0, [])) p₀, siteRay b₁ (.address (1, [])) p₁]]) =
      RawConstellation.ofList
        [listStar [siteRay b₀ (.address (a, [])) p₀, siteRay b₁ (.address (b, [])) p₁]] := by
  subst hQ
  rw [k3_named_listStar (Γ := [C₀, C₁]) rfl (l := [a, b]) (hl := hab)
    (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl) .nil)) hloc]
  simp only [List.map_cons, List.map_nil, relocate_siteRay]
  rfl

/-- **A three-ray star at the roots `0, 1, 2`, named at `a, b, c`.** -/
theorem k3_named_three {C₀ C₁ C₂ : Formula} {a b c : Nat} (habc : [a, b, c].Nodup)
    {b₀ b₁ b₂ : Bool} {p₀ p₁ p₂ : Term signature}
    (hloc : Located (placedSites (rootPlacement [C₀, C₁, C₂] 0)) (RawConstellation.ofList
      [listStar [siteRay b₀ (.address (0, [])) p₀, siteRay b₁ (.address (1, [])) p₁,
        siteRay b₂ (.address (2, [])) p₂]]))
    {Q : List (Formula × Nat)} (hQ : Q = [(C₀, a), (C₁, b), (C₂, c)]) :
    named Q (RawConstellation.ofList
        [listStar [siteRay b₀ (.address (0, [])) p₀, siteRay b₁ (.address (1, [])) p₁,
          siteRay b₂ (.address (2, [])) p₂]]) =
      RawConstellation.ofList
        [listStar [siteRay b₀ (.address (a, [])) p₀, siteRay b₁ (.address (b, [])) p₁,
          siteRay b₂ (.address (c, [])) p₂]] := by
  subst hQ
  rw [k3_named_listStar (Γ := [C₀, C₁, C₂]) rfl (l := [a, b, c]) (hl := habc)
    (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl)
      (.cons _ (tableReloc_movesBelow rfl) .nil))) hloc]
  simp only [List.map_cons, List.map_nil, relocate_siteRay]
  rfl

/-- **`h_t`, named at `a, b`**: `[+a(X), −b(t)]`. -/
theorem named_typedArrow {i i' a b : Nat} (hab : [a, b].Nodup) {t : Term signature}
    (hT : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow t))
    {Q : List (Formula × Nat)} (hQ : Q = [(Formula.atom i, a), (Formula.negAtom i', b)]) :
    named Q (typedArrow t) = RawConstellation.ofList
      [listStar [siteRay true (.address (a, [])) X, siteRay false (.address (b, [])) t]] := by
  have hloc := hT.arrow.mem.1.2
  rw [typedArrow_eq] at hloc ⊢
  exact k3_named_two hab hloc hQ

end Literal

/-! ## (M2): `ε ∘ f` -/

section Counit

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`ε_{Yᵢ′} ∘ [rs]`** for a one-star arrow `[rs]` of `Yᵢ^⊥, Yᵢ′` whose ray at `c₁` is the cut ray
`−1(u)`: the other rays of `rs`. -/
theorem repComp_discard_of (T : OneStarCutStatement hMGU) {i i' : Nat} {rs : List (Term signature)}
    (hrs : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0)
      (RawConstellation.ofList [listStar rs]))
    {c₁ : Nat} (hc₁ : c₁ < rs.length) {u : Term signature}
    (hu : rs[c₁] = siteRay false (.address (1, [])) u)
    (hfree : ∀ (p : Nat) (hp : p < rs.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom i') (1, []) (2, []))) rs[p])
    {N : Nat} (hN : ∀ r ∈ rs, ∀ y, r.HasVar y → y < N) :
    (repComp hMGU (.negAtom i') [] [] [.atom i] []
      (TranscendentalSyntax.MLL.ProbeR00.discardArrow (.negAtom i'))
      (RawConstellation.ofList [listStar rs])).PresentationEquivalent
      (RawConstellation.ofList [listStar (rs.eraseIdx c₁)]) := by
  have e := repComp_oneStar_of hMGU T (Ψ₁ := []) (Ψ₂ := []) (Δ₁ := [.atom i]) (Δ₂ := []) hrs
    (discardArrow_negAtom_isAdmissibleArrow i')
    (named_zipIdx (Γ := [Formula.atom i, .negAtom i']) (Γ' := [Formula.atom i, .negAtom i'])
      hrs.arrow rfl) (named_discard_M2 i i')
    hc₁ (show 0 < 1 by decide) hu rfl hfree
    (fun q hq hne => absurd hq (by simp only [List.length_singleton]; omega)) hN
  simp only [List.eraseIdx_cons_zero, List.map_nil, List.append_nil] at e
  exact e

/-- **`h_t` preserves `ε`, on representatives**: `ε_{Yᵢ′} ∘ h_t = ε_{Yᵢ}`, up to presentation. -/
theorem repComp_discard_typed_of (T : OneStarCutStatement hMGU) {i i' : Nat} {t : Term signature}
    (h : InM i i' t) :
    (repComp hMGU (.negAtom i') [] [] [.atom i] []
      (TranscendentalSyntax.MLL.ProbeR00.discardArrow (.negAtom i'))
      (typedArrow t)).PresentationEquivalent
      (TranscendentalSyntax.MLL.ProbeR00.discardArrow (.negAtom i)) := by
  have ht := h.isUnary
  have hT := typedArrow_isAdmissibleArrow h
  rw [typedArrow_eq] at hT ⊢
  rw [discardArrow_negAtom i]
  refine repComp_discard_of hMGU T hT (c₁ := 1) (by simp) rfl ?_ (N := 1) ?_
  · refine k3_free_of_eraseIdx fun r hr => ?_
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_singleton] at hr
    subst hr
    exact k3_not_selected_address plainTerm_X (by decide) (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact k3_varBound_one fun x hx => hx.symm
    · exact k3_varBound_one ht.2

/-- **(M2) for `F(t)`**: `h_t` preserves `ε`. -/
theorem typedClass_presEps_of (T : OneStarCutStatement hMGU) {i i' : Nat} {t : Term signature}
    (h : InM i i' t) :
    PresEps (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h) :=
  (isAdmissibleArrow_closed hMGU).laws.cls_eq
    (repComp_mem hMGU (isAdmissibleArrow_closed hMGU) (A := .negAtom i') (Δ₁ := [.atom i])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (discardArrow_negAtom_isAdmissibleArrow i')
      (typedArrow_isAdmissibleArrow h))
    (discardArrow_negAtom_isAdmissibleArrow i)
    (PlainSiteEquivalent.of_equivalent (repComp_discard_typed_of hMGU T h))

end Counit

/-! ## `F` preserves composition -/

section Composition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`h_{t′} ∘ h_t = h_{t′[t/x]}`**, on representatives, up to presentation. -/
theorem repComp_typed_typed_of (T : OneStarCutStatement hMGU) {i i' i'' : Nat}
    {t t' : Term signature} (h : InM i i' t) (h' : InM i' i'' t') :
    (repComp hMGU (.negAtom i') [] [.negAtom i''] [.atom i] [] (typedArrow t')
      (typedArrow t)).PresentationEquivalent (typedArrow (substX t' t)) := by
  have hT := typedArrow_isAdmissibleArrow h
  have hT' := typedArrow_isAdmissibleArrow h'
  have ht := h.isUnary
  have ht' := h'.isUnary
  have e := repComp_oneStar_of hMGU T (Ψ₁ := []) (Ψ₂ := [.negAtom i'']) (Δ₁ := [.atom i])
    (Δ₂ := []) hT hT' (named_typedArrow (a := 0) (b := 2) (by decide) hT rfl)
    (named_typedArrow (a := 3) (b := 1) (by decide) hT' rfl) (c₁ := 1) (c₂ := 0) (by simp)
    (by simp) (u := t) rfl rfl
    (k3_free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact k3_not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx]))
    (k3_free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact k3_not_selected_address ht'.1 (by simp [cutIdx]) (by simp [cutIdx]))
    (N := 1) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact k3_varBound_one fun x hx => hx.symm
      · exact k3_varBound_one ht.2)
  have e₁ : Term.subst (cutSubst t 1) (siteRay false (.address (1, [])) t') =
      siteRay false (.address (1, [])) (substX t' t) := by
    rw [← k3_subst_cutSubst_of_unary ht'.2 1]
    rfl
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, e₁] at e
  rw [typedArrow_eq (substX t' t)]
  exact e

/-- **`F` preserves composition**: `F(t′) ∘ F(t) = F(t′[t/x])`. -/
theorem typedClass_comp_of (T : OneStarCutStatement hMGU) {i i' i'' : Nat}
    {t t' : Term signature} (h : InM i i' t) (h' : InM i' i'' t') :
    (admStar hMGU).ucomp (typedClass hMGU h') (typedClass hMGU h) =
      typedClass hMGU (inM_substX h h') :=
  (isAdmissibleArrow_closed hMGU).laws.cls_eq
    (repComp_mem hMGU (isAdmissibleArrow_closed hMGU) (A := .negAtom i') (Δ₁ := [.atom i])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := [.negAtom i'']) (typedArrow_isAdmissibleArrow h')
      (typedArrow_isAdmissibleArrow h))
    (typedArrow_isAdmissibleArrow (inM_substX h h'))
    (PlainSiteEquivalent.of_equivalent (repComp_typed_typed_of hMGU T h h'))

end Composition

/-! ## (M1): `δ ∘ f` and `f ∘₂ (f ∘₁ δ)` -/

section Comultiplication

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The composite respects `~ps` in both operands** (as in main's `homComp`). -/
theorem repComp_plainSite_congr {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    {g g' f f' : RawConstellation signature} (hg : PlainSiteEquivalent g g')
    (hf : PlainSiteEquivalent f f') :
    PlainSiteEquivalent (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f) (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g' f') :=
  PlainSiteEquivalent.wiredCut hMGU (PlainSiteEquivalent.relocate _ hf)
    (PlainSiteEquivalent.relocate _ hg)

/-- **`δ_{Yᵢ′} ∘ h_q = [+0(X), −1(q), −2(q)]`**, up to presentation, for a plain `q`. -/
theorem repComp_copy_typed_of (T : OneStarCutStatement hMGU) {i i' : Nat} {q : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q)) :
    (repComp hMGU (.negAtom i') [] [.negAtom i', .negAtom i'] [.atom i] []
      (TranscendentalSyntax.MLL.ProbeR00.copyArrow (.negAtom i'))
      (typedArrow q)).PresentationEquivalent
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) q, siteRay false (.address (2, [])) q]]) := by
  have hδ := copyArrow_negAtom_isAdmissibleArrow i'
  have hloc := hδ.arrow.mem.1.2
  rw [copyArrow_negAtom] at hloc
  obtain ⟨N, hN⟩ := k3_exists_varBound
    [siteRay true (.address (0, [])) X, siteRay false (.address (3, [])) q]
  have e := repComp_oneStar_of hMGU T (Ψ₁ := []) (Ψ₂ := [.negAtom i', .negAtom i'])
    (Δ₁ := [.atom i]) (Δ₂ := []) hq hδ (named_typedArrow (a := 0) (b := 3) (by decide) hq rfl)
    (by
      rw [copyArrow_negAtom]
      exact k3_named_three (a := 4) (b := 1) (c := 2) (by decide) hloc rfl)
    (c₁ := 1) (c₂ := 0) (by simp) (by simp) (u := q) rfl rfl
    (k3_free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact k3_not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx]))
    (k3_free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact k3_not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx])
      · exact k3_not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx]))
    hN
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at e
  exact e

/-- **`h_q ∘₁ δ_{Yᵢ} = [+0(X), −1(X), −2(q[σ₁])]`**, up to presentation, for a plain `q`, with
`σ₁ = cutSubst X 1`. -/
theorem repComp_typed_copy_of (T : OneStarCutStatement hMGU) {i i' : Nat} {q : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q))
    (hqp : PlainTerm q) :
    (repComp hMGU (.negAtom i) [] [.negAtom i'] [.atom i] [.negAtom i] (typedArrow q)
      (TranscendentalSyntax.MLL.ProbeR00.copyArrow (.negAtom i))).PresentationEquivalent
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) X,
        siteRay false (.address (2, [])) (Term.subst (cutSubst X 1) q)]]) := by
  have hδ := copyArrow_negAtom_isAdmissibleArrow i
  have hloc := hδ.arrow.mem.1.2
  rw [copyArrow_negAtom] at hloc
  have e := repComp_oneStar_of hMGU T (Ψ₁ := []) (Ψ₂ := [.negAtom i']) (Δ₁ := [.atom i])
    (Δ₂ := [.negAtom i]) hδ hq
    (by
      rw [copyArrow_negAtom]
      exact k3_named_three (a := 0) (b := 3) (c := 1) (by decide) hloc rfl)
    (named_typedArrow (a := 4) (b := 2) (by decide) hq rfl)
    (c₁ := 1) (c₂ := 0) (by simp) (by simp) (u := X) rfl rfl
    (k3_free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact k3_not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx])
      · exact k3_not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx]))
    (k3_free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact k3_not_selected_address hqp (by simp [cutIdx]) (by simp [cutIdx]))
    (N := 1) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact k3_varBound_one fun x hx => hx.symm)
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at e
  exact e

/-- **`h_q ∘₂ [+0(X), −1(X), −2(s)] = [+0(X), −1(s), −2(q[σ₂])]`**, up to presentation, for plain
`q` and `s`, with `σ₂ = cutSubst X N` for `N` above the variables of `s` and `x`. -/
theorem repComp_typed_inner_of (T : OneStarCutStatement hMGU) {i i' : Nat} {q s : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q))
    (hqp : PlainTerm q) (hsp : PlainTerm s)
    (hs : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i, .negAtom i'] 0)
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) X, siteRay false (.address (2, [])) s]]))
    {N : Nat} (hN0 : 0 < N) (hN : ∀ y, s.HasVar y → y < N) :
    (repComp hMGU (.negAtom i) [] [.negAtom i'] [.atom i] [.negAtom i'] (typedArrow q)
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) X,
        siteRay false (.address (2, [])) s]])).PresentationEquivalent
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) s,
        siteRay false (.address (2, [])) (Term.subst (cutSubst X N) q)]]) := by
  have e := repComp_oneStar_of hMGU T (Ψ₁ := []) (Ψ₂ := [.negAtom i']) (Δ₁ := [.atom i])
    (Δ₂ := [.negAtom i']) hs hq
    (k3_named_three (a := 0) (b := 3) (c := 1) (by decide) hs.arrow.mem.1.2 rfl)
    (named_typedArrow (a := 4) (b := 2) (by decide) hq rfl)
    (c₁ := 1) (c₂ := 0) (by simp) (by simp) (u := X) rfl rfl
    (k3_free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact k3_not_selected_address plainTerm_X (by simp [cutIdx]) (by simp [cutIdx])
      · exact k3_not_selected_address hsp (by simp [cutIdx]) (by simp [cutIdx]))
    (k3_free_of_eraseIdx fun r hr => by
      simp only [List.eraseIdx_cons_zero, List.mem_singleton] at hr
      subst hr
      exact k3_not_selected_address hqp (by simp [cutIdx]) (by simp [cutIdx]))
    (N := N) (fun r hr y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · have : 0 = y := hasVar_of_siteRay hy
        omega
      · have : 0 = y := hasVar_of_siteRay hy
        omega
      · exact hN y (hasVar_of_siteRay hy))
  simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append] at e
  exact e

/-- **(M1) for a plain two-ray arrow `h_q`, on representatives**: `h_q` preserves `δ` exactly when
`[+0(X), −1(q), −2(q)]` and `[+0(X), −1(q[σ₁]), −2(q[σ₂])]` are equal up to `~ps`, with
`σ₁ = cutSubst X 1` and `σ₂ = cutSubst X N` for `N > 0` above the variables of `q[σ₁]`. -/
theorem presDelta_cls_iff_of (T : OneStarCutStatement hMGU) {i i' : Nat} {q : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q))
    (hqp : PlainTerm q) {N : Nat} (hN0 : 0 < N)
    (hN : ∀ y, (Term.subst (cutSubst X 1) q).HasVar y → y < N) :
    PresDelta (literalObj hMGU i) (literalObj hMGU i')
        ((isAdmissibleArrow_closed hMGU).laws.cls hq) ↔
      PlainSiteEquivalent
        (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
          siteRay false (.address (1, [])) q, siteRay false (.address (2, [])) q]])
        (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X,
          siteRay false (.address (1, [])) (Term.subst (cutSubst X 1) q),
          siteRay false (.address (2, [])) (Term.subst (cutSubst X N) q)]]) := by
  have K := isAdmissibleArrow_closed hMGU
  have hδ := copyArrow_negAtom_isAdmissibleArrow i
  have hδ' := copyArrow_negAtom_isAdmissibleArrow i'
  have hI := repComp_mem hMGU K (A := .negAtom i) (Δ₁ := [.atom i]) (Δ₂ := [.negAtom i])
    (Ψ₁ := []) (Ψ₂ := [.negAtom i']) hq hδ
  have hL : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i', .negAtom i'] 0) _ :=
    repComp_mem hMGU K (A := .negAtom i') (Δ₁ := [.atom i]) (Δ₂ := []) (Ψ₁ := [])
      (Ψ₂ := [.negAtom i', .negAtom i']) hδ' hq
  have hR : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i', .negAtom i'] 0) _ :=
    repComp_mem hMGU K (A := .negAtom i) (Δ₁ := [.atom i]) (Δ₂ := [.negAtom i'])
      (Ψ₁ := []) (Ψ₂ := [.negAtom i']) hq hI
  have eI := repComp_typed_copy_of hMGU T hq hqp
  have hsp : PlainTerm (Term.subst (cutSubst X 1) q) :=
    hqp.subst_closed _ (k3_plainTerm_cutSubst plainTerm_X 1)
  have hs := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent eI)).mp hI
  have eO := repComp_typed_inner_of hMGU T hq hqp hsp hs hN0 hN
  have eL := PlainSiteEquivalent.of_equivalent (repComp_copy_typed_of hMGU T hq)
  have eR := (repComp_plainSite_congr hMGU (A := .negAtom i) (Ψ₁ := []) (Ψ₂ := [.negAtom i'])
    (Δ₁ := [.atom i]) (Δ₂ := [.negAtom i']) (PlainSiteEquivalent.refl (typedArrow q))
    (PlainSiteEquivalent.of_equivalent eI)).trans (PlainSiteEquivalent.of_equivalent eO)
  show K.laws.cls hL = K.laws.cls hR ↔ _
  exact (K.laws.cls_eq_iff hL hR).trans
    ⟨fun e => (eL.symm.trans e).trans eR, fun e => (eL.trans e).trans eR.symm⟩

/-- **(M1) for `F(t)`**: `h_t` preserves `δ`. -/
theorem typedClass_presDelta_of (T : OneStarCutStatement hMGU) {i i' : Nat} {t : Term signature}
    (h : InM i i' t) :
    PresDelta (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h) := by
  have ht := h.isUnary
  refine (presDelta_cls_iff_of hMGU T (typedArrow_isAdmissibleArrow h) ht.1 (N := 1)
    (by decide) fun y hy => ?_).mpr ?_
  · rw [k3_subst_cutSubst_X_of_unary ht.2] at hy
    have := ht.2 y hy
    omega
  · rw [k3_subst_cutSubst_X_of_unary ht.2]
    exact PlainSiteEquivalent.refl _

/-- **`F(t)` is a comonoid morphism `Yᵢ → Yᵢ′`**: (M1) and (M2). -/
theorem typedClass_isCMor_of (T : OneStarCutStatement hMGU) {i i' : Nat} {t : Term signature}
    (h : InM i i' t) :
    IsCMor (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h) :=
  ⟨typedClass_presDelta_of hMGU T h, typedClass_presEps_of hMGU T h⟩

end Comultiplication

/-! ## One-star constellations: their rays, and `~ps` between them -/

section Rays

theorem k3_rayRef_listStar_zero (rs : List (Term signature)) (p : Nat) :
    (RawConstellation.ofList [listStar rs]).rayRef 0 p = rs[p]? := by
  unfold RawConstellation.rayRef
  show (if h : p < rs.length then some rs[p] else none) = _
  by_cases h : p < rs.length
  · rw [dite_eq_left h, List.getElem?_eq_getElem h]
  · rw [dite_eq_right h, List.getElem?_eq_none (by omega)]

theorem k3_rayRef_listStar_succ (rs : List (Term signature)) (k p : Nat) :
    (RawConstellation.ofList [listStar rs]).rayRef (k + 1) p = none := rfl

/-- **The rays of a one-star constellation** are those of its list, in its star `0`. -/
theorem k3_rayRef_listStar {rs : List (Term signature)} {k p : Nat} {x : Term signature} :
    (RawConstellation.ofList [listStar rs]).rayRef k p = some x ↔ k = 0 ∧ rs[p]? = some x := by
  cases k with
  | zero => rw [k3_rayRef_listStar_zero]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | succ k => rw [k3_rayRef_listStar_succ]; simp

/-- **A ray of a star given by a list is in the list.** -/
theorem k3_listStar_snd_mem (L : List (Term signature)) (j : Fin L.length) :
    (listStar L).2 j ∈ L :=
  List.getElem_mem _

theorem k3_listStar_singleton_snd (a : Term signature) (j : Fin [a].length) :
    (listStar [a]).2 j = a :=
  List.getElem_singleton _

/-- **The transposition of `a` and `0`.** -/
def k3_swapFn (a x : Nat) : Nat := if x = a then 0 else if x = 0 then a else x

theorem k3_swapFn_swapFn (a x : Nat) : k3_swapFn a (k3_swapFn a x) = x := by
  unfold k3_swapFn
  by_cases h1 : x = a
  · subst h1
    by_cases h2 : x = 0
    · subst h2; simp
    · simp
  · by_cases h2 : x = 0
    · subst h2; simp
    · simp [h1, h2]

/-- **The transposition of `a` and `0`**, as a permutation of the variables. -/
def k3_swapZero (a : Nat) : VariablePermutation where
  forward := k3_swapFn a
  backward := k3_swapFn a
  leftInv := k3_swapFn_swapFn a
  rightInv := k3_swapFn_swapFn a

/-- **A bijection onto `Fin 1` is from `Fin 1`.** -/
theorem k3_eq_one_of_indexBijection {n : Nat} (π : IndexBijection (Fin n) (Fin 1)) : n = 1 := by
  have h1 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (π.backward 0).isLt
  refine Nat.le_antisymm (Nat.le_of_not_lt fun h2 => ?_) h1
  have e : π.forward ⟨0, h1⟩ = π.forward ⟨1, h2⟩ := Fin.ext (by
    have := (π.forward ⟨0, h1⟩).isLt
    have := (π.forward ⟨1, h2⟩).isLt
    omega)
  have := congrArg π.backward e
  rw [π.leftInv, π.leftInv] at this
  exact absurd (congrArg Fin.val this) (by simp)

/-- **A site ray is one ray only with itself**, up to the sites of plain rays. -/
theorem k3_sameRay_siteRay {b : Bool} {ℓ : StableSite} {t r : Term signature}
    (h : SameRayUpToSite (siteRay b ℓ t) r) : r = siteRay b ℓ t := by
  rcases h with h | ⟨ℓ₁, ℓ₂, u, hu, h₁, -⟩
  · exact h.symm
  · exact absurd (h₁ ▸ plainTerm_unaryApp hu) siteRay_not_plain

/-- **`~ps` between one-star constellations**: one bijection of the rays and one permutation of the
variables, under which corresponding rays are one ray, up to the site of a plain ray. -/
theorem k3_plainSiteEquivalent_oneStar {L L' : List (Term signature)}
    (h : PlainSiteEquivalent (RawConstellation.ofList [listStar L])
      (RawConstellation.ofList [listStar L'])) :
    ∃ (π : IndexBijection (Fin L.length) (Fin L'.length)) (ν : VariablePermutation),
      ∀ i : Fin L.length, SameRayUpToSite (Term.rename ν.forward ((listStar L).2 i))
        ((listStar L').2 (π.forward i)) := by
  obtain ⟨b, hb⟩ := plainSiteEquivalent_iff.mp h
  have hb' := hb ⟨0, rfl⟩
  revert hb'
  generalize b.forward ⟨0, rfl⟩ = o'
  obtain ⟨k, hk⟩ := o'
  have hk0 : k = 0 := by
    have := RawConstellation.ofList_isSome_iff.mp hk
    simp only [List.length_singleton] at this
    omega
  subst hk0
  rintro ⟨π, ν, hπ⟩
  exact ⟨π, ν, hπ⟩

/-- **Substitutions that agree on a term agree on its variables.** -/
theorem k3_subst_eq_on_hasVar {θ η : Nat → Term signature} {t : Term signature}
    (h : Term.subst θ t = Term.subst η t) : ∀ y, t.HasVar y → θ y = η y := by
  induction t with
  | var x =>
      intro y hy
      change x = y at hy
      subst hy
      exact h
  | app head args ih =>
      intro y hy
      obtain ⟨k, hk⟩ := hy
      change Term.app head (fun i => Term.subst θ (args i)) =
        Term.app head (fun i => Term.subst η (args i)) at h
      exact ih k (congrFun (eq_of_heq (Term.app.inj h).2) k) y hk

/-- **The ray at the root `1` of `[+0(p₀), −1(p₁), −2(p₂)]`.** -/
theorem k3_payload_of_mem_one {u p₀ p₁ p₂ : Term signature}
    (h : siteRay false (.address (1, [])) u ∈ [siteRay true (.address (0, [])) p₀,
      siteRay false (.address (1, [])) p₁, siteRay false (.address (2, [])) p₂]) : u = p₁ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact absurd (siteRay_inj h).1 (by decide)
  · exact (siteRay_inj h).2.2
  · exact absurd (Prod.mk.inj (StableSite.address.inj (siteRay_inj h).2.1)).1 (by decide)

/-- **The ray at the root `2` of `[+0(p₀), −1(p₁), −2(p₂)]`.** -/
theorem k3_payload_of_mem_two {u p₀ p₁ p₂ : Term signature}
    (h : siteRay false (.address (2, [])) u ∈ [siteRay true (.address (0, [])) p₀,
      siteRay false (.address (1, [])) p₁, siteRay false (.address (2, [])) p₂]) : u = p₂ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact absurd (siteRay_inj h).1 (by decide)
  · exact absurd (Prod.mk.inj (StableSite.address.inj (siteRay_inj h).2.1)).1 (by decide)
  · exact (siteRay_inj h).2.2

/-- **`[+0(a), −1(q)]` is a variant of `h_{q′}`**, `q′` the renaming of `q` by the transposition of
`a` and `0`. -/
theorem k3_listStar_two_variant (a : Nat) (q : Term signature) :
    (listStar [siteRay true (.address (0, [])) (.var a),
      siteRay false (.address (1, [])) q]).Variant
      (listStar [siteRay true (.address (0, [])) X,
        siteRay false (.address (1, [])) (Term.rename (k3_swapZero a).forward q)]) := by
  refine ⟨IndexBijection.identity _, k3_swapZero a, fun k => ?_⟩
  match k with
  | ⟨0, _⟩ =>
      show Term.rename (k3_swapFn a) (siteRay true (.address (0, [])) (.var a)) =
        siteRay true (.address (0, [])) X
      rw [rename_siteRay]
      show siteRay true _ (.var (k3_swapFn a a)) = _
      unfold k3_swapFn
      rw [ite_eq_left rfl]
      rfl
  | ⟨1, _⟩ => exact rename_siteRay _ _ _ _

end Rays

/-! ## Every comonoid morphism `Yᵢ → Yᵢ′` is some `F(t)` -/

section Fullness

/-- **Being a comonoid morphism is a property of the arrow.** -/
theorem k3_isCMor_of_eq {α : Type} {S : StarPoly α} {X Y : CObj S}
    {f g : S.Hom [S.dual X.carrier, Y.carrier]} (e : f = g) (h : IsCMor X Y f) : IsCMor X Y g :=
  e ▸ h

/-- **An admissible arrow of `Yᵢ^⊥, Yᵢ′` is one star**, up to presentation. -/
theorem exists_listStar_of_admissible {i i' : Nat} {φ : RawConstellation signature}
    (hφ : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) φ) :
    ∃ rs : List (Term signature),
      φ.PresentationEquivalent (RawConstellation.ofList [listStar rs]) := by
  obtain ⟨k₀, hk₀, hall, -, -⟩ := literal_arrow_one_star hφ
  refine ⟨List.ofFn (φ.starAt ⟨k₀, hk₀⟩).2, ?_⟩
  rw [listStar_ofFn]
  exact ⟨presentationEquiv_ofList φ [⟨k₀, hk₀⟩] (by simp)
    fun o => List.mem_singleton.mpr (Subtype.ext (hall o.val o.property))⟩

/-- **The leaves of `Yᵢ^⊥, Yᵢ′`** are the two roots. -/
theorem k3_placedSites_literals {i i' : Nat} {ℓ : StableSite}
    (h : placedSites (rootPlacement [Formula.atom i, .negAtom i'] 0) ℓ) :
    ℓ = .address (0, []) ∨ ℓ = .address (1, []) := by
  obtain ⟨c, hc, hℓ⟩ := h
  change c ∈ [(Formula.atom i, ((0 : Nat), ([] : List Branch))), (.negAtom i', (1, []))] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl hℓ
  · exact .inr hℓ

/-- **The rays of a one-star admissible arrow of `Yᵢ^⊥, Yᵢ′`** (Lemma S): one `+0(p)` and one
`−1(q)`, with plain payloads, and every other ray plain. -/
theorem literal_listStar_shape {i i' : Nat} {rs : List (Term signature)}
    (hrs : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0)
      (RawConstellation.ofList [listStar rs])) :
    ∃ (c₀ c₁ : Nat) (h₀ : c₀ < rs.length) (h₁ : c₁ < rs.length) (p q : Term signature),
      rs[c₀] = siteRay true (.address (0, [])) p ∧ rs[c₁] = siteRay false (.address (1, [])) q ∧
      PlainTerm p ∧ PlainTerm q ∧
      ∀ (k : Nat) (hk : k < rs.length), k ≠ c₀ → k ≠ c₁ → PlainTerm rs[k] := by
  obtain ⟨-, h2, h3, h4, -⟩ := lemmaS (N := .negAtom i) (a := (0, []))
    (Θ := [(.negAtom i', (1, []))]) (.negAtom i)
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact .negAtom i') hrs
  have hloc := hrs.arrow.mem.1.2
  have site₀ : placedSites (rootPlacement [Formula.atom i, .negAtom i'] 0) (.address (0, [])) :=
    ⟨_, List.mem_cons_self, rfl⟩
  have site₁ : placedSites (rootPlacement [Formula.atom i, .negAtom i'] 0) (.address (1, [])) :=
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  obtain ⟨k₀, ⟨c₀, p, hc₀⟩, -⟩ := h2 _ site₀
  obtain ⟨k₁, ⟨c₁, q, hc₁⟩, -⟩ := h2 _ site₁
  obtain ⟨rfl, hc₀'⟩ := k3_rayRef_listStar.mp hc₀
  obtain ⟨rfl, hc₁'⟩ := k3_rayRef_listStar.mp hc₁
  obtain ⟨h₀, e₀⟩ := List.getElem?_eq_some_iff.mp hc₀'
  obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp hc₁'
  have plain_of : ∀ {k : Nat} (hk : k < rs.length) {b : Bool} {ℓ : StableSite}
      {t : Term signature}, rs[k] = siteRay b ℓ t → PlainTerm t := by
    intro k hk b ℓ t e
    rcases hloc 0 k rs[k] (k3_rayRef_listStar.mpr ⟨rfl, List.getElem?_eq_getElem hk⟩) with
      ⟨b', ℓ', t', -, ht', e'⟩ | hp
    · rw [e] at e'
      obtain ⟨-, -, rfl⟩ := siteRay_inj e'
      exact ht'
    · rw [e] at hp
      exact absurd hp siteRay_not_plain
  refine ⟨c₀, c₁, h₀, h₁, p, q, e₀, e₁, plain_of h₀ e₀, plain_of h₁ e₁, fun k hk hk₀ hk₁ => ?_⟩
  rcases hloc 0 k rs[k] (k3_rayRef_listStar.mpr ⟨rfl, List.getElem?_eq_getElem hk⟩) with
    ⟨b, ℓ, t, hℓ, -, e⟩ | hp
  · exfalso
    have hr : (RawConstellation.ofList [listStar rs]).rayRef 0 k = some (siteRay b ℓ t) :=
      k3_rayRef_listStar.mpr ⟨rfl, by rw [List.getElem?_eq_getElem hk, e]⟩
    rcases k3_placedSites_literals hℓ with rfl | rfl
    · cases b
      · exact h4 _ site₀ ⟨0, k, t, hr⟩
      · exact hk₀ (Prod.mk.inj (h3 _ site₀ hr hc₀)).2
    · cases b
      · exact hk₁ (Prod.mk.inj (h3 _ site₁ hr hc₁)).2
      · exact h4 _ site₁ ⟨0, k, t, hr⟩
  · exact hp

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **(M2) makes a one-star arrow two rays**: if `[rs]` preserves `ε`, then `[rs]` is
`h_{q′} = [+0(X), −1(q′)]` up to presentation, for a plain `q′`. `ε ∘ [rs]` is `rs` without its
ray `−1(q)`, and it is `[+0(X)]` up to `~ps`: so `rs` has two rays, and the payload of `+0(p)` is a
variable, renamed to `x`. -/
theorem exists_typedArrow_of_presEps_of (T : OneStarCutStatement hMGU) {i i' : Nat}
    {rs : List (Term signature)}
    (hrs : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0)
      (RawConstellation.ofList [listStar rs]))
    (hε : PresEps (literalObj hMGU i) (literalObj hMGU i')
      ((isAdmissibleArrow_closed hMGU).laws.cls hrs)) :
    ∃ q', PlainTerm q' ∧
      (RawConstellation.ofList [listStar rs]).PresentationEquivalent (typedArrow q') := by
  obtain ⟨c₀, c₁, h₀, h₁, p, q, e₀, e₁, hp, hq, hplain⟩ := literal_listStar_shape hrs
  obtain ⟨N, hN⟩ := k3_exists_varBound rs
  have hne : c₀ ≠ c₁ := by
    rintro rfl
    rw [e₀] at e₁
    exact absurd (siteRay_inj e₁).1 (by decide)
  have hfree : ∀ (k : Nat) (hk : k < rs.length), k ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom i') (1, []) (2, []))) rs[k] := by
    intro k hk hk₁
    by_cases hk₀ : k = c₀
    · subst hk₀
      rw [e₀]
      exact k3_not_selected_address hp (by decide) (by decide)
    · exact PlainTerm.not_hasSelectedColour (hplain k hk hk₀ hk₁)
  have e := repComp_discard_of hMGU T hrs h₁ e₁ hfree hN
  have hε' := ((isAdmissibleArrow_closed hMGU).laws.cls_eq_iff
    (repComp_mem hMGU (isAdmissibleArrow_closed hMGU) (A := .negAtom i') (Δ₁ := [.atom i])
      (Δ₂ := []) (Ψ₁ := []) (Ψ₂ := []) (discardArrow_negAtom_isAdmissibleArrow i') hrs)
    (discardArrow_negAtom_isAdmissibleArrow i)).mp hε
  have e₂ : PlainSiteEquivalent (RawConstellation.ofList [listStar (rs.eraseIdx c₁)])
      (RawConstellation.ofList [listStar [siteRay true (.address (0, [])) X]]) := by
    rw [← discardArrow_negAtom i]
    exact (PlainSiteEquivalent.of_equivalent e).symm.trans hε'
  obtain ⟨π, ν, hπ⟩ := k3_plainSiteEquivalent_oneStar e₂
  have hl1 := k3_eq_one_of_indexBijection π
  have hl2 : rs.length = 2 := by
    rw [List.length_eraseIdx, ite_eq_left h₁] at hl1
    omega
  obtain ⟨r₀, r₁, rfl⟩ : ∃ r₀ r₁, rs = [r₀, r₁] := by
    rcases rs with _ | ⟨r₀, _ | ⟨r₁, _ | ⟨r₂, rs⟩⟩⟩
    · simp only [List.length_nil] at hl2; omega
    · simp only [List.length_cons, List.length_nil] at hl2; omega
    · exact ⟨r₀, r₁, rfl⟩
    · simp only [List.length_cons] at hl2; omega
  -- the payload of `+0(p)` is a variable
  have hvar : ∀ (j : Fin 1),
      SameRayUpToSite (Term.rename ν.forward (siteRay true (.address (0, [])) p))
        ((listStar [siteRay true (.address (0, [])) X]).2 j) → ∃ a, p = .var a := by
    intro j h
    rw [rename_siteRay, k3_listStar_singleton_snd] at h
    have e₃ := (siteRay_inj (k3_sameRay_siteRay h)).2.2
    cases p with
    | var a => exact ⟨a, rfl⟩
    | app f args => cases e₃
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (c₀ = 0 ∧ c₁ = 1) ∨ (c₀ = 1 ∧ c₁ = 0) := by
    simp only [List.length_cons, List.length_nil] at h₀ h₁
    omega
  · obtain rfl : r₀ = siteRay true (.address (0, [])) p := e₀
    obtain rfl : r₁ = siteRay false (.address (1, [])) q := e₁
    obtain ⟨a, rfl⟩ := hvar _ (hπ ⟨0, Nat.zero_lt_one⟩)
    refine ⟨_, hq.rename (k3_swapZero a).forward, ?_⟩
    rw [typedArrow_eq]
    exact TranscendentalSyntax.MLL.ProbeR00.d4_ofList_equivalent rfl fun k hk => by
      obtain rfl : k = 0 := by simp only [List.length_singleton] at hk; omega
      exact k3_listStar_two_variant a q
  · obtain rfl : r₁ = siteRay true (.address (0, [])) p := e₀
    obtain rfl : r₀ = siteRay false (.address (1, [])) q := e₁
    obtain ⟨a, rfl⟩ := hvar _ (hπ ⟨0, Nat.zero_lt_one⟩)
    refine ⟨_, hq.rename (k3_swapZero a).forward, ?_⟩
    rw [typedArrow_eq]
    exact TranscendentalSyntax.MLL.ProbeR00.d4_ofList_equivalent rfl fun k hk => by
      obtain rfl : k = 0 := by simp only [List.length_singleton] at hk; omega
      exact (RawStar.variant_of_perm (List.Perm.swap _ _ [])).trans (k3_listStar_two_variant a q)

/-- **(M1) makes a two-ray arrow unary**: if `h_q` preserves `δ`, then `q` has no variable but
`x`. Its two sides are `[+0(X), −1(q), −2(q)]` and `[+0(X), −1(q[σ₁]), −2(q[σ₂])]`; `~ps` matches
the rays at equal sites, so `q[σ₁] = q[σ₂]`, and `σ₁`, `σ₂` differ on every variable but `x`. -/
theorem isUnary_of_presDelta_of (T : OneStarCutStatement hMGU) {i i' : Nat} {q : Term signature}
    (hq : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) (typedArrow q))
    (hqp : PlainTerm q)
    (hδ : PresDelta (literalObj hMGU i) (literalObj hMGU i')
      ((isAdmissibleArrow_closed hMGU).laws.cls hq)) :
    IsUnary q := by
  obtain ⟨B, hB⟩ := k3_exists_varBound [q]
  have hB' : ∀ y, q.HasVar y → y < B := hB q List.mem_cons_self
  have hN : ∀ y, (Term.subst (cutSubst X 1) q).HasVar y → y < B + 1 := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hasVar_subst hy
    have := hB' x hx
    unfold cutSubst at hxy
    by_cases h0 : x = 0
    · rw [ite_eq_left h0] at hxy
      have : 0 = y := hxy
      omega
    · rw [ite_eq_right h0] at hxy
      have : x + 1 = y := hxy
      omega
  have e := (presDelta_cls_iff_of hMGU T hq hqp (N := B + 1) (by omega) hN).mp hδ
  obtain ⟨π, ν, hπ⟩ := k3_plainSiteEquivalent_oneStar e
  have m₁ := hπ ⟨1, by simp⟩
  have m₂ := hπ ⟨2, by simp⟩
  change SameRayUpToSite (Term.rename ν.forward (siteRay false (.address (1, [])) q)) _ at m₁
  change SameRayUpToSite (Term.rename ν.forward (siteRay false (.address (2, [])) q)) _ at m₂
  rw [rename_siteRay] at m₁ m₂
  have l₁ := k3_listStar_snd_mem _ (π.forward ⟨1, by simp⟩)
  have l₂ := k3_listStar_snd_mem _ (π.forward ⟨2, by simp⟩)
  rw [k3_sameRay_siteRay m₁] at l₁
  rw [k3_sameRay_siteRay m₂] at l₂
  have e₁ := k3_payload_of_mem_one l₁
  have e₂ := k3_payload_of_mem_two l₂
  have e₁₂ := k3_subst_eq_on_hasVar (e₁.symm.trans e₂)
  refine ⟨hqp, fun y hy => Classical.byContradiction fun hy0 => ?_⟩
  have e₃ := e₁₂ y hy
  unfold cutSubst at e₃
  rw [ite_eq_right hy0, ite_eq_right hy0] at e₃
  have e₄ : y + 1 = y + (B + 1) := Term.var.inj e₃
  have := hB' y hy
  omega

/-- **Every comonoid morphism `Yᵢ → Yᵢ′` is some `F(t)`** (fullness). A representative is one star
(Lemma S); (M2) makes it `h_{q′}`; (M1) makes `q′` unary; Lemma M at the roots puts `q′` in
`M(i, i′)`. -/
theorem eq_typedClass_of_isCMor_of (T : OneStarCutStatement hMGU) {i i' : Nat}
    {f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
      (literalObj hMGU i').carrier]}
    (hf : IsCMor (literalObj hMGU i) (literalObj hMGU i') f) :
    ∃ t, ∃ h : InM i i' t, f = typedClass hMGU h := by
  have K := isAdmissibleArrow_closed hMGU
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Quotient.exists_rep f
  have hφ' : IsAdmissibleArrow (rootPlacement [Formula.atom i, .negAtom i'] 0) φ := hφ
  obtain ⟨rs, ers⟩ := exists_listStar_of_admissible hφ'
  have hrs := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent ers)).mp hφ'
  have e₁ : K.laws.cls hφ' = K.laws.cls hrs :=
    K.laws.cls_eq _ _ (PlainSiteEquivalent.of_equivalent ers)
  have hf₁ := k3_isCMor_of_eq (X := literalObj hMGU i) (Y := literalObj hMGU i') e₁ hf
  obtain ⟨q, hqp, eq⟩ := exists_typedArrow_of_presEps_of hMGU T hrs hf₁.2
  have hq := (IsAdmissibleArrow.congr (PlainSiteEquivalent.of_equivalent eq)).mp hrs
  have e₂ : K.laws.cls hrs = K.laws.cls hq :=
    K.laws.cls_eq _ _ (PlainSiteEquivalent.of_equivalent eq)
  have hf₂ := k3_isCMor_of_eq (X := literalObj hMGU i) (Y := literalObj hMGU i') e₂ hf₁
  have hu := isUnary_of_presDelta_of hMGU T hq hqp hf₂.1
  exact ⟨q, (typedArrow_isAdmissibleArrow_iff hu).mp hq, e₁.trans e₂⟩

end Fullness

/-! ## The unary case of K3 -/

section K3

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The unary case of K3 in the model**, given the one-star composite: `F(t) = [h_t]` is a
bijection from `M(i, i′)` onto the comonoid morphisms `Yᵢ → Yᵢ′`, and it is a functor on the
`Yᵢ`.
- every `F(t)` is a comonoid morphism;
- every comonoid morphism `Yᵢ → Yᵢ′` is some `F(t)`;
- `F` is injective (`typedClass_inj`);
- `F(x) = 1_{Yᵢ}` (`typedClass_X`);
- `F(t′) ∘ F(t) = F(t′[t/x])`. -/
theorem unaryK3_of (T : OneStarCutStatement hMGU) :
    (∀ {i i' : Nat} {t : Term signature} (h : InM i i' t),
        IsCMor (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h)) ∧
      (∀ {i i' : Nat}
        (f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
          (literalObj hMGU i').carrier]),
        IsCMor (literalObj hMGU i) (literalObj hMGU i') f →
          ∃ t, ∃ h : InM i i' t, f = typedClass hMGU h) ∧
      (∀ {i i' : Nat} {t t' : Term signature} (h : InM i i' t) (h' : InM i i' t'),
        typedClass hMGU h = typedClass hMGU h' → t = t') ∧
      (∀ i : Nat, typedClass hMGU (inM_X i) = (admStar hMGU).idt (.negAtom i)) ∧
      (∀ {i i' i'' : Nat} {t t' : Term signature} (h : InM i i' t) (h' : InM i' i'' t'),
        (admStar hMGU).ucomp (typedClass hMGU h') (typedClass hMGU h) =
          typedClass hMGU (inM_substX h h')) :=
  ⟨fun h => typedClass_isCMor_of hMGU T h, fun _ hf => eq_typedClass_of_isCMor_of hMGU T hf,
    fun h h' e => typedClass_inj hMGU h h' e, typedClass_X hMGU,
    fun h h' => typedClass_comp_of hMGU T h h'⟩

end K3

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
