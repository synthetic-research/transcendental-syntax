import Probe.R00ExplicitRepStatements

/-!
# Research probe (#58, C3): the explicit representative of `famK3F`

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

The statements of `Probe/R00ExplicitRepStatements.lean`, proved as stated there. The one-output
agreement (`explicitRaysOneOutput`) and the admissibility of `⊎ₛ [explicitRays f s]`
(`explicitRays_isAdmissibleArrow`, the step that `Probe/R00GeneralK3.lean` leaves open) are
unconditional. The class (`explicitRep_of`) and its corollary (`explicitRepCMor_of`) take the
multi-link composite with several cut rays per star, `G : GenMultiCutStatement hMGU`, as an explicit
argument; it is used once, for the composite `∂ ∘ E` below.

Notation as in `Probe/R00Decomposition.lean`: `[…]` is the star `listStar […]`, `±r(π)(p)` the site
ray `siteRay _ (.address (r, π)) p`, `±r(p)` is `±r([])(p)`. `N = parList (i :: l)`, with the leaf
routes `π_s`; `M = parList (j :: l′)`, with the leaf routes `π′_k`; `E = ⊎ₛ [explicitRays f s]`. For
two or more outputs, `M = X_j^⊥ ⅋ D` with `D = parList (j′ :: l″)`, whose leaf routes are `π″_k`,
and `f_tail` (`er_tail`) is `f` on the outputs after the first: `π′_0 = [l]`,
`π′_{k+1} = r :: π″_k`.

- **One output** (`explicitRaysOneOutput`): `List.finRange 1` is `[0]`, and the two cases of
  `φ 0 = s` give the two cases of `dc_rays`.
- **Admissibility** (`explicitRays_isAdmissibleArrow`), by induction on the outputs: route (B), a
  composite of admissible arrows, then main's par rule. No test is built, and `G` is not used.
  - One output: `E` is `Q_{φ 0, t 0}` (`explicitRaysOneOutput`), admissible by `decompF_eq_cls_of`
    with the multi-link composite `wiredCut_multi`.
  - Outputs `j :: j′ :: l″`: the unpacked pairing `P = E_{f_tail} ∘₂ (Q_{φ 0, t 0} ∘₁ δ_N)`, over
    `N^⊥, X_j^⊥, D` at the roots, is admissible (`repComp_mem`). Both cuts are at the input `N`,
    where each star of the first operand holds one cut ray, so `wiredCut_multi` computes them
    (`dc_repComp_inner_of`, `er_repComp_outer_of`): `P ~ps ⊎ₛ [er_qRays f 0 1 2 s]`, the star of `s`
    being `+0(π_s)(x)`, then `−1(t_0)` if `φ 0 = s`, then `−2(π″_k)(t_{k+1})` for the `k` with
    `φ (k + 1) = s`, in increasing `k`. The payloads are unary, so the cuts' substitutions keep
    them. A relocation that moves the roots `1` and `2` to the children `(1, [l])` and `(1, [r])`
    sends `⊎ₛ [er_qRays f 0 1 2 s]` to `E` (`er_qRays_reloc`), so `E` is an admissible arrow over
    `N^⊥` at `0`, `X_j^⊥` at `(1, [l])` and `D` at `(1, [r])` (`IsAdmissibleArrow.relocate`), that
    is over `N^⊥, M` at the roots (main's `isAdmissibleArrow_par_iff`).
- **The class** (`explicitRep_of`), by induction on the outputs. The route is not the one sketched
  in the statement file, which computes the projections one by one: it goes through Fox's pairing.
  - One output: `famK3F f = decompF (φ 0, t 0)` (`famK3F_eq_iff`, `famProj_nil`), whose class is
    that of `Q_{φ 0, t 0}` (`decompF_eq_cls_of`).
  - Outputs `j :: j′ :: l″`: `famK3F f` is Fox's pairing `⟨a, b⟩` of `a = decompF (φ 0, t 0)` and
    `b = famK3F f_tail`, by the uniqueness of `Cotensor.fox`: its projections are those
    (`famProj_famK3F`, `er_famTail_famK3F`), and it is a comonoid morphism into Fox's object on
    `X_j^⊥ ⅋ D`, which has the structure of `famObj (j :: j′ :: l″)` (`structure_eq_negParObj`,
    `er_isCMor_of_structure`). The pairing is the arrow `h` with `∂ ∘ h = b ∘₂ (a ∘₁ δ_N)`
    (`Cotensor.unpack_pair`, `Cotensor.inj`), and the right side is the class of `P` (the induction
    hypothesis for `b`). On representatives, `∂ ∘ E` is the cut at the compound output `M` with the
    cotensor's wires, one per leaf (`dc_cotensor_equiv`), and the star `s` of `E` holds the cut rays
    of all the outputs `k` with `φ k = s`: `G` computes it (`er_repComp_cot_of`, through
    `er_repComp_gen_of`, the analogue of `dc_repComp_of`), again `⊎ₛ [er_qRays f 0 1 2 s]`. So
    `∂ ∘ [E] = [P] = ∂ ∘ ⟨a, b⟩`, and `[E] = ⟨a, b⟩ = famK3F f`.
  - The data of the cut: the cut ray of the output leaf `q` is in the star `φ q` (`er_a`), at the
    position of `q` among the outputs that the star holds, plus one (`er_c`); those positions are
    exactly the star's positions past the input ray, so the star keeps its input ray alone
    (`er_kept`), and the held leaves are its outputs in increasing order (`er_genHeld`).
- **The corollary** (`explicitRepCMor_of`): `(famK3F f).2`, transported along the class equation.

The generic helpers carry the prefix `er_`, against clashes with the other files of the namespace.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

/-! ## One output -/

/-- **For one output, `explicitRays` is `dc_rays`**: `List.finRange 1` is `[0]`, and the star of `s`
holds the output exactly when `φ 0 = s`. -/
theorem explicitRaysOneOutput : ExplicitRaysOneOutputStatement := by
  intro i l j f s
  unfold explicitRays dc_rays
  have h1 : List.finRange ([j] : List Nat).length = [⟨0, Nat.zero_lt_one⟩] := rfl
  rw [h1, List.filter_cons, List.filter_nil]
  by_cases h : (f.φ ⟨0, Nat.zero_lt_one⟩).val = s.val
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left h.symm]
    rfl
  · rw [ite_eq_right (fun e => h (of_decide_eq_true e)), ite_eq_right (fun e => h e.symm)]
    rfl

/-! ## The rays, at any roots -/

section Rays

variable {i : Nat} {l : List Nat} {j : Nat} {l' : List Nat}

/-- **The outputs that the star of the input leaf `s` holds**: the `k` with `φ k = s`, in increasing
order. -/
def er_held (f : FamHom (i :: l) (j :: l')) (s : Fin (parList (i :: l)).leafRoutes.length) :
    List (Fin (j :: l').length) :=
  (List.finRange (j :: l').length).filter fun k => decide ((f.φ k).val = s.val)

/-- **The output ray of `k` at the root `r`**: `−r(π′_k)(t_k)`. -/
def er_out (f : FamHom (i :: l) (j :: l')) (r : Nat) (k : Fin (j :: l').length) :
    Term signature :=
  siteRay false
    (.address (r, (parList (j :: l')).leafRoutes[Fin.cast (dc_leafRoutes_length j l').symm k]))
    (f.t k)

/-- **`explicitRays` at the roots `r₀, r₁`**: `+r₀(π_s)(x)`, then the output rays at `r₁`. -/
def er_rays (f : FamHom (i :: l) (j :: l')) (r₀ r₁ : Nat)
    (s : Fin (parList (i :: l)).leafRoutes.length) : List (Term signature) :=
  siteRay true (.address (r₀, (parList (i :: l)).leafRoutes[s])) X ::
    (er_held f s).map (er_out f r₁)

/-- **At the roots `0, 1` it is `explicitRays`**, by definition. -/
theorem er_rays_zero_one (f : FamHom (i :: l) (j :: l')) : er_rays f 0 1 = explicitRays f := rfl

/-- **Naming moves its roots by the table.** -/
theorem er_rays_reloc {L : List Nat} {hL : L.Nodup} (f : FamHom (i :: l) (j :: l'))
    (r₀ r₁ : Nat) (s : Fin (parList (i :: l)).leafRoutes.length) :
    (er_rays f r₀ r₁ s).map (tableReloc L hL).ray =
      er_rays f (tableIndex L r₀) (tableIndex L r₁) s := by
  simp only [er_rays, er_out, List.map_cons, List.map_map, Function.comp_def, dc_tableReloc_ray]
  rfl

/-- **The variables of its rays**: `x` alone, every `t_k` being unary. -/
theorem er_rays_varBound (f : FamHom (i :: l) (j :: l')) (r₀ r₁ : Nat) :
    ∀ s, ∀ r ∈ er_rays f r₀ r₁ s, ∀ y, r.HasVar y → y < 1 := by
  intro s r hr y hy
  simp only [er_rays, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨k, -, rfl⟩
  · have : 0 = y := hasVar_of_siteRay hy
    omega
  · have := (f.typed k).isUnary.2 y (hasVar_of_siteRay hy)
    omega

/-- **An output ray is kept by a cut's substitution** `cutSubst x N`: its payload is unary. -/
theorem er_subst_out (f : FamHom (i :: l) (j :: l')) (r N : Nat) (k : Fin (j :: l').length) :
    Term.subst (cutSubst X N) (er_out f r k) = er_out f r k := by
  unfold er_out
  rw [dc_subst_siteRay, k3_subst_cutSubst_X_of_unary (f.typed k).isUnary.2]

/-- **`f` on the outputs after the first**, `k ↦ (φ (k + 1), t (k + 1))`. -/
def er_tail {j' : Nat} {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l'')) :
    FamHom (i :: l) (j' :: l'') :=
  ⟨fun k => f.φ k.succ, fun k => f.t k.succ, fun k => f.typed k.succ⟩

/-- **The output ray of `k` over `X_j^⊥, D`**: `−r₁(t_0)` for the first output, and
`−r₂(π″_{k−1})(t_k)` for the others, `π″_{k−1}` being `π′_k` without its first branch. -/
def er_qOut (f : FamHom (i :: l) (j :: l')) (r₁ r₂ : Nat) (k : Fin (j :: l').length) :
    Term signature :=
  if k.val = 0 then siteRay false (.address (r₁, [])) (f.t k)
  else siteRay false (.address (r₂,
    ((parList (j :: l')).leafRoutes[Fin.cast (dc_leafRoutes_length j l').symm k]).tail)) (f.t k)

/-- **The unpacked pairing, star by star**: `+r₀(π_s)(x)`, then the output rays of `er_qOut`. -/
def er_qRays (f : FamHom (i :: l) (j :: l')) (r₀ r₁ r₂ : Nat)
    (s : Fin (parList (i :: l)).leafRoutes.length) : List (Term signature) :=
  siteRay true (.address (r₀, (parList (i :: l)).leafRoutes[s])) X ::
    (er_held f s).map (er_qOut f r₁ r₂)

/-- **The held outputs, the first apart**: `0` if `φ 0 = s`, then the held outputs of `f_tail`,
each moved up by one. -/
theorem er_held_cons {j' : Nat} {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l''))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    er_held f s = if (f.φ ⟨0, Nat.zero_lt_succ _⟩).val = s.val then
        ⟨0, Nat.zero_lt_succ _⟩ :: (er_held (er_tail f) s).map Fin.succ
      else (er_held (er_tail f) s).map Fin.succ := by
  have hfr : List.finRange (j :: j' :: l'').length =
      (⟨0, Nat.zero_lt_succ _⟩ : Fin (j :: j' :: l'').length) ::
        (List.finRange (j' :: l'').length).map Fin.succ := List.finRange_succ
  unfold er_held
  rw [hfr, List.filter_cons, List.filter_map]
  by_cases h : (f.φ ⟨0, Nat.zero_lt_succ _⟩).val = s.val
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun e => h (of_decide_eq_true e)), ite_eq_right h]
    rfl

/-- **The leaf routes of `parList (j :: j′ :: l″)` past the first**: `r :: π″`. -/
theorem er_route_succ_nat {j' : Nat} {l'' : List Nat} (n : Nat)
    (h : n + 1 < (parList (j :: j' :: l'')).leafRoutes.length)
    (h' : n < (parList (j' :: l'')).leafRoutes.length) :
    (parList (j :: j' :: l'')).leafRoutes[n + 1] =
      .right :: (parList (j' :: l'')).leafRoutes[n] := by
  simp only [dc_leafRoutes_cons, List.getElem_cons_succ, List.getElem_map]

/-- **The same, read through the casts of the indices.** -/
theorem er_route_succ {j' : Nat} {l'' : List Nat} (k : Fin (j' :: l'').length) :
    (parList (j :: j' :: l'')).leafRoutes[Fin.cast (dc_leafRoutes_length j (j' :: l'')).symm
        k.succ] =
      .right ::
        (parList (j' :: l'')).leafRoutes[Fin.cast (dc_leafRoutes_length j' l'').symm k] := by
  simp only [Fin.getElem_fin, Fin.val_cast, Fin.val_succ]
  exact er_route_succ_nat _ _ _

/-- **And the first**: `[l]`. -/
theorem er_route_zero {j' : Nat} {l'' : List Nat} (k : Fin (j :: j' :: l'').length)
    (hk : k.val = 0) :
    (parList (j :: j' :: l'')).leafRoutes[Fin.cast (dc_leafRoutes_length j (j' :: l'')).symm k] =
      [.left] := by
  obtain ⟨k, hk'⟩ := k
  simp only at hk
  subst hk
  rfl

/-- **`er_qOut` past the first output is the output ray of `f_tail`.** -/
theorem er_qOut_succ {j' : Nat} {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l''))
    (r₁ r₂ : Nat) (k : Fin (j' :: l'').length) :
    er_qOut f r₁ r₂ k.succ = er_out (er_tail f) r₂ k := by
  unfold er_qOut er_out
  rw [ite_eq_right (show ¬ (k.succ.val = 0) from Nat.succ_ne_zero k.val), er_route_succ]
  rfl

/-- **The relocation of the unpacked pairing is `explicitRays`**: a relocation that keeps the root
`0` and moves the roots `1` and `2` to `(1, [l])` and `(1, [r])` sends `−1(t_0)` to `−1([l])(t_0)`
and `−2(π″)(t)` to `−1(r :: π″)(t)`. -/
theorem er_qRays_reloc {j' : Nat} {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l''))
    {ρ : SiteRelocation} (h₀ : ρ.MovesBelow (0, []) (0, []))
    (h₁ : ρ.MovesBelow (1, []) (1, [.left])) (h₂ : ρ.MovesBelow (2, []) (1, [.right]))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    (er_qRays f 0 1 2 s).map ρ.ray = explicitRays f s := by
  rw [← er_rays_zero_one]
  unfold er_qRays er_rays
  rw [List.map_cons, List.map_map]
  congr 1
  · rw [relocate_siteRay]
    exact congrArg (fun ℓ => siteRay true ℓ X) (h₀ _)
  · refine List.map_congr_left fun k _ => ?_
    show ρ.ray (er_qOut f 1 2 k) = er_out f 1 k
    by_cases hk : k.val = 0
    · unfold er_qOut er_out
      rw [ite_eq_left hk, relocate_siteRay, er_route_zero k hk]
      exact congrArg (fun ℓ => siteRay false ℓ (f.t k)) (h₁ [])
    · obtain ⟨k', rfl⟩ : ∃ k' : Fin (j' :: l'').length, k = k'.succ :=
        ⟨⟨k.val - 1, by have := k.isLt; simp at this ⊢; omega⟩, Fin.ext (by simp; omega)⟩
      rw [er_qOut_succ]
      unfold er_out
      rw [relocate_siteRay, er_route_succ]
      exact congrArg (fun ℓ => siteRay false ℓ _) (h₂ _)

end Rays

/-! ## Admissibility, unconditionally -/

section Admissible

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **From the unpacked pairing to `E`**: if `⊎ₛ [er_qRays f 0 1 2 s]` is an admissible arrow over
`N^⊥, X_j^⊥, D` at the roots, then `E` is one over `N^⊥, M`. A relocation that moves `X_j^⊥` and
`D` to the children of the root `1` sends the one to the other (`er_qRays_reloc`), and the par rule
reads the children as `M` (main's `isAdmissibleArrow_par_iff`). -/
theorem er_admissible_of_qRays {i : Nat} {l : List Nat} {j j' : Nat} {l'' : List Nat}
    (f : FamHom (i :: l) (j :: j' :: l''))
    (hP : IsAdmissibleArrow
      (rootPlacement [(parList (i :: l)).dual, .negAtom j, parList (j' :: l'')] 0)
      (starsOf (er_qRays f 0 1 2))) :
    IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, parList (j :: j' :: l'')] 0)
      (starsOf (explicitRays f)) := by
  have hP' : IsAdmissibleArrow
      [(Formula.negAtom j, ((1, []) : SequentVertex)),
        (parList (j' :: l''), ((2, []) : SequentVertex)),
        ((parList (i :: l)).dual, ((0, []) : SequentVertex))] (starsOf (er_qRays f 0 1 2)) :=
    hP.perm (List.perm_append_comm
      (l₁ := [((parList (i :: l)).dual, ((0, []) : SequentVertex))])
      (l₂ := [(Formula.negAtom j, ((1, []) : SequentVertex)),
        (parList (j' :: l''), ((2, []) : SequentVertex))]))
  have hΘ' : PlacedApart [(Formula.negAtom j, child ((1, []) : SequentVertex) .left),
      (parList (j' :: l''), child ((1, []) : SequentVertex) .right),
      ((parList (i :: l)).dual, ((0, []) : SequentVertex))] :=
    PlacedApart.children (C := parList (j :: j' :: l''))
      (rootsAt_apart (l := [(parList (j :: j' :: l''), 1), ((parList (i :: l)).dual, 0)])
        (by simp))
  obtain ⟨ρ, hρ, -⟩ := exists_movesPlacement
    (Θ := [(Formula.negAtom j, ((1, []) : SequentVertex)),
      (parList (j' :: l''), ((2, []) : SequentVertex)),
      ((parList (i :: l)).dual, ((0, []) : SequentVertex))])
    (Θ' := [(Formula.negAtom j, child ((1, []) : SequentVertex) .left),
      (parList (j' :: l''), child ((1, []) : SequentVertex) .right),
      ((parList (i :: l)).dual, ((0, []) : SequentVertex))]) rfl hP'.arrow.apart hΘ' []
    (fun _ _ _ hc => absurd hc List.not_mem_nil)
  have hR := hP'.relocate hρ
  rw [dc_relocate_starsOf] at hR
  have e : (fun s => (er_qRays f 0 1 2 s).map ρ.ray) = explicitRays f :=
    funext (er_qRays_reloc f hρ.tail.tail.head hρ.head hρ.tail.head)
  rw [e] at hR
  exact ((isAdmissibleArrow_par_iff hMGU).mp hR).perm (List.Perm.swap _ _ [])

/-- **`E_{f_tail} ∘₂ I`, on representatives**, `I = Q_{φ 0, t 0} ∘₁ δ_N` the inner composite: the
cut at `N`, index `3`, `I` at `0, 3, 1` and `E_{f_tail}` at `4, 2`. Each star `s` of `I` holds one
cut ray, `−3(π_s)(x)`, fused with the star `s` of `E_{f_tail}`; the result is the unpacked pairing.
As `dc_repComp_outer_of`, with `E_{f_tail}` in place of `Q`. -/
theorem er_repComp_outer_of (T₂ : MultiCutStatement hMGU) {i : Nat} {l : List Nat}
    {j j' : Nat} {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l''))
    (hT : IsAdmissibleArrow
      (rootPlacement ([] ++ (parList (i :: l)).dual :: [parList (j' :: l'')]) 0)
      (starsOf (explicitRays (er_tail f))))
    (hI : IsAdmissibleArrow
      (rootPlacement ([(parList (i :: l)).dual] ++ parList (i :: l) :: [Formula.negAtom j]) 0)
      (starsOf (dc_innerRays (parList (i :: l)) 0 1 2 (f.φ ⟨0, Nat.zero_lt_succ _⟩).val
        (f.t ⟨0, Nat.zero_lt_succ _⟩)))) :
    PlainSiteEquivalent
      (repComp hMGU (parList (i :: l)) [] [parList (j' :: l'')] [(parList (i :: l)).dual]
        [.negAtom j] (starsOf (explicitRays (er_tail f)))
        (starsOf (dc_innerRays (parList (i :: l)) 0 1 2 (f.φ ⟨0, Nat.zero_lt_succ _⟩).val
          (f.t ⟨0, Nat.zero_lt_succ _⟩))))
      (starsOf (er_qRays f 0 1 2)) := by
  have hN := isNegPar_parList (i :: l)
  have hu₀ : ∀ x, (f.t ⟨0, Nat.zero_lt_succ _⟩).HasVar x → x = 0 :=
    (f.typed ⟨0, Nat.zero_lt_succ _⟩).isUnary.2
  have ef := dc_named_starsOf (Q := leftNames (parList (i :: l)) [] [parList (j' :: l'')]
      [(parList (i :: l)).dual] [.negAtom j]) rfl (l := [0, 3, 1]) (hl := by decide)
      (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl)
        (.cons _ (tableReloc_movesBelow rfl) .nil))) hI (PlainSiteEquivalent.refl _)
  simp only [dc_innerRays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (dc_innerRays (parList (i :: l)) 0 3 1
    (f.φ ⟨0, Nat.zero_lt_succ _⟩).val (f.t ⟨0, Nat.zero_lt_succ _⟩))) at ef
  have eg := dc_named_starsOf (Q := rightNames (parList (i :: l)) [] [parList (j' :: l'')]
      [(parList (i :: l)).dual] [.negAtom j]) rfl (l := [4, 2]) (hl := by decide)
      (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl) .nil)) hT
      (xs := er_rays (er_tail f) 0 1) (PlainSiteEquivalent.refl _)
  simp only [er_rays_reloc] at eg
  change PlainSiteEquivalent _ (starsOf (er_rays (er_tail f) 4 2)) at eg
  have h := dc_repComp_of hMGU T₂ hN hI hT ef eg id some (fun s q' => by simp [eq_comm])
    (fun _ => 1) (fun _ => 0) (fun _ => by unfold dc_innerRays; split <;> simp)
    (fun _ => by simp [er_rays]) (fun _ => X)
    (fun q' => by unfold dc_innerRays; split <;> simp [cutIdx])
    (fun q' => by simp [er_rays, cutIdx]) (N := 1)
    (fun s r hr y hy => by
      unfold dc_innerRays at hr
      split at hr <;>
        simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hr
      · rcases hr with rfl | rfl | rfl
        · have : 0 = y := hasVar_of_siteRay hy
          omega
        · have : 0 = y := hasVar_of_siteRay hy
          omega
        · have := hu₀ y (hasVar_of_siteRay hy)
          omega
      · rcases hr with rfl | rfl
        · have : 0 = y := hasVar_of_siteRay hy
          omega
        · have : 0 = y := hasVar_of_siteRay hy
          omega)
  refine h.trans (dc_plainSite_of_eq (congrArg starsOf (funext fun s => ?_)))
  have hmap : ((er_held (er_tail f) s).map (er_out (er_tail f) 2)).map
      (Term.subst (cutSubst X 1)) =
      ((er_held (er_tail f) s).map Fin.succ).map (er_qOut f 1 2) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun k _ =>
      (er_subst_out (er_tail f) 2 1 k).trans (er_qOut_succ f 1 2 k).symm
  unfold fusedRays
  show (dc_innerRays (parList (i :: l)) 0 3 1 (f.φ ⟨0, Nat.zero_lt_succ _⟩).val
      (f.t ⟨0, Nat.zero_lt_succ _⟩) s).eraseIdx 1 ++
      ((er_rays (er_tail f) 4 2 s).eraseIdx 0).map (Term.subst (cutSubst X 1)) =
    er_qRays f 0 1 2 s
  unfold er_qRays
  rw [er_held_cons f s]
  simp only [dc_innerRays, er_rays, List.cons_append, List.nil_append, List.eraseIdx_cons_succ,
    List.eraseIdx_cons_zero]
  rw [hmap]
  by_cases h0 : (f.φ ⟨0, Nat.zero_lt_succ _⟩).val = s.val
  · rw [ite_eq_left h0.symm, ite_eq_left h0]
    rfl
  · rw [ite_eq_right (fun e => h0 e.symm), ite_eq_right h0]
    rfl

include hMGU in
/-- **The explicit representative is an admissible arrow**, unconditionally: `⊎ₛ [explicitRays f s]`
over `(parList (i :: l))^⊥, parList (j :: l′)` at the roots. By induction on the outputs: for one
output it is `Q_{φ 0, t 0}` (`decompF_eq_cls_of`); for more, the unpacked pairing
`E_{f_tail} ∘₂ (Q_{φ 0, t 0} ∘₁ δ_N)` is admissible (`repComp_mem`), is `⊎ₛ [er_qRays f 0 1 2 s]`
(`dc_repComp_inner_of`, `er_repComp_outer_of`), and gives `E` by a relocation and the par rule
(`er_admissible_of_qRays`). Only the multi-link composite `wiredCut_multi` is used. -/
theorem explicitRays_isAdmissibleArrow (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat)
    (f : FamHom (i :: l) (j :: l')) :
    IsAdmissibleArrow (rootPlacement [(parList (i :: l)).dual, parList (j :: l')] 0)
      (starsOf (explicitRays f)) := by
  induction l' generalizing j with
  | nil =>
    obtain ⟨h, -⟩ := decompF_eq_cls_of hMGU (wiredCut_multi hMGU) i l j
      ⟨f.φ ⟨0, Nat.zero_lt_one⟩, ⟨f.t ⟨0, Nat.zero_lt_one⟩, f.typed ⟨0, Nat.zero_lt_one⟩⟩⟩
    have e : explicitRays f = dc_rays (parList (i :: l)) 0 1 (f.φ ⟨0, Nat.zero_lt_one⟩).val
        (f.t ⟨0, Nat.zero_lt_one⟩) := funext (explicitRaysOneOutput i l j f)
    rw [e]
    exact h
  | cons j' l'' ih =>
    have K := isAdmissibleArrow_closed hMGU
    have T₂ : MultiCutStatement hMGU := wiredCut_multi hMGU
    have hN := isNegPar_parList (i :: l)
    obtain ⟨hQ, -⟩ := decompF_eq_cls_of hMGU T₂ i l j
      ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩, ⟨f.t ⟨0, Nat.zero_lt_succ _⟩,
        f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩
    have hδ : IsAdmissibleArrow
        (rootPlacement ([(parList (i :: l)).dual] ++ parList (i :: l) :: [parList (i :: l)]) 0)
        (TranscendentalSyntax.MLL.ProbeR00.copyArrow (parList (i :: l))) :=
      (TranscendentalSyntax.MLL.ProbeR00.d4_forward hMGU _ (isNegPar_iff_L1.mp hN)).1
    have eI := dc_repComp_inner_of hMGU T₂ hN (γ := j) hQ
    rw [k3_subst_cutSubst_X_of_unary (f.typed ⟨0, Nat.zero_lt_succ _⟩).isUnary.2] at eI
    have hI := (IsAdmissibleArrow.congr eI).mp (repComp_mem hMGU K (A := parList (i :: l))
      (Ψ₁ := []) (Ψ₂ := [.negAtom j]) (Δ₁ := [(parList (i :: l)).dual])
      (Δ₂ := [parList (i :: l)]) hQ hδ)
    have hT := ih j' (er_tail f)
    have eP := er_repComp_outer_of hMGU T₂ f hT hI
    have hP := (IsAdmissibleArrow.congr eP).mp (repComp_mem hMGU K (A := parList (i :: l))
      (Ψ₁ := []) (Ψ₂ := [parList (j' :: l'')]) (Δ₁ := [(parList (i :: l)).dual])
      (Δ₂ := [.negAtom j]) hT hI)
    exact er_admissible_of_qRays hMGU f hP

end Admissible

/-! ## The cut at the compound output: the leaves and their stars -/

section Leaves

variable {i : Nat} {l : List Nat} {j : Nat} {l' : List Nat}

/-- **The star of `E` that holds the cut ray of the output leaf `q`**: that of the input `φ q`. -/
def er_a (f : FamHom (i :: l) (j :: l')) (q : Fin (parList (j :: l')).leafRoutes.length) :
    Fin (parList (i :: l)).leafRoutes.length :=
  Fin.cast (dc_leafRoutes_length i l).symm (f.φ (Fin.cast (dc_leafRoutes_length j l') q))

/-- **The position of that cut ray in its star**: one past the position of `q` among the held
outputs, the input ray being first. -/
def er_c (f : FamHom (i :: l) (j :: l')) (q : Fin (parList (j :: l')).leafRoutes.length) : Nat :=
  (er_held f (er_a f q)).idxOf (Fin.cast (dc_leafRoutes_length j l') q) + 1

theorem er_mem_held (f : FamHom (i :: l) (j :: l'))
    (q : Fin (parList (j :: l')).leafRoutes.length) :
    Fin.cast (dc_leafRoutes_length j l') q ∈ er_held f (er_a f q) := by
  unfold er_held er_a
  rw [List.mem_filter]
  exact ⟨List.mem_finRange _, decide_eq_true rfl⟩

theorem er_nodup_held (f : FamHom (i :: l) (j :: l'))
    (s : Fin (parList (i :: l)).leafRoutes.length) : (er_held f s).Nodup :=
  (List.nodup_finRange _).sublist List.filter_sublist

theorem er_c_lt (f : FamHom (i :: l) (j :: l')) (q : Fin (parList (j :: l')).leafRoutes.length) :
    er_c f q < (er_rays f 0 3 (er_a f q)).length := by
  have := List.idxOf_lt_length_of_mem (er_mem_held f q)
  simp only [er_c, er_rays, List.length_cons, List.length_map]
  omega

/-- **The cut ray of `q` is there**: `−3(π′_q)(t_q)`. -/
theorem er_hu (f : FamHom (i :: l) (j :: l')) (q : Fin (parList (j :: l')).leafRoutes.length) :
    (er_rays f 0 3 (er_a f q))[er_c f q]'(er_c_lt f q) =
      siteRay false (.address (3, (parList (j :: l')).leafRoutes[q]))
        (f.t (Fin.cast (dc_leafRoutes_length j l') q)) := by
  have hlt := List.idxOf_lt_length_of_mem (er_mem_held f q)
  simp only [er_rays, er_c, List.getElem_cons_succ, List.getElem_map, List.getElem_idxOf hlt]
  rfl

/-- **A star of `E` keeps its input ray alone**: every position past the first is that of a cut
ray, one past the position of a held output. -/
theorem er_kept (f : FamHom (i :: l) (j :: l')) (s : Fin (parList (i :: l)).leafRoutes.length) :
    genKeptRays (er_rays f 0 3) (er_a f) (er_c f) s =
      [siteRay true (.address (0, (parList (i :: l)).leafRoutes[s])) X] := by
  unfold genKeptRays er_rays
  rw [List.zipIdx_cons, List.filter_cons]
  have h0 : decide (∀ q, er_a f q = s →
      (siteRay true (.address (0, (parList (i :: l)).leafRoutes[s])) X, 0).2 ≠ er_c f q) =
        true :=
    decide_eq_true fun q _ => by unfold er_c; omega
  rw [ite_eq_left h0, List.map_cons]
  congr 1
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  rintro ⟨r, p⟩ hrp hdec
  have hall := of_decide_eq_true hdec
  obtain ⟨h1, h2, -⟩ := List.mem_zipIdx hrp
  simp only [List.length_map] at h2
  have hp : p - 1 < (er_held f s).length := by omega
  obtain ⟨q, hq⟩ : ∃ q : Fin (parList (j :: l')).leafRoutes.length,
      Fin.cast (dc_leafRoutes_length j l') q = (er_held f s)[p - 1] :=
    ⟨Fin.cast (dc_leafRoutes_length j l').symm _, rfl⟩
  have hk := List.getElem_mem hp
  rw [← hq] at hk
  have haq : er_a f q = s := Fin.ext (of_decide_eq_true (List.mem_filter.mp hk).2)
  refine hall q haq ?_
  show p = (er_held f (er_a f q)).idxOf (Fin.cast (dc_leafRoutes_length j l') q) + 1
  rw [haq, hq, (er_nodup_held f s).idxOf_getElem (p - 1) hp]
  omega

theorem er_finRange_cast {n n' : Nat} (h : n = n') :
    (List.finRange n).map (Fin.cast h) = List.finRange n' := by
  apply List.ext_getElem (by simp [h])
  intro m h₁ h₂
  simp

/-- **The leaves that a star of `E` holds are its outputs**, in increasing order. -/
theorem er_genHeld (f : FamHom (i :: l) (j :: l'))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    (genHeldLeaves (er_a f) s).map (Fin.cast (dc_leafRoutes_length j l')) = er_held f s := by
  unfold genHeldLeaves er_held
  rw [← er_finRange_cast (dc_leafRoutes_length j l'), List.filter_map]
  congr 1

/-- **The fused stars of `∂ ∘ E` are those of the unpacked pairing**: the input ray, then for each
held output `k` the wire of `π′_k` off its cut ray, `−1(x)` for `k = 0` and `−2(π″_{k−1})(x)` for
the others, under the substitution that sends `x` to `t_k`. -/
theorem er_genFused_eq {j' : Nat} {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l''))
    (s : Fin (parList (i :: l)).leafRoutes.length) :
    genFusedRays (er_rays f 0 3) (dc_cotRays (parList (j :: j' :: l'')) 4 1 2) (er_a f) (er_c f)
      (fun _ => 0) (fun q => f.t (Fin.cast (dc_leafRoutes_length j (j' :: l'')) q)) 1 1 s =
      er_qRays f 0 1 2 s := by
  have hF : ∀ (q : Fin (parList (j :: j' :: l'')).leafRoutes.length) (n : Nat),
      ((dc_cotRays (parList (j :: j' :: l'')) 4 1 2 q).eraseIdx 0).map
        (Term.subst (cutSubst (f.t (Fin.cast (dc_leafRoutes_length j (j' :: l'')) q)) n)) =
      [er_qOut f 1 2 (Fin.cast (dc_leafRoutes_length j (j' :: l'')) q)] := by
    intro q n
    unfold dc_cotRays er_qOut
    by_cases hq : q.val = 0
    · rw [ite_eq_left hq,
        ite_eq_left (show (Fin.cast (dc_leafRoutes_length j (j' :: l'')) q).val = 0 from hq)]
      rfl
    · rw [ite_eq_right hq,
        ite_eq_right (show ¬ (Fin.cast (dc_leafRoutes_length j (j' :: l'')) q).val = 0 from hq)]
      rfl
  unfold genFusedRays er_qRays
  simp only [hF]
  rw [er_kept f s, ← List.map_eq_flatMap, ← er_genHeld f s, List.map_map]
  rfl

end Leaves

/-! ## The class, given the multi-link composite with several cut rays per star -/

section Classes

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A composite through the multi-link composite with several cut rays per star**: the analogue
of `dc_repComp_of` for `GenMultiCutStatement`. `repComp` names the operands; named, they are `~ps`
to constellations of stars given by lists, members of the two sides of the cut, and `G` computes
their wired cut. Only the cut rays are asked for: the free rays come from the members'
admissibility (`dc_free_X`, `dc_free_Y`). -/
theorem er_repComp_gen_of (G : GenMultiCutStatement hMGU) {A : Formula} (hA : IsNegPar A)
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {f g : RawConstellation signature}
    (hf : IsAdmissibleArrow (rootPlacement (Δ₁ ++ A :: Δ₂) 0) f)
    (hg : IsAdmissibleArrow (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0) g)
    {m : Nat} {xs : Fin m → List (Term signature)}
    {ys : Fin A.leafRoutes.length → List (Term signature)}
    (ef : PlainSiteEquivalent (named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) f) (starsOf xs))
    (eg : PlainSiteEquivalent (named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) g) (starsOf ys))
    (a : Fin A.leafRoutes.length → Fin m)
    (c d : Fin A.leafRoutes.length → Nat) (hc : ∀ q, c q < (xs (a q)).length)
    (hd : ∀ q, d q < (ys q).length) (u : Fin A.leafRoutes.length → Term signature)
    (hu : ∀ q, (xs (a q))[c q]'(hc q) =
      siteRay false (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, A.leafRoutes[q])) (u q))
    (hv : ∀ q, (ys q)[d q]'(hd q) =
      siteRay true (.address (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, A.leafRoutes[q])) X)
    {N : Nat} (hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
    {K : Nat} (hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K) :
    PlainSiteEquivalent (repComp hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f)
      (starsOf (genFusedRays xs ys a c d u N K)) := by
  have Kc := isAdmissibleArrow_closed hMGU
  have hF := Kc.perm (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU Kc hf (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hG := Kc.perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (ClosedClass.named_over hMGU Kc hg (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hX := (IsAdmissibleArrow.congr ef).mp hF
  have hY := (IsAdmissibleArrow.congr eg).mp hG
  have hap := repComp_apart A Ψ₁ Ψ₂ Δ₁ Δ₂
  have e := G hA hap xs ys hX.arrow.mem hY.arrow.mem a c d hc hd u hu hv
    (dc_free_X hap hX a c hc u hu) (dc_free_Y hap hY d hd hv) hN hK
  rw [repComp_eq]
  exact (PlainSiteEquivalent.wiredCut hMGU ef eg).trans (PlainSiteEquivalent.of_equivalent e)

/-- **`∂ ∘ E`, on representatives**: the cut at the compound output `M`, index `3`, `E` at `0, 3`
and the cotensor's arrow at `4, 1, 2`, one wire per leaf of `M` (`dc_cotensor_equiv`). The star `s`
of `E` holds the cut rays of all the outputs `k` with `φ k = s`, so `G` computes the cut; the result
is the unpacked pairing (`er_genFused_eq`). -/
theorem er_repComp_cot_of (G : GenMultiCutStatement hMGU) {i : Nat} {l : List Nat} {j j' : Nat}
    {l'' : List Nat} (f : FamHom (i :: l) (j :: j' :: l''))
    (hE : IsAdmissibleArrow
      (rootPlacement ([(parList (i :: l)).dual] ++ parList (j :: j' :: l'') :: []) 0)
      (starsOf (explicitRays f))) :
    PlainSiteEquivalent
      (repComp hMGU (parList (j :: j' :: l'')) [] [.negAtom j, parList (j' :: l'')]
        [(parList (i :: l)).dual] []
        (tensorArrow (Formula.negAtom j).dual (parList (j' :: l'')).dual (1, []) (2, []) (0, []))
        (starsOf (explicitRays f)))
      (starsOf (er_qRays f 0 1 2)) := by
  have hM := isNegPar_parList (j :: j' :: l'')
  have hg : IsAdmissibleArrow (rootPlacement ([] ++ (parList (j :: j' :: l'')).dual ::
      [.negAtom j, parList (j' :: l'')]) 0)
      (tensorArrow (Formula.negAtom j).dual (parList (j' :: l'')).dual (1, []) (2, []) (0, [])) :=
    (rootCotensor_isCotensor hMGU _ _).over
  have ef := dc_named_starsOf (Q := leftNames (parList (j :: j' :: l''))
      [] [.negAtom j, parList (j' :: l'')] [(parList (i :: l)).dual] []) rfl (l := [0, 3])
      (hl := by decide) (.cons _ (tableReloc_movesBelow rfl)
        (.cons _ (tableReloc_movesBelow rfl) .nil)) hE
      (xs := er_rays f 0 1) (PlainSiteEquivalent.refl _)
  simp only [er_rays_reloc] at ef
  change PlainSiteEquivalent _ (starsOf (er_rays f 0 3)) at ef
  have eg := dc_named_starsOf (Q := rightNames (parList (j :: j' :: l''))
      [] [.negAtom j, parList (j' :: l'')] [(parList (i :: l)).dual] []) rfl (l := [4, 1, 2])
      (hl := by decide) (.cons _ (tableReloc_movesBelow rfl) (.cons _ (tableReloc_movesBelow rfl)
        (.cons _ (tableReloc_movesBelow rfl) .nil))) hg
      (PlainSiteEquivalent.of_equivalent (dc_cotensor_equiv j j' l'' 1 2))
  simp only [dc_cotRays_reloc] at eg
  change PlainSiteEquivalent _ (starsOf (dc_cotRays (parList (j :: j' :: l'')) 4 1 2)) at eg
  have h := er_repComp_gen_of hMGU G hM hE hg ef eg (er_a f) (er_c f) (fun _ => 0)
    (er_c_lt f) (fun _ => by unfold dc_cotRays; split <;> simp)
    (fun q => f.t (Fin.cast (dc_leafRoutes_length j (j' :: l'')) q))
    (fun q => (er_hu f q).trans (by simp [cutIdx]))
    (fun q => by unfold dc_cotRays; split <;> simp [cutIdx]) (N := 1)
    (er_rays_varBound f 0 3) (K := 1)
    (fun q r hr y hy => by
      unfold dc_cotRays at hr
      split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;> exact dc_varBound_X y hy)
  exact h.trans (dc_plainSite_of_eq (congrArg starsOf (funext (er_genFused_eq f))))

/-- **`π₂ ∘ famK3F f = famK3F f_tail`**: on the `k`-th projection, `πₖ ∘ π₂ = π_{k+1}`. -/
theorem er_famTail_famK3F {i : Nat} {l : List Nat} {j j' : Nat} {l'' : List Nat}
    (f : FamHom (i :: l) (j :: j' :: l'')) :
    (famTail hMGU j j' l'').comp (famK3F hMGU i l j (j' :: l'') f) =
      famK3F hMGU i l j' l'' (er_tail f) := by
  symm
  refine (famK3F_eq_iff hMGU i l j' l'' (er_tail f) _).mpr fun k => ?_
  rw [CHom.comp_assoc]
  exact famProj_famK3F hMGU i l j (j' :: l'') f k.succ

/-- **A comonoid morphism stays one when the structure of its target is replaced by an equal
one.** -/
theorem er_isCMor_of_structure {α : Type} {S : StarPoly α} {Γ : CObj S} {c : α}
    {δ δ' : S.Hom [S.dual c, c, c]} {ε ε' : S.Hom [S.dual c]} {l₁ : IsComonoid S c δ ε}
    {l₂ : IsComonoid S c δ' ε'} {h : S.Hom [S.dual Γ.carrier, c]} (hδ : δ = δ') (hε : ε = ε')
    (H : IsCMor Γ ⟨c, δ, ε, l₁⟩ h) : IsCMor Γ ⟨c, δ', ε', l₂⟩ h := by
  subst hδ hε
  exact H

/-- **The class of the explicit representative is `famK3F f`**, given `G`. By induction on the
outputs. One output: `famK3F f = decompF (φ 0, t 0)`, the class of `Q_{φ 0, t 0}`. More: `famK3F f`
is Fox's pairing of `decompF (φ 0, t 0)` and `famK3F f_tail`, the arrow `h` with
`∂ ∘ h = b ∘₂ (a ∘₁ δ_N)`; on representatives both `∂ ∘ E` (`er_repComp_cot_of`, by `G`) and the
right side (`er_repComp_outer_of`, the induction hypothesis) are the unpacked pairing, and `∂ ∘ −`
is injective (`Cotensor.inj`). -/
theorem er_cls_of (G : GenMultiCutStatement hMGU) (i : Nat) (l : List Nat) (j : Nat)
    (l' : List Nat) (f : FamHom (i :: l) (j :: l')) :
    (famK3F hMGU i l j l' f).1 =
      (isAdmissibleArrow_closed hMGU).laws.cls
        (explicitRays_isAdmissibleArrow hMGU i l j l' f) := by
  have K := isAdmissibleArrow_closed hMGU
  have T₂ : MultiCutStatement hMGU := wiredCut_multi hMGU
  induction l' generalizing j with
  | nil =>
    obtain ⟨hQ, eQ⟩ := decompF_eq_cls_of hMGU T₂ i l j
      ⟨f.φ ⟨0, Nat.zero_lt_one⟩, ⟨f.t ⟨0, Nat.zero_lt_one⟩, f.typed ⟨0, Nat.zero_lt_one⟩⟩⟩
    have e₁ : famK3F hMGU i l j [] f = decompF hMGU i l j
        ⟨f.φ ⟨0, Nat.zero_lt_one⟩, ⟨f.t ⟨0, Nat.zero_lt_one⟩, f.typed ⟨0, Nat.zero_lt_one⟩⟩⟩ := by
      refine (famK3F_eq_iff hMGU i l j [] f _).mpr fun k => ?_
      obtain ⟨k, hk⟩ := k
      obtain rfl : k = 0 := by simp at hk; omega
      exact CHom.id_comp _
    rw [e₁, eQ]
    exact K.laws.cls_eq _ _ (dc_plainSite_of_eq (congrArg starsOf
      (funext fun s => (explicitRaysOneOutput i l j f s).symm)))
  | cons j' l'' ih =>
    have hN := isNegPar_parList (i :: l)
    have hE := explicitRays_isAdmissibleArrow hMGU i l j (j' :: l'') f
    have hT := explicitRays_isAdmissibleArrow hMGU i l j' l'' (er_tail f)
    have eT := ih j' (er_tail f)
    obtain ⟨hQ, eQ⟩ := decompF_eq_cls_of hMGU T₂ i l j
      ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩, ⟨f.t ⟨0, Nat.zero_lt_succ _⟩,
        f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩
    have hδ : IsAdmissibleArrow
        (rootPlacement ([(parList (i :: l)).dual] ++ parList (i :: l) :: [parList (i :: l)]) 0)
        (TranscendentalSyntax.MLL.ProbeR00.copyArrow (parList (i :: l))) :=
      (TranscendentalSyntax.MLL.ProbeR00.d4_forward hMGU _ (isNegPar_iff_L1.mp hN)).1
    -- the unpacked pairing, on representatives
    have eI := dc_repComp_inner_of hMGU T₂ hN (γ := j) hQ
    rw [k3_subst_cutSubst_X_of_unary (f.typed ⟨0, Nat.zero_lt_succ _⟩).isUnary.2] at eI
    have hI := (IsAdmissibleArrow.congr eI).mp (repComp_mem hMGU K (A := parList (i :: l))
      (Ψ₁ := []) (Ψ₂ := [.negAtom j]) (Δ₁ := [(parList (i :: l)).dual])
      (Δ₂ := [parList (i :: l)]) hQ hδ)
    have eP := (repComp_plainSite_congr hMGU (A := parList (i :: l)) (Ψ₁ := [])
      (Ψ₂ := [parList (j' :: l'')]) (Δ₁ := [(parList (i :: l)).dual]) (Δ₂ := [.negAtom j])
      (PlainSiteEquivalent.refl _) eI).trans (er_repComp_outer_of hMGU T₂ f hT hI)
    -- `∂ ∘ E`, on representatives
    have hcot : IsAdmissibleArrow (rootPlacement ([] ++
        (Formula.par (.negAtom j) (parList (j' :: l''))).dual ::
          [.negAtom j, parList (j' :: l'')]) 0)
        (tensorArrow (Formula.negAtom j).dual (parList (j' :: l'')).dual (1, []) (2, []) (0, [])) :=
      (rootCotensor_isCotensor hMGU _ _).over
    have eC := er_repComp_cot_of hMGU G f hE
    -- `famK3F f` is the pairing of its two projections
    have ha := (decompF hMGU i l j ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩,
      ⟨f.t ⟨0, Nat.zero_lt_succ _⟩, f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩).2
    have hb := (famK3F hMGU i l j' l'' (er_tail f)).2
    have hfox := ((admCotensor hMGU).fox (literalObj hMGU j) (famObj hMGU (j' :: l''))).2.2
      (famObj hMGU (i :: l)) _ _ ha hb
    have e₁ : (famK3F hMGU i l j (j' :: l'') f).1 =
        (admCotensor hMGU).pair (famObj hMGU (i :: l))
          (decompF hMGU i l j ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩,
            ⟨f.t ⟨0, Nat.zero_lt_succ _⟩, f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩).1
          (famK3F hMGU i l j' l'' (er_tail f)).1 := by
      refine hfox.2.2.2 _ ?_ ?_ ?_
      · have hl := structure_eq_negParObj hMGU (isNegPar_parList (j :: j' :: l''))
          ((admCotensor hMGU).parObj (literalObj hMGU j) (famObj hMGU (j' :: l''))).laws
        exact er_isCMor_of_structure hl.1.symm hl.2.symm (famK3F hMGU i l j (j' :: l'') f).2
      · exact congrArg Subtype.val
          (famProj_famK3F hMGU i l j (j' :: l'') f ⟨0, Nat.zero_lt_succ _⟩)
      · exact congrArg Subtype.val (er_famTail_famK3F hMGU f)
    -- the class of `E` is that pairing, by the injectivity of `∂ ∘ −`
    have e₂ := (admCotensor hMGU).inj (literalObj hMGU j).carrier
      (famObj hMGU (j' :: l'')).carrier [(admStar hMGU).dual (famObj hMGU (i :: l)).carrier]
      (K.laws.cls hE)
      ((admCotensor hMGU).pair (famObj hMGU (i :: l))
        (decompF hMGU i l j ⟨f.φ ⟨0, Nat.zero_lt_succ _⟩,
          ⟨f.t ⟨0, Nat.zero_lt_succ _⟩, f.typed ⟨0, Nat.zero_lt_succ _⟩⟩⟩).1
        (famK3F hMGU i l j' l'' (er_tail f)).1) (by
          rw [Cotensor.unpack_pair]
          unfold Cotensor.pairRaw
          rw [eQ, eT]
          exact K.laws.cls_eq
            (repComp_mem hMGU K (A := Formula.par (.negAtom j) (parList (j' :: l''))) (Ψ₁ := [])
              (Ψ₂ := [.negAtom j, parList (j' :: l'')]) (Δ₁ := [(parList (i :: l)).dual])
              (Δ₂ := []) hcot hE)
            (repComp_mem hMGU K (A := parList (i :: l)) (Ψ₁ := []) (Ψ₂ := [parList (j' :: l'')])
              (Δ₁ := [(parList (i :: l)).dual]) (Δ₂ := [.negAtom j]) hT
              (repComp_mem hMGU K (A := parList (i :: l)) (Ψ₁ := []) (Ψ₂ := [.negAtom j])
                (Δ₁ := [(parList (i :: l)).dual]) (Δ₂ := [parList (i :: l)]) hQ hδ))
            (eC.trans eP.symm))
    rw [e₁]
    exact e₂.symm

/-- **The explicit representative of `famK3F f`**, given `G`: `⊎ₛ [explicitRays f s]` is an
admissible arrow (`explicitRays_isAdmissibleArrow`, unconditional) and its class is `famK3F f`
(`er_cls_of`). -/
theorem explicitRep_of (G : GenMultiCutStatement hMGU) : ExplicitRepStatement hMGU :=
  fun i l j l' f => ⟨explicitRays_isAdmissibleArrow hMGU i l j l' f, er_cls_of hMGU G i l j l' f⟩

/-- **The class of the explicit representative is a comonoid morphism**, given `G`: it is
`famK3F f`, which is one. -/
theorem explicitRepCMor_of (G : GenMultiCutStatement hMGU) : ExplicitRepCMorStatement hMGU :=
  fun i l j l' f => ⟨explicitRays_isAdmissibleArrow hMGU i l j l' f,
    k3_isCMor_of_eq (er_cls_of hMGU G i l j l' f) (famK3F hMGU i l j l' f).2⟩

end Classes

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
