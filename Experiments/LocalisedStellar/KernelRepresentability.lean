import Experiments.LocalisedStellar.NormalisationKernel
import Experiments.LocalisedStellar.ArrowTensor

/-!
# The localised stellar model: `⊗` and `⅋` representable up to the kernel of `N`

`LocalisedStellar.ArrowTensor` states representability (`IsTensor`, `IsCotensor`, after Shulman,
Definition 2.9, entries only) for one equality on all arrows, here `PlainSiteEquivalent`: `⊗` and
`⅋` are representable on the admissible arrows, and not on all arrows. `~N` (`KerNorm`) is not one
relation on all arrows: it compares arrows over a placement, by `N` over that placement. So
`IsTensorN` and `IsCotensorN` are the same predicates for the arrows of the model, field for field,
with `~N` over the placement of the arrows compared in place of the equality: "up to ker `N`". In
the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**From the admissible arrows to all arrows** (`isTensorN_of_isTensor`,
`isCotensorN_of_isCotensor`). A tensor's arrow for the admissible arrows, up to the equality, is one
for all arrows, up to `~N`. Injectivity: `N (t ; h) ~ps t ; N h` for an admissible `t`
(`norm_wiredCut_admissible`), and `N h` is admissible. Surjectivity: `N k` is admissible, and
`N (N k)` is `N k`.

**Instances.** `C ⊗ D` is a tensor and `C ⅋ D` a cotensor of `C` and `D` up to `~N`, for all
arrows: through the tensor's wires at the children of an address (`tensorWires_isTensorN`), and at
any apart addresses (`tensorArrow_isTensorN`, `tensorArrow_isCotensorN`).

**Negative: a composite up to `~N` that is none up to the equality**
(`inertStar_composite_kerNorm`). The star with an inert ray, an arrow over `Xᵢ, Xⱼ^⊥` at the
children of `x`, is the composite with the wires of `Xᵢ^⊥ ⊗ Xⱼ` of some arrow up to `~N`, and of
none up to `PlainSiteEquivalent` (`inertStar_not_composite`).

`hMGU` is taken by every statement, as its first explicit argument: it is intrinsic, since `N` and
the cuts execute.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.NormalisationKernel` and `LocalisedStellar.ArrowTensor`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/ResidualRepresentable.lean`, of branch `research/c3-v0-formula-associativity` at e950331 (the
same file at `research/c3-v0-multiplicative` 97f7640), unchanged but for library forms:
`PlainSiteEquivalent.wiredCut` for `comp_congr`, the main library's `PlacedApart.children` for
`placedApart_children_iff`, and `placedApart_of_addresses` for the placements that
`placedApart_perm` and `placedApart_of_snd_perm` give. Not ported: `isCotensorN_iff` (a cotensor is
a tensor of the duals), which no promoted result uses.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## The predicates, up to `~N` -/

section Predicates

/-- **A tensor of `A` and `B` up to `~N`**, for all arrows: P4's `IsTensor` for the arrows of the
model, with `~N` over the placement of the arrows compared in place of `Same`. A colour `P` with an
arrow `t` over `P, A^⊥, B^⊥`, such that the composition with `t`, from the arrows over `P^⊥, Λ` to
those over `A^⊥, B^⊥, Λ`, is injective and surjective up to `~N`, for every `Λ`. -/
structure IsTensorN (A B P : Formula) (a b p : SequentVertex) (t : RawConstellation signature) :
    Prop where
  over : IsArrow [(P, p), (A.dual, a), (B.dual, b)] t
  injective : ∀ {v : SequentVertex} {Λ : Placement} {h h' : RawConstellation signature},
    PlacedApart ((P, p) :: (P.dual, v) :: (A.dual, a) :: (B.dual, b) :: Λ) →
    IsArrow ((P.dual, v) :: Λ) h → IsArrow ((P.dual, v) :: Λ) h' →
    KerNorm hMGU ((A.dual, a) :: (B.dual, b) :: Λ) (wiredCut hMGU P p v t h)
      (wiredCut hMGU P p v t h') → KerNorm hMGU ((P.dual, v) :: Λ) h h'
  surjective : ∀ {v : SequentVertex} {Λ : Placement} {k : RawConstellation signature},
    PlacedApart ((P, p) :: (P.dual, v) :: (A.dual, a) :: (B.dual, b) :: Λ) →
    IsArrow ((A.dual, a) :: (B.dual, b) :: Λ) k →
      ∃ h, IsArrow ((P.dual, v) :: Λ) h ∧
        KerNorm hMGU ((A.dual, a) :: (B.dual, b) :: Λ) (wiredCut hMGU P p v t h) k

/-- **A cotensor of `A` and `B` up to `~N`**, for all arrows: P4's `IsCotensor` in the same way. An
arrow `t` over `P^⊥, A, B`, such that the composition with it, from the arrows over `P, Λ` to those
over `A, B, Λ`, is injective and surjective up to `~N`. -/
structure IsCotensorN (A B P : Formula) (a b p : SequentVertex) (t : RawConstellation signature) :
    Prop where
  over : IsArrow [(P.dual, p), (A, a), (B, b)] t
  injective : ∀ {v : SequentVertex} {Λ : Placement} {h h' : RawConstellation signature},
    PlacedApart ((P.dual, p) :: (P, v) :: (A, a) :: (B, b) :: Λ) →
    IsArrow ((P, v) :: Λ) h → IsArrow ((P, v) :: Λ) h' →
    KerNorm hMGU ((A, a) :: (B, b) :: Λ) (wiredCut hMGU P.dual p v t h)
      (wiredCut hMGU P.dual p v t h') → KerNorm hMGU ((P, v) :: Λ) h h'
  surjective : ∀ {v : SequentVertex} {Λ : Placement} {k : RawConstellation signature},
    PlacedApart ((P.dual, p) :: (P, v) :: (A, a) :: (B, b) :: Λ) →
    IsArrow ((A, a) :: (B, b) :: Λ) k →
      ∃ h, IsArrow ((P, v) :: Λ) h ∧
        KerNorm hMGU ((A, a) :: (B, b) :: Λ) (wiredCut hMGU P.dual p v t h) k

end Predicates

/-! ## From the admissible arrows, up to `PlainSiteEquivalent`, to all arrows, up to `~N` -/

section Transfer

variable {A B P : Formula} {a b p : SequentVertex} {t : RawConstellation signature}

/-- **`N` of a composite with an admissible arrow is the composite with `N`**:
`N (t ; h) ~ps t ; N h` when `t` is admissible. -/
theorem norm_wiredCut_admissible {Γ Δ : Placement} {w v : SequentVertex}
    {h : RawConstellation signature} (hap : PlacedApart ((P, w) :: (P, v) :: (Γ ++ Δ)))
    (ht : IsAdmissibleArrow ((P, w) :: Γ) t) (hh : IsArrow ((P.dual, v) :: Δ) h) :
    PlainSiteEquivalent (norm hMGU (Γ ++ Δ) (wiredCut hMGU P w v t h))
      (wiredCut hMGU P w v t (norm hMGU ((P.dual, v) :: Δ) h)) :=
  (norm_wiredCut hMGU hap ht.arrow hh).trans (PlainSiteEquivalent.wiredCut hMGU
    (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU ht)) (PlainSiteEquivalent.refl _))

/-- **Representability on the admissible arrows, up to `PlainSiteEquivalent`, is representability
on all arrows, up to `~N`.** -/
theorem isTensorN_of_isTensor (T : IsTensor (arrowData hMGU IsAdmissibleArrow) A B P a b p t) :
    IsTensorN hMGU A B P a b p t where
  over := T.over.arrow
  injective := by
    intro v Λ h h' hap hh hh' e
    have hcut : PlacedApart ((P, p) :: (P, v) :: ([(A.dual, a), (B.dual, b)] ++ Λ)) := by
      refine placedApart_of_snd_sublist ?_ hap
      exact List.Sublist.refl _
    have e₁ := norm_wiredCut_admissible hMGU hcut T.over hh
    have e₂ := norm_wiredCut_admissible hMGU hcut T.over hh'
    exact T.injective hap (norm_isAdmissibleArrow hMGU hh) (norm_isAdmissibleArrow hMGU hh')
      ((e₁.symm.trans e).trans e₂)
  surjective := by
    intro v Λ k hap hk
    obtain ⟨h, hh, e⟩ := T.surjective hap (norm_isAdmissibleArrow hMGU hk)
    exact ⟨h, hh.arrow, (norm_congr hMGU e).trans
      (PlainSiteEquivalent.of_equivalent (norm_idem hMGU hk))⟩

/-- **The same for a cotensor.** -/
theorem isCotensorN_of_isCotensor
    (T : IsCotensor (arrowData hMGU IsAdmissibleArrow) A B P a b p t) :
    IsCotensorN hMGU A B P a b p t where
  over := T.over.arrow
  injective := by
    intro v Λ h h' hap hh hh' e
    have hcut : PlacedApart ((P.dual, p) :: (P.dual, v) :: ([(A, a), (B, b)] ++ Λ)) := by
      refine placedApart_of_snd_sublist ?_ hap
      exact List.Sublist.refl _
    have hd : ∀ {g : RawConstellation signature}, IsArrow ((P, v) :: Λ) g →
        IsArrow ((P.dual.dual, v) :: Λ) g := fun hg => by rwa [Formula.dual_dual]
    have e₁ := norm_wiredCut_admissible hMGU hcut T.over (hd hh)
    have e₂ := norm_wiredCut_admissible hMGU hcut T.over (hd hh')
    have hN : ∀ {g : RawConstellation signature},
        norm hMGU ((P.dual.dual, v) :: Λ) g = norm hMGU ((P, v) :: Λ) g := by
      intro g
      rw [Formula.dual_dual]
    rw [hN] at e₁ e₂
    exact T.injective hap (norm_isAdmissibleArrow hMGU hh) (norm_isAdmissibleArrow hMGU hh')
      ((e₁.symm.trans e).trans e₂)
  surjective := by
    intro v Λ k hap hk
    obtain ⟨h, hh, e⟩ := T.surjective hap (norm_isAdmissibleArrow hMGU hk)
    exact ⟨h, hh.arrow, (norm_congr hMGU e).trans
      (PlainSiteEquivalent.of_equivalent (norm_idem hMGU hk))⟩

end Transfer

/-! ## `⊗` and `⅋` up to `~N`, on all arrows -/

section Instances

variable {C D : Formula} {x t : SequentVertex}

/-- **`C ⊗ D` is a tensor of `C` and `D` up to `~N`, for all arrows**: the arrow is the tensor's
wires, at the children of `x`. -/
theorem tensorWires_isTensorN (hxt : MLL.Apart (Below x) (Below t)) :
    IsTensorN hMGU C D (.tensor C D) (child x .left) (child x .right) t (tensorWires C D x t) :=
  isTensorN_of_isTensor hMGU (tensorWires_isTensor hMGU hxt)

/-- **At any apart addresses.** -/
theorem tensorArrow_isTensorN {a b p : SequentVertex}
    (hap : PlacedApart [(.tensor C D, p), (C.dual, a), (D.dual, b)]) :
    IsTensorN hMGU C D (.tensor C D) a b p (tensorArrow C D a b p) :=
  isTensorN_of_isTensor hMGU (tensorArrow_isTensor hMGU hap)

/-- **`C ⅋ D` is a cotensor of `C` and `D` up to `~N`, for all arrows**, at any apart addresses. -/
theorem tensorArrow_isCotensorN {a b p : SequentVertex}
    (hap : PlacedApart [((Formula.par C D).dual, p), (C, a), (D, b)]) :
    IsCotensorN hMGU C D (.par C D) a b p (tensorArrow C.dual D.dual a b p) :=
  isCotensorN_of_isCotensor hMGU (tensorArrow_isCotensor hMGU hap)

/-- **P4's example, up to `~N`.** The star with an inert ray, an arrow over `Xᵢ, Xⱼ^⊥` at the
children of `x`, is the composite with the wires of `Xᵢ^⊥ ⊗ Xⱼ` of some arrow up to `~N`, and of
none up to `PlainSiteEquivalent` (`inertStar_not_composite`). -/
theorem inertStar_composite_kerNorm (i j : Nat) {v : SequentVertex}
    (hap : PlacedApart [(.tensor (.negAtom i) (.atom j), t), (.tensor (.negAtom i) (.atom j), v),
      (.tensor (.negAtom i) (.atom j), x)]) :
    (∃ h, IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h ∧
        KerNorm hMGU [(.atom i, child x .left), (.negAtom j, child x .right)]
          (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
            (tensorWires (.negAtom i) (.atom j) x t) h)
          (inertStar (child x .left) (child x .right) j)) ∧
      ∀ h, IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h →
        ¬ PlainSiteEquivalent
          (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
            (tensorWires (.negAtom i) (.atom j) x t) h)
          (inertStar (child x .left) (child x .right) j) := by
  have hxt : MLL.Apart (Below x) (Below t) :=
    apart_comm (hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- the entries of the composition, at the children of `x`
  have hx : PlacedApart [(.tensor (.negAtom i) (.atom j), x), (.tensor (.negAtom i) (.atom j), t),
      (.tensor (.negAtom i) (.atom j), v)] :=
    placedApart_of_addresses hap
  have hc : PlacedApart [(Formula.atom i, child x .left), (Formula.negAtom j, child x .right),
      (.tensor (.negAtom i) (.atom j), t), (.tensor (.negAtom i) (.atom j), v)] :=
    PlacedApart.children hx
  have hap' : PlacedApart [(.tensor (.negAtom i) (.atom j), t),
      ((Formula.tensor (.negAtom i) (.atom j)).dual, v), ((Formula.negAtom i).dual, child x .left),
      ((Formula.atom j).dual, child x .right)] := by
    exact placedApart_of_addresses hc
  refine ⟨(tensorWires_isTensorN hMGU hxt).surjective (Λ := []) hap'
    (inertStar_isArrow i j x).1, fun h hh => inertStar_not_composite hMGU i j hap hh⟩

end Instances

end TranscendentalSyntax.MLL.LocalisedStellar
