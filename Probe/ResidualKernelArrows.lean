import Probe.ResidualKernel

/-!
# Probe (research only, #58 C3): the kernel of `N` on arrows, units and minimality (R2, §6.1–2)

For the arrows over placements (`IsArrow`) and `f ~N g :↔ N f ~ps N g` (`KerNorm`), the
arrow-level form of step 3 (`Probe/ResidualKernel.lean`), which is at the roots.

**Item 1: the unit laws** (`kerNorm_unit`, `kerNorm_unit_left`). Let `f` be an arrow over `Θ` and
`(C, w)` an entry of `Θ`, anywhere in it (`Θ` is a permutation of `(C, w) :: Γ`). Cut `f` there with
the canonical identity of `C`, at any two addresses `x`, `y` apart from `w` and from `Γ`, on either
side of the cut, and relocate the identity's far end `y` back to `w` by any relocation that keeps
`Γ`. The result is `f` under `~N`.
- The relocated composite is `N` of `f` at the entry, up to `PlainSiteEquivalent`, whatever the
  addresses (`cutIdentity_back`).
- `N` at an entry is idempotent and its level is immaterial (`normAt_idem`, `normAt_level`), so `N`
  over the whole placement does not see it (`kerNorm_normAt`).
- `N` does not see the order of the entries (`norm_perm`), so the entry may be anywhere.
- The identity on the other side is the same cut, by commutativity (`comp_comm`).

**Item 2: minimality** (`kerNorm_least`). The class of **unital congruences of arrows**
(`ArrowUnitalCongruence`): relations `R Θ f g` on the arrows over each placement `Θ` that are
- symmetric and transitive on each placement;
- compatible with the wired cut at apart addresses (`comp_congr`);
- invariant under relocation (`relocate`);
- contain `PlainSiteEquivalent` on arrows (`of_same`);
- have the canonical identities as units at every entry (`unit`).

`~N` is one (`kerNorm_arrowUnitalCongruence`), and it is contained in every one (`kerNorm_le`):
such an `R` relates every arrow to `N` of it (`rel_norm`), since `N` is `N` at each entry in turn
and each of these is a cut with the canonical identity at fresh addresses, relocated back; and `R`
contains `PlainSiteEquivalent`. So `~N` is the least unital congruence of arrows.

**Where the class differs from the roots' `UnitalCongruence`.**
- It is indexed by placements, lists of formulas at addresses, not by a pair of formulas; the
  relation is on the arrows over each placement.
- Composition is the wired cut at any apart addresses, with the conclusion over `Γ ++ Δ`; at the
  roots it is `rootComp`, which builds in the relocations to fixed root addresses.
- There is one unit law, at every entry, with any apart addresses for the identity and any
  relocation back. At the roots there are two, on the left and on the right, because `rootComp` is
  oriented; for arrows the cut is commutative (`comp_comm`, (CO)), so the other side follows
  (`ArrowUnitalCongruence.unit_left`). At the roots no relocation appears, the addresses being
  fixed.
- Invariance under relocation is new: at the roots there is nothing to relocate. It holds for `~N`
  (`norm_relocate`), and the minimality does not use it, nor `comp_congr`, exactly as at the roots.
- Exchange of entries is not a separate law: an entry of `Θ` is given by a permutation of `Θ`
  putting it first, and `R` stays on `Θ`.

`hMGU` is an argument of the composites. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeResidual

open SourceStellar LocalisedStellar ProbeFrozenCut
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves)
open LocalisedStellar.BlockFacts (swapReloc freshIndex)
open ProbeNormalisation (normAt normList norm IndexLt indexLt_freshIndex placedApart_normAt
  moves_back moves_rotate normAt_isArrow normAt_idem normAt_level normList_congr norm_congr
  norm_perm norm_relocate norm_isArrow cutIdentity_isArrow cutIdentity_back)
open ProbeMultiplicative (IsArrow comp_comm identity_placedApart etaWires_isAdmissibleArrow)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## Item 1: the canonical identity is a unit under `~N`, at every entry -/

section Units

variable {n : Nat} {C : Formula} {w x y : SequentVertex} {Γ Θ : Placement}
  {f : RawConstellation signature} {ρ : SiteRelocation}

/-- **`N` at an entry is invisible to `N`**: `N (N_{(C,w)} f) ~ps N f`, over `(C, w) :: Γ`, at any
level. `N` begins with the entry `(C, w)`, where it is idempotent, at any level. -/
theorem kerNorm_normAt (hn : IndexLt n ((C, w) :: Γ)) (hf : IsArrow ((C, w) :: Γ) f) :
    KerNorm hMGU ((C, w) :: Γ) (normAt hMGU n C w f) f := by
  have hm := indexLt_freshIndex ((C, w) :: Γ)
  have e₁ := PlainSiteEquivalent.of_equivalent (normAt_idem hMGU hm hn hf)
  have e₂ := normAt_level hMGU hm hn hf
  exact normList_congr hMGU Γ (e₁.trans e₂)

/-- **The composite with the canonical identity, relocated back, is an arrow** over the
placement. -/
theorem isArrow_unit (hf : IsArrow ((C, w) :: Γ) f)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hρ : Moves ρ ((C, y) :: Γ) ((C, w) :: Γ)) :
    IsArrow ((C, w) :: Γ) (ρ.relocate (wiredCut hMGU C w x f (etaWires C.dual x y))) :=
  ((cutIdentity_isArrow hMGU hap hf).relocate (moves_rotate hρ)).perm
    (List.perm_append_singleton _ _)

/-- **`~N` does not see the order of the entries.** -/
theorem kerNorm_perm {g : RawConstellation signature} {Θ' : Placement} (p : Θ.Perm Θ')
    (hf : IsArrow Θ f) (hg : IsArrow Θ g) (h : KerNorm hMGU Θ f g) : KerNorm hMGU Θ' f g :=
  (norm_perm hMGU p hf).symm.trans (h.trans (norm_perm hMGU p hg))

/-- **Item 1, the unit law at an entry, the identity on the right.** Let `f` be an arrow over `Θ`,
and `(C, w)` an entry of `Θ` (`Θ` a permutation of `(C, w) :: Γ`). Cut `f` there with the canonical
identity of `C`, at any addresses `x`, `y` apart from `w` and from `Γ`, and relocate `y` back to
`w`, keeping `Γ`: the result is `f` under `~N`. -/
theorem kerNorm_unit (hΘ : Θ.Perm ((C, w) :: Γ)) (hf : IsArrow Θ f)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hρ : Moves ρ ((C, y) :: Γ) ((C, w) :: Γ)) :
    KerNorm hMGU Θ (ρ.relocate (wiredCut hMGU C w x f (etaWires C.dual x y))) f := by
  have hf' : IsArrow ((C, w) :: Γ) f := hf.perm hΘ
  have hn := indexLt_freshIndex ((C, w) :: Γ)
  have e : KerNorm hMGU ((C, w) :: Γ) (ρ.relocate (wiredCut hMGU C w x f (etaWires C.dual x y)))
      f :=
    (norm_congr hMGU (cutIdentity_back hMGU hn hf' hap hρ)).trans (kerNorm_normAt hMGU hn hf')
  exact kerNorm_perm hMGU hΘ.symm (isArrow_unit hMGU hf' hap hρ) hf' e

/-- **The identity on the left of the cut**: the same composite, by commutativity of the cut, up
to presentation. -/
theorem unit_left_equivalent (hf : IsArrow ((C, w) :: Γ) f)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ)) :
    (ρ.relocate (wiredCut hMGU C w x f (etaWires C.dual x y))).PresentationEquivalent
      (ρ.relocate (wiredCut hMGU C.dual x w (etaWires C.dual x y) f)) := by
  have hid := etaWires_isAdmissibleArrow C (hap.tail.head (C, y) List.mem_cons_self)
  obtain ⟨e⟩ := comp_comm hMGU (identity_placedApart hap) hf hid.arrow
  exact ⟨FrozenCutRelocation.mapRays_equiv (g := ρ.ray)
    (fun π t => FrozenCutRelocation.rename_ray π.forward t) e⟩

/-- **Item 1, the identity on the left.** -/
theorem kerNorm_unit_left (hΘ : Θ.Perm ((C, w) :: Γ)) (hf : IsArrow Θ f)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hρ : Moves ρ ((C, y) :: Γ) ((C, w) :: Γ)) :
    KerNorm hMGU Θ (ρ.relocate (wiredCut hMGU C.dual x w (etaWires C.dual x y) f)) f :=
  (norm_congr hMGU (PlainSiteEquivalent.of_equivalent
    (unit_left_equivalent hMGU (hf.perm hΘ) hap))).symm.trans (kerNorm_unit hMGU hΘ hf hap hρ)

end Units

/-! ## Item 2: unital congruences of arrows, and the minimality of `~N` -/

section Least

/-- **A unital congruence of arrows**: on the arrows over each placement, a symmetric and transitive
relation, compatible with the wired cut at apart addresses, invariant under relocation, containing
`PlainSiteEquivalent`, and for which the canonical identity is a unit at every entry, at any apart
addresses, relocated back. The arrow-level form of `UnitalCongruence`. -/
structure ArrowUnitalCongruence
    (R : Placement → RawConstellation signature → RawConstellation signature → Prop) : Prop where
  symm : ∀ {Θ f f'}, R Θ f f' → R Θ f' f
  trans : ∀ {Θ f f' f''}, R Θ f f' → R Θ f' f'' → R Θ f f''
  comp_congr : ∀ {A : Formula} {w v : SequentVertex} {Γ Δ : Placement}
    {f f' g g' : RawConstellation signature}, PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)) →
    IsArrow ((A, w) :: Γ) f → IsArrow ((A, w) :: Γ) f' →
    IsArrow ((A.dual, v) :: Δ) g → IsArrow ((A.dual, v) :: Δ) g' →
    R ((A, w) :: Γ) f f' → R ((A.dual, v) :: Δ) g g' →
      R (Γ ++ Δ) (wiredCut hMGU A w v f g) (wiredCut hMGU A w v f' g')
  relocate : ∀ {ρ : SiteRelocation} {Θ Θ' : Placement} {f f' : RawConstellation signature},
    Moves ρ Θ Θ' → IsArrow Θ f → IsArrow Θ f' → R Θ f f' →
      R Θ' (ρ.relocate f) (ρ.relocate f')
  of_same : ∀ {Θ f f'}, IsArrow Θ f → IsArrow Θ f' → PlainSiteEquivalent f f' → R Θ f f'
  unit : ∀ {Θ Γ : Placement} {C : Formula} {w x y : SequentVertex}
    {f : RawConstellation signature} {ρ : SiteRelocation}, Θ.Perm ((C, w) :: Γ) → IsArrow Θ f →
    PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ) → Moves ρ ((C, y) :: Γ) ((C, w) :: Γ) →
      R Θ (ρ.relocate (wiredCut hMGU C w x f (etaWires C.dual x y))) f

variable {R : Placement → RawConstellation signature → RawConstellation signature → Prop}

/-- **The other side follows**: the canonical identity is a unit on the left of the cut too, by
commutativity. -/
theorem ArrowUnitalCongruence.unit_left (hR : ArrowUnitalCongruence hMGU R) {Θ Γ : Placement}
    {C : Formula} {w x y : SequentVertex} {f : RawConstellation signature} {ρ : SiteRelocation}
    (hΘ : Θ.Perm ((C, w) :: Γ)) (hf : IsArrow Θ f)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hρ : Moves ρ ((C, y) :: Γ) ((C, w) :: Γ)) :
    R Θ (ρ.relocate (wiredCut hMGU C.dual x w (etaWires C.dual x y) f)) f := by
  have hf' : IsArrow ((C, w) :: Γ) f := hf.perm hΘ
  have h₁ : IsArrow Θ (ρ.relocate (wiredCut hMGU C w x f (etaWires C.dual x y))) :=
    (isArrow_unit hMGU hf' hap hρ).perm hΘ.symm
  obtain ⟨e⟩ := unit_left_equivalent hMGU (ρ := ρ) hf' hap
  have h₂ : IsArrow Θ (ρ.relocate (wiredCut hMGU C.dual x w (etaWires C.dual x y) f)) :=
    ⟨h₁.apart, placed_of_equiv h₁.mem e⟩
  exact hR.trans (hR.of_same h₂ h₁ (PlainSiteEquivalent.of_equivalent ⟨e.symm⟩))
    (hR.unit hΘ hf hap hρ)

/-- **`~N` is a unital congruence of arrows.** -/
theorem kerNorm_arrowUnitalCongruence : ArrowUnitalCongruence hMGU (KerNorm hMGU) where
  symm e := PlainSiteEquivalent.symm e
  trans e e' := PlainSiteEquivalent.trans e e'
  comp_congr hap hf hf' hg hg' e₁ e₂ := kerNorm_wiredCut hMGU hap hf hf' hg hg' e₁ e₂
  relocate hρ hf hf' e :=
    (norm_relocate hMGU hf hρ).trans ((e.relocate _).trans (norm_relocate hMGU hf' hρ).symm)
  of_same _ _ e := kerNorm_of_same hMGU e
  unit hΘ hf hap hρ := kerNorm_unit hMGU hΘ hf hap hρ

/-- **A unital congruence relates an arrow to `N` at any entries of it, in turn**: each is a cut
with the canonical identity at fresh addresses, relocated back. -/
theorem rel_normList (hR : ArrowUnitalCongruence hMGU R) {Θ : Placement} {n : Nat}
    (hn : IndexLt n Θ) : ∀ (cs : Placement), (∀ c ∈ cs, c ∈ Θ) →
      ∀ {g : RawConstellation signature}, IsArrow Θ g → R Θ (normList hMGU n cs g) g
  | [], _, _, hg => hR.of_same hg hg (PlainSiteEquivalent.refl _)
  | (C, w) :: cs, hcs, g, hg => by
      obtain ⟨s, t, hst⟩ := List.mem_iff_append.mp (hcs (C, w) List.mem_cons_self)
      have hΘ : Θ.Perm ((C, w) :: (s ++ t)) := hst ▸ List.perm_middle
      have hg' : IsArrow ((C, w) :: (s ++ t)) g := hg.perm hΘ
      have hn' : IndexLt n ((C, w) :: (s ++ t)) := hn.perm hΘ
      have hap₀ := placedApart_normAt hn' hg'.apart
      have hback : Moves (swapReloc ((n + 1, []) : SequentVertex) w) ((C, (n + 1, [])) :: (s ++ t))
          ((C, w) :: (s ++ t)) := .cons C (moves_back hap₀).2 (moves_back hap₀).1
      have h₁ : R Θ (normAt hMGU n C w g) g := hR.unit hΘ hg hap₀ hback
      have hg₁ : IsArrow Θ (normAt hMGU n C w g) := (normAt_isArrow hMGU hn' hg').perm hΘ.symm
      exact hR.trans (rel_normList hR hn cs (fun c hc => hcs c (List.mem_cons_of_mem _ hc)) hg₁)
        h₁

/-- **A unital congruence relates every arrow to `N` of it.** -/
theorem rel_norm (hR : ArrowUnitalCongruence hMGU R) {Θ : Placement}
    {f : RawConstellation signature} (hf : IsArrow Θ f) : R Θ (norm hMGU Θ f) f :=
  rel_normList hMGU hR (indexLt_freshIndex Θ) Θ (fun _ hc => hc) hf

/-- **`~N` is contained in every unital congruence of arrows.** -/
theorem kerNorm_le (hR : ArrowUnitalCongruence hMGU R) {Θ : Placement}
    {f g : RawConstellation signature} (hf : IsArrow Θ f) (hg : IsArrow Θ g)
    (h : KerNorm hMGU Θ f g) : R Θ f g :=
  hR.trans (hR.symm (rel_norm hMGU hR hf))
    (hR.trans (hR.of_same (norm_isArrow hMGU hf) (norm_isArrow hMGU hg) h) (rel_norm hMGU hR hg))

/-- **Item 2: `~N` is the least unital congruence of arrows.** -/
theorem kerNorm_least :
    ArrowUnitalCongruence hMGU (KerNorm hMGU) ∧
      ∀ (R : Placement → RawConstellation signature → RawConstellation signature → Prop),
        ArrowUnitalCongruence hMGU R → ∀ {Θ : Placement} {f g : RawConstellation signature},
          IsArrow Θ f → IsArrow Θ g → KerNorm hMGU Θ f g → R Θ f g :=
  ⟨kerNorm_arrowUnitalCongruence hMGU, fun _ hR _ _ _ hf hg h => kerNorm_le hMGU hR hf hg h⟩

end Least

end TranscendentalSyntax.MLL.ProbeResidual
