import Experiments.LocalisedStellar.MorphismRetraction

/-!
# The localised stellar model: the kernel of the normalisation

`f ~N g` when `N f` and `N g` are the same, up to the sites of plain rays (`PlainSiteEquivalent`),
for the normalisation `N` of `LocalisedStellar.ArrowNormalisation`. In the localised stellar model
((V0) in #58, C3). Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**At the roots** (`KerRetract`, the kernel of `rootRetract`, `N` at the roots). For the morphisms
`A → B` with `A^⊥` at the root `0` and `B` at the root `1` (`RootMor`), composed by `rootComp`, with
the canonical identities `rootIdent`:
- `~N` is a unital congruence (`UnitalCongruence`): symmetric and transitive, a congruence for the
  composition, containing `PlainSiteEquivalent`, with the canonical identities as units on both
  sides (`kerRetract_unitalCongruence`);
- it is the least one (`kerRetract_least`, through `kerRetract_le`): a unital congruence relates
  every morphism to `N` of it, `(e_A ; f) ; e_B` (`rel_rootRetract`), and contains
  `PlainSiteEquivalent`;
- it is the two-sided contextual equivalence of `LocalisedStellar.MorphismRetraction`
  (`kerRetract_iff_contextEquivalent`, which is `rootRetract_same_iff` unfolded).

**For arrows** (`KerNorm`, over a placement). `~N` contains `PlainSiteEquivalent`
(`kerNorm_of_same`) and is a congruence for the wired cut (`kerNorm_wiredCut`). The canonical
identity is a unit at every entry, on either side of the cut, at any apart addresses, relocated back
(`kerNorm_unit`, `kerNorm_unit_left`: the relocated composite is `N` at the entry,
`cutIdentity_back`, which `N` does not see, `kerNorm_normAt`, and `N` does not see the order of the
entries, `kerNorm_perm`). The unital congruences of arrows (`ArrowUnitalCongruence`: symmetric,
transitive, compatible with the wired cut, invariant under relocation, containing
`PlainSiteEquivalent`, with the canonical identity as a unit at every entry) have `~N` as their
least element (`kerNorm_least`, through `kerNorm_arrowUnitalCongruence`, `rel_norm` and
`kerNorm_le`).

`hMGU` is taken by every statement that composes or normalises, as its first explicit argument: it
is intrinsic, since `N` and the cuts execute.

**Not here, a hand result: `N` and the observational closure `j`.** `N` does not preserve
observational profiles: for the member that misses a leaf and for the star with a ray of the wrong
sign, `{N f}^⊥` and `{f}^⊥` differ, so the contexts that define `ker N` and the tests that define
behaviours do not see the same things. This is argued by hand in #58 (issuecomment-7157319501)
[hand], not in Lean.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.MorphismRetraction`, `LocalisedStellar.NormalisationLaws` and
`LocalisedStellar.ArrowNormalisation`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probes
`Probe/ResidualKernel.lean` and `Probe/ResidualKernelArrows.lean`, of branch
`research/c3-v0-formula-associativity` at e950331 (the same files at `research/c3-v0-multiplicative`
97f7640), unchanged but for these.
- Names: `KerN` is `KerRetract`, the kernel of `rootRetract`, with `kerN_ident_comp`,
  `kerN_comp_ident`, `kerN_unitalCongruence`, `kerN_le`, `kerN_least` and
  `kerN_iff_contextEquivalent` named after it (`kerRetract_…`); the probes' `Moves` is
  `MovesPlacement`.
- Library forms: `PlainSiteEquivalent.wiredCut` for `comp_congr`, `relocate_presentationEquivalent`
  for `mapRays_equiv`, and `placedApart_of_addresses` for the placement that
  `identity_placedApart` gives.
- Not ported: `ArrowUnitalCongruence.unit_left` (the other side of the unit law, for every unital
  congruence of arrows), which no promoted result uses.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## At the roots -/

section Roots

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {f f' g g' : RawConstellation signature}

/-- The morphisms `A → B` at the roots. -/
abbrev RootMor (A B : Formula) (f : RawConstellation signature) : Prop :=
  IsMorphism A B (0, []) (1, []) f

/-- **`f ~N g`**: `N f` and `N g` are the same. -/
def KerRetract (A B : Formula) (f g : RawConstellation signature) : Prop :=
  PlainSiteEquivalent (rootRetract hMGU A B f) (rootRetract hMGU A B g)

/-- **A unital congruence of the morphisms at the roots**: on each hom-set, a symmetric and
transitive relation, compatible with composition, containing `PlainSiteEquivalent`, and for which
the canonical identities are units on both sides. -/
structure UnitalCongruence
    (R : Formula → Formula → RawConstellation signature → RawConstellation signature → Prop) :
    Prop where
  symm : ∀ {A B f f'}, R A B f f' → R A B f' f
  trans : ∀ {A B f f' f''}, R A B f f' → R A B f' f'' → R A B f f''
  comp_congr : ∀ {A B C f f' g g'}, RootMor A B f → RootMor A B f' → RootMor B C g →
    RootMor B C g' → R A B f f' → R B C g g' →
      R A C (rootComp hMGU B f g) (rootComp hMGU B f' g')
  of_same : ∀ {A B f f'}, RootMor A B f → RootMor A B f' → PlainSiteEquivalent f f' →
    R A B f f'
  ident_comp : ∀ {A B f}, RootMor A B f → R A B (rootComp hMGU A (rootIdent A) f) f
  comp_ident : ∀ {A B f}, RootMor A B f → R A B (rootComp hMGU B f (rootIdent B)) f

/-- **`N` of a composite with an identity on the left is `N`**: by K1, `e_A ; f` and `f` are the
same in all contexts. -/
theorem kerRetract_ident_comp (hf : RootMor A B f) :
    KerRetract hMGU A B (rootComp hMGU A (rootIdent A) f) f :=
  (rootRetract_same_iff hMGU (rootComp_isMorphism hMGU (rootIdent_isAdmissible A).morphism hf)
    hf).mpr fun _ _ _ _ hk _ =>
      rootComp_congr hMGU (rootComp_ident_comp hMGU hk hf) (PlainSiteEquivalent.refl _)

/-- **And on the right**: `(k ; (f ; e_B)) ; h` is `((k ; f) ; e_B) ; h` by associativity, and the
middle insertion removes `e_B`. -/
theorem kerRetract_comp_ident (hf : RootMor A B f) :
    KerRetract hMGU A B (rootComp hMGU B f (rootIdent B)) f := by
  have hB := (rootIdent_isAdmissible B).morphism
  refine (rootRetract_same_iff hMGU (rootComp_isMorphism hMGU hf hB) hf).mpr
    fun _ _ _ _ hk hh => ?_
  exact (rootComp_congr hMGU (rootComp_assoc hMGU hk hf hB).symm
    (PlainSiteEquivalent.refl _)).trans
      (rootComp_insert hMGU (rootComp_isMorphism hMGU hk hf) hh)

/-- **`~N` is a unital congruence**: a congruence for the composition (`N` respects it,
`rootRetract_comp`), containing `PlainSiteEquivalent` (`rootRetract_congr`), with the canonical
identities as units (K1). -/
theorem kerRetract_unitalCongruence : UnitalCongruence hMGU (KerRetract hMGU) where
  symm e := PlainSiteEquivalent.symm e
  trans e e' := PlainSiteEquivalent.trans e e'
  comp_congr hf hf' hg hg' e₁ e₂ :=
    (rootRetract_comp hMGU hf hg).trans ((rootComp_congr hMGU e₁ e₂).trans
      (rootRetract_comp hMGU hf' hg').symm)
  of_same _ _ e := rootRetract_congr hMGU e
  ident_comp hf := kerRetract_ident_comp hMGU hf
  comp_ident hf := kerRetract_comp_ident hMGU hf

/-- **A unital congruence relates every morphism to `N` of it**: `N f = (e_A ; f) ; e_B`, and the
two unit laws remove the identities. -/
theorem rel_rootRetract {R : Formula → Formula → RawConstellation signature →
    RawConstellation signature → Prop} (hR : UnitalCongruence hMGU R) (hf : RootMor A B f) :
    R A B (rootRetract hMGU A B f) f :=
  hR.trans (hR.comp_ident (rootComp_isMorphism hMGU (rootIdent_isAdmissible A).morphism hf))
    (hR.ident_comp hf)

/-- **`~N` is contained in every unital congruence.** -/
theorem kerRetract_le {R : Formula → Formula → RawConstellation signature →
    RawConstellation signature → Prop} (hR : UnitalCongruence hMGU R) (hf : RootMor A B f)
    (hg : RootMor A B g) (h : KerRetract hMGU A B f g) : R A B f g :=
  hR.trans (hR.symm (rel_rootRetract hMGU hR hf))
    (hR.trans (hR.of_same (rootRetract_isAdmissible hMGU hf).morphism
      (rootRetract_isAdmissible hMGU hg).morphism h) (rel_rootRetract hMGU hR hg))

/-- **R2 step 3: `~N` is the least unital congruence** of the morphisms at the roots. -/
theorem kerRetract_least :
    UnitalCongruence hMGU (KerRetract hMGU) ∧
      ∀ (R : Formula → Formula → RawConstellation signature → RawConstellation signature → Prop),
        UnitalCongruence hMGU R → ∀ {A B : Formula} {f g : RawConstellation signature},
          RootMor A B f → RootMor A B g → KerRetract hMGU A B f g → R A B f g :=
  ⟨kerRetract_unitalCongruence hMGU, fun _ hR _ _ _ _ hf hg h => kerRetract_le hMGU hR hf hg h⟩

/-- **And it is K1's contextual equivalence.** -/
theorem kerRetract_iff_contextEquivalent (hf : RootMor A B f) (hf' : RootMor A B f') :
    KerRetract hMGU A B f f' ↔ ContextEquivalent hMGU A B f f' :=
  rootRetract_same_iff hMGU hf hf'

end Roots

/-! ## At the level of arrows -/

section Arrows

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Θ Γ Δ : Placement} {f f' g g' : RawConstellation signature}

/-- **`f ~N g` for arrows over `Θ`**: `N f` and `N g` are the same. -/
def KerNorm (Θ : Placement) (f g : RawConstellation signature) : Prop :=
  PlainSiteEquivalent (norm hMGU Θ f) (norm hMGU Θ g)

/-- **It contains `PlainSiteEquivalent`.** -/
theorem kerNorm_of_same (h : PlainSiteEquivalent f f') : KerNorm hMGU Θ f f' :=
  norm_congr hMGU h

/-- **It is a congruence for the wired cut**: `N` of the cut is the cut of `N`s (`norm_wiredCut`),
and the wired cut respects `PlainSiteEquivalent`. -/
theorem kerNorm_wiredCut (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: Γ) f) (hf' : IsArrow ((A, w) :: Γ) f')
    (hg : IsArrow ((A.dual, v) :: Δ) g) (hg' : IsArrow ((A.dual, v) :: Δ) g')
    (e₁ : KerNorm hMGU ((A, w) :: Γ) f f') (e₂ : KerNorm hMGU ((A.dual, v) :: Δ) g g') :
    KerNorm hMGU (Γ ++ Δ) (wiredCut hMGU A w v f g) (wiredCut hMGU A w v f' g') :=
  (norm_wiredCut hMGU hap hf hg).trans ((PlainSiteEquivalent.wiredCut hMGU e₁ e₂).trans
    (norm_wiredCut hMGU hap hf' hg').symm)

end Arrows

/-! ## The arrows: units and minimality -/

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
    (hρ : MovesPlacement ρ ((C, y) :: Γ) ((C, w) :: Γ)) :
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
    (hρ : MovesPlacement ρ ((C, y) :: Γ) ((C, w) :: Γ)) :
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
  obtain ⟨e⟩ := comp_comm hMGU (placedApart_of_addresses hap) hf hid.arrow
  exact relocate_presentationEquivalent ⟨e⟩

/-- **Item 1, the identity on the left.** -/
theorem kerNorm_unit_left (hΘ : Θ.Perm ((C, w) :: Γ)) (hf : IsArrow Θ f)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hρ : MovesPlacement ρ ((C, y) :: Γ) ((C, w) :: Γ)) :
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
    MovesPlacement ρ Θ Θ' → IsArrow Θ f → IsArrow Θ f' → R Θ f f' →
      R Θ' (ρ.relocate f) (ρ.relocate f')
  of_same : ∀ {Θ f f'}, IsArrow Θ f → IsArrow Θ f' → PlainSiteEquivalent f f' → R Θ f f'
  unit : ∀ {Θ Γ : Placement} {C : Formula} {w x y : SequentVertex}
    {f : RawConstellation signature} {ρ : SiteRelocation}, Θ.Perm ((C, w) :: Γ) → IsArrow Θ f →
    PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ) → MovesPlacement ρ ((C, y) :: Γ) ((C, w) :: Γ) →
      R Θ (ρ.relocate (wiredCut hMGU C w x f (etaWires C.dual x y))) f

variable {R : Placement → RawConstellation signature → RawConstellation signature → Prop}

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
      have hback : MovesPlacement (swapReloc ((n + 1, []) : SequentVertex) w)
          ((C, (n + 1, [])) :: (s ++ t)) ((C, w) :: (s ++ t)) :=
        .cons C (moves_back hap₀).2 (moves_back hap₀).1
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

end TranscendentalSyntax.MLL.LocalisedStellar
