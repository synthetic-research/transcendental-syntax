import Probe.ArrowNormalisationLaws

/-!
# Probe (research only, #58 C3): the kernel of `N` is the least unital congruence (R2, step 3)

`f ~N g` when `N f` and `N g` are the same, `PlainSiteEquivalent` (`KerN`). At the roots, for the
morphisms `A → B` with `A^⊥` at the root `0` and `B` at the root `1`, composed by the wired cut
relocated to the roots (`rootComp`), with the canonical identities `rootIdent`:

- `~N` is a congruence for the composition, contains `PlainSiteEquivalent`, and makes the canonical
  identities units on both sides (`kerN_unitalCongruence`);
- it is contained in every relation with these properties (`kerN_le`): such a relation `R` relates
  every morphism `f` to `N f = (e_A ; f) ; e_B` (`rel_rootRetract`), by the two unit laws and the
  congruence, and `R` contains `PlainSiteEquivalent`, so `N f ~ps N g` gives `f R g`.

So `~N` is the least such relation (`kerN_least`). It is also K1's two-sided contextual equivalence
(`rootRetract_same_iff`), which the units come from here.

**What the branch already had.** K1 (`rootRetract_same_iff`) identifies `~N` with contextual
equivalence, and K2 (`MapLaws.same_retract`) shows that a map to a category that respects typing,
the equality, composition and identities does not distinguish `f` from `N f`. The relational
minimality is not stated there: K2 is about maps into a category given by its laws
(`CategoryLaws`), whose equality must preserve the typing (`hom_congr`), and a congruence on raw
constellations need not (a constellation may be a morphism of several types). The argument is
K2's, two lines, and needs nothing else.

**At the level of arrows** (`Probe/ArrowNormalisation.lean`), the first two properties hold as well:
`~N` over a placement contains `PlainSiteEquivalent` (`kerNorm_of_same`, by `norm_congr`) and is a
congruence for the wired cut (`kerNorm_wiredCut`, by `norm_wiredCut`). The unit law and the
minimality are stated at the roots only, where the identities are those of a category.

`hMGU` is an argument of the composites. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeResidual

open SourceStellar LocalisedStellar ProbeFrozenCut
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)

/-! ## At the roots -/

section Roots

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {f f' g g' : RawConstellation signature}

/-- The morphisms `A → B` at the roots. -/
abbrev RootMor (A B : Formula) (f : RawConstellation signature) : Prop :=
  IsMorphism A B (0, []) (1, []) f

/-- **`f ~N g`**: `N f` and `N g` are the same. -/
def KerN (A B : Formula) (f g : RawConstellation signature) : Prop :=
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
theorem kerN_ident_comp (hf : RootMor A B f) :
    KerN hMGU A B (rootComp hMGU A (rootIdent A) f) f :=
  (rootRetract_same_iff hMGU (rootComp_isMorphism hMGU (rootIdent_isAdmissible A).morphism hf)
    hf).mpr fun _ _ _ _ hk _ =>
      rootComp_congr hMGU (rootComp_ident_comp hMGU hk hf) (PlainSiteEquivalent.refl _)

/-- **And on the right**: `(k ; (f ; e_B)) ; h` is `((k ; f) ; e_B) ; h` by associativity, and the
middle insertion removes `e_B`. -/
theorem kerN_comp_ident (hf : RootMor A B f) :
    KerN hMGU A B (rootComp hMGU B f (rootIdent B)) f := by
  have hB := (rootIdent_isAdmissible B).morphism
  refine (rootRetract_same_iff hMGU (rootComp_isMorphism hMGU hf hB) hf).mpr
    fun _ _ _ _ hk hh => ?_
  exact (rootComp_congr hMGU (rootComp_assoc hMGU hk hf hB).symm
    (PlainSiteEquivalent.refl _)).trans
      (rootComp_insert hMGU (rootComp_isMorphism hMGU hk hf) hh)

/-- **`~N` is a unital congruence**: a congruence for the composition (`N` respects it,
`rootRetract_comp`), containing `PlainSiteEquivalent` (`rootRetract_congr`), with the canonical
identities as units (K1). -/
theorem kerN_unitalCongruence : UnitalCongruence hMGU (KerN hMGU) where
  symm e := PlainSiteEquivalent.symm e
  trans e e' := PlainSiteEquivalent.trans e e'
  comp_congr hf hf' hg hg' e₁ e₂ :=
    (rootRetract_comp hMGU hf hg).trans ((rootComp_congr hMGU e₁ e₂).trans
      (rootRetract_comp hMGU hf' hg').symm)
  of_same _ _ e := rootRetract_congr hMGU e
  ident_comp hf := kerN_ident_comp hMGU hf
  comp_ident hf := kerN_comp_ident hMGU hf

/-- **A unital congruence relates every morphism to `N` of it**: `N f = (e_A ; f) ; e_B`, and the
two unit laws remove the identities. -/
theorem rel_rootRetract {R : Formula → Formula → RawConstellation signature →
    RawConstellation signature → Prop} (hR : UnitalCongruence hMGU R) (hf : RootMor A B f) :
    R A B (rootRetract hMGU A B f) f :=
  hR.trans (hR.comp_ident (rootComp_isMorphism hMGU (rootIdent_isAdmissible A).morphism hf))
    (hR.ident_comp hf)

/-- **`~N` is contained in every unital congruence.** -/
theorem kerN_le {R : Formula → Formula → RawConstellation signature →
    RawConstellation signature → Prop} (hR : UnitalCongruence hMGU R) (hf : RootMor A B f)
    (hg : RootMor A B g) (h : KerN hMGU A B f g) : R A B f g :=
  hR.trans (hR.symm (rel_rootRetract hMGU hR hf))
    (hR.trans (hR.of_same (rootRetract_isAdmissible hMGU hf).morphism
      (rootRetract_isAdmissible hMGU hg).morphism h) (rel_rootRetract hMGU hR hg))

/-- **R2 step 3: `~N` is the least unital congruence** of the morphisms at the roots. -/
theorem kerN_least :
    UnitalCongruence hMGU (KerN hMGU) ∧
      ∀ (R : Formula → Formula → RawConstellation signature → RawConstellation signature → Prop),
        UnitalCongruence hMGU R → ∀ {A B : Formula} {f g : RawConstellation signature},
          RootMor A B f → RootMor A B g → KerN hMGU A B f g → R A B f g :=
  ⟨kerN_unitalCongruence hMGU, fun _ hR _ _ _ _ hf hg h => kerN_le hMGU hR hf hg h⟩

/-- **And it is K1's contextual equivalence.** -/
theorem kerN_iff_contextEquivalent (hf : RootMor A B f) (hf' : RootMor A B f') :
    KerN hMGU A B f f' ↔ ContextEquivalent hMGU A B f f' :=
  rootRetract_same_iff hMGU hf hf'

end Roots

/-! ## At the level of arrows -/

section Arrows

open ProbeNormalisation (norm norm_congr norm_wiredCut)
open ProbeMultiplicative (IsArrow)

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
  (norm_wiredCut hMGU hap hf hg).trans ((ProbeFrozenCut.comp_congr hMGU e₁ e₂).trans
    (norm_wiredCut hMGU hap hf' hg').symm)

end Arrows

end TranscendentalSyntax.MLL.ProbeResidual
