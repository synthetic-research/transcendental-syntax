import Probe.CanonicalRetraction

/-!
# Probe (research only, #58 C3): what the canonical retraction forgets (K)

At the roots, for the retraction `N` (`rootRetract`, `Probe/CanonicalRetraction.lean`) of all
morphisms onto the category of the admissible ones (`Probe/AdmissibleCategory.lean`).

**The kernel** (K1, `rootRetract_same_iff`). For morphisms `f` and `f'` from `A` to `B`, `N f` and
`N f'` are the same exactly when `f` and `f'` are *contextually equivalent* (`ContextEquivalent`):
for all morphisms `k : X → A` and `h : B → Y`, the composites `(k ; f) ; h` and `(k ; f') ; h` are
the same. One way, `N f` can be replaced by `f` between two morphisms (`rootComp_rootRetract_comp`),
by the middle insertion at `A` and at `B` and associativity. The other way, `k` and `h` are the
canonical identities.
- One-sided forms: `e_A ; f` and `e_A ; f'` are the same exactly when `k ; f` and `k ; f'` are, for
  all `k` (`ident_comp_same_iff`), and dually at the output (`comp_ident_same_iff`).
- So `N f` is contextually equivalent to `f` (`contextEquivalent_rootRetract`), and it is the only
  admissible morphism that is, up to the equality (`same_rootRetract_of_contextEquivalent`).

**The contexts and the observation.** The contexts are the compositions with a two-formula morphism
on each side, at the roots, and the observation is the equality of morphisms, `PlainSiteEquivalent`.
No completeness is claimed for any other contexts (sequents with more formulas, tests) or for any
other observation (orthogonality, membership, the number of classes).

**The factorisation** (K2, `MapLaws`). Let a category be given by its laws (`CategoryLaws`), and let
`F` be a map of all morphisms to it that respects the typing, the equality and the composition, and
sends each canonical identity to the identity.
- `F f` is the same as `F (N f)` (`MapLaws.same_retract`). So `F` is its restriction to the
  admissible morphisms (`MapLaws.restrict`), after `N`.
- That is the only such factorisation: a map of the admissible morphisms that respects their
  equality, and which after `N` is the same as `F`, is the same as `F` on the admissible morphisms
  (`MapLaws.factor_unique`).
- Every map of the admissible morphisms to the category, after `N`, is such an `F`
  (`MapLaws.extend`).

The laws are up to the equality of the target, with no quotient. `hMGU` appears where the composites
do. Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without
units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)

/-! ## The kernel of the retraction (K1) -/

section Kernel

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B X Y : Formula} {f f' g h k : RawConstellation signature}

/-- **After any morphism**, the canonical identity can be removed at the input. -/
theorem rootComp_ident_comp (hk : IsMorphism X A (0, []) (1, []) k)
    (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootComp hMGU A k (rootComp hMGU A (rootIdent A) f))
      (rootComp hMGU A k f) :=
  (rootComp_assoc hMGU hk (rootIdent_isAdmissible A).morphism hf).symm.trans
    (rootComp_insert hMGU hk hf)

/-- **Between two morphisms**, `N f` can be replaced by `f`. -/
theorem rootComp_rootRetract_comp (hk : IsMorphism X A (0, []) (1, []) k)
    (hf : IsMorphism A B (0, []) (1, []) f) (hh : IsMorphism B Y (0, []) (1, []) h) :
    PlainSiteEquivalent (rootComp hMGU B (rootComp hMGU A k (rootRetract hMGU A B f)) h)
      (rootComp hMGU B (rootComp hMGU A k f) h) := by
  have hX := rootComp_isMorphism hMGU (rootIdent_isAdmissible A).morphism hf
  have e₁ := rootComp_assoc hMGU hk hX (rootIdent_isAdmissible B).morphism
  have e₂ := rootComp_insert hMGU (rootComp_isMorphism hMGU hk hX) hh
  exact (rootComp_congr hMGU e₁.symm (PlainSiteEquivalent.refl _)).trans
    (e₂.trans (rootComp_congr hMGU (rootComp_ident_comp hMGU hk hf) (PlainSiteEquivalent.refl _)))

/-- **Two-sided contextual equivalence** of `f` and `f'`, for the contexts that compose with a
morphism on each side, observed up to the equality of morphisms. -/
def ContextEquivalent (A B : Formula) (f f' : RawConstellation signature) : Prop :=
  ∀ (X Y : Formula) (k h : RawConstellation signature), IsMorphism X A (0, []) (1, []) k →
    IsMorphism B Y (0, []) (1, []) h →
      PlainSiteEquivalent (rootComp hMGU B (rootComp hMGU A k f) h)
        (rootComp hMGU B (rootComp hMGU A k f') h)

/-- **K1: the kernel of `N` is the two-sided contextual equivalence.** -/
theorem rootRetract_same_iff (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A B (0, []) (1, []) f') :
    PlainSiteEquivalent (rootRetract hMGU A B f) (rootRetract hMGU A B f') ↔
      ContextEquivalent hMGU A B f f' :=
  ⟨fun e _ _ _ _ hk hh => (rootComp_rootRetract_comp hMGU hk hf hh).symm.trans
      ((rootComp_congr hMGU (rootComp_congr hMGU (PlainSiteEquivalent.refl _) e)
        (PlainSiteEquivalent.refl _)).trans (rootComp_rootRetract_comp hMGU hk hf' hh)),
    fun e => e A B _ _ (rootIdent_isAdmissible A).morphism (rootIdent_isAdmissible B).morphism⟩

/-- **The one-sided form at the input**: `e_A ; f` and `e_A ; f'` are the same exactly when `k ; f`
and `k ; f'` are, for every morphism `k` into `A`. -/
theorem ident_comp_same_iff (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A B (0, []) (1, []) f') :
    PlainSiteEquivalent (rootComp hMGU A (rootIdent A) f) (rootComp hMGU A (rootIdent A) f') ↔
      ∀ (X : Formula) (k : RawConstellation signature), IsMorphism X A (0, []) (1, []) k →
        PlainSiteEquivalent (rootComp hMGU A k f) (rootComp hMGU A k f') :=
  ⟨fun e _ _ hk => (rootComp_ident_comp hMGU hk hf).symm.trans
      ((rootComp_congr hMGU (PlainSiteEquivalent.refl _) e).trans
        (rootComp_ident_comp hMGU hk hf')),
    fun e => e A _ (rootIdent_isAdmissible A).morphism⟩

/-- **The one-sided form at the output.** -/
theorem comp_ident_same_iff (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A B (0, []) (1, []) f') :
    PlainSiteEquivalent (rootComp hMGU B f (rootIdent B)) (rootComp hMGU B f' (rootIdent B)) ↔
      ∀ (Y : Formula) (h : RawConstellation signature), IsMorphism B Y (0, []) (1, []) h →
        PlainSiteEquivalent (rootComp hMGU B f h) (rootComp hMGU B f' h) :=
  ⟨fun e _ _ hh => (rootComp_insert hMGU hf hh).symm.trans
      ((rootComp_congr hMGU e (PlainSiteEquivalent.refl _)).trans (rootComp_insert hMGU hf' hh)),
    fun e => e B _ (rootIdent_isAdmissible B).morphism⟩

/-- **`N f` is contextually equivalent to `f`.** -/
theorem contextEquivalent_rootRetract (hf : IsMorphism A B (0, []) (1, []) f) :
    ContextEquivalent hMGU A B (rootRetract hMGU A B f) f :=
  fun _ _ _ _ hk hh => rootComp_rootRetract_comp hMGU hk hf hh

/-- **And it is the only admissible morphism that is**, up to the equality of morphisms. -/
theorem same_rootRetract_of_contextEquivalent (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsAdmissible A B (0, []) (1, []) g) (e : ContextEquivalent hMGU A B g f) :
    PlainSiteEquivalent g (rootRetract hMGU A B f) :=
  ((rootRetract_fixed_iff hMGU hg.morphism).mpr hg).symm.trans
    ((rootRetract_same_iff hMGU hg.morphism hf).mpr e)

end Kernel

/-! ## The factorisation through the retraction (K2) -/

section Factor

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Obj Arr : Type} {Hom : Obj → Obj → Arr → Prop} {Same : Arr → Arr → Prop}
  {comp : Obj → Arr → Arr → Arr} {ident : Obj → Arr} {O : Formula → Obj}
  {F G : Formula → Formula → RawConstellation signature → Arr}

/-- **A map of a class of morphisms**, at the roots, to a category given by its laws: it respects
the typing, the equality and the composition, and sends the canonical identities to the identities.
The class is all morphisms, or the admissible ones. -/
structure MapLaws (Class : Formula → Formula → RawConstellation signature → Prop)
    (Hom : Obj → Obj → Arr → Prop) (Same : Arr → Arr → Prop) (comp : Obj → Arr → Arr → Arr)
    (ident : Obj → Arr) (O : Formula → Obj)
    (F : Formula → Formula → RawConstellation signature → Arr) : Prop where
  typing : ∀ {A B f}, Class A B f → Hom (O A) (O B) (F A B f)
  congr : ∀ {A B f f'}, Class A B f → Class A B f' → PlainSiteEquivalent f f' →
    Same (F A B f) (F A B f')
  respects_comp : ∀ {A B C f g}, Class A B f → Class B C g →
    Same (F A C (rootComp hMGU B f g)) (comp (O B) (F A B f) (F B C g))
  respects_ident : ∀ B, Same (F B B (rootIdent B)) (ident (O B))

/-- The class of all morphisms at the roots. -/
abbrev AllArrows : Formula → Formula → RawConstellation signature → Prop :=
  fun A B f => IsMorphism A B (0, []) (1, []) f

/-- The class of the admissible morphisms at the roots. -/
abbrev AdmissibleArrows : Formula → Formula → RawConstellation signature → Prop :=
  fun A B f => IsAdmissible A B (0, []) (1, []) f

/-- **K2: a map of all morphisms to a category does not distinguish `f` from `N f`**: it is its
restriction to the admissible morphisms, after `N`. -/
theorem MapLaws.same_retract (L : CategoryLaws Hom Same comp ident)
    (M : MapLaws hMGU AllArrows Hom Same comp ident O F) {A B : Formula}
    {f : RawConstellation signature} (hf : AllArrows A B f) :
    Same (F A B (rootRetract hMGU A B f)) (F A B f) := by
  have hA := (rootIdent_isAdmissible A).morphism
  have hB := (rootIdent_isAdmissible B).morphism
  have hX := rootComp_isMorphism hMGU hA hf
  have e₁ := L.trans (M.respects_comp hA hf)
    (L.trans (L.comp_congr (M.respects_ident A) (L.refl _)) (L.ident_comp (M.typing hf)))
  exact L.trans (M.respects_comp hX hB)
    (L.trans (L.comp_congr e₁ (M.respects_ident B)) (L.comp_ident (M.typing hf)))

/-- **The restriction to the admissible morphisms** of a map of all morphisms. -/
theorem MapLaws.restrict (M : MapLaws hMGU AllArrows Hom Same comp ident O F) :
    MapLaws hMGU AdmissibleArrows Hom Same comp ident O F where
  typing hf := M.typing hf.morphism
  congr hf hf' e := M.congr hf.morphism hf'.morphism e
  respects_comp hf hg := M.respects_comp hf.morphism hg.morphism
  respects_ident B := M.respects_ident B

/-- **The factorisation is unique**: a map of the admissible morphisms that respects their equality,
and which, after `N`, is the same as `F` on all morphisms, is the same as `F` on the admissible
ones. -/
theorem MapLaws.factor_unique (L : CategoryLaws Hom Same comp ident)
    (hG : ∀ {A B f f'}, AdmissibleArrows A B f → AdmissibleArrows A B f' →
      PlainSiteEquivalent f f' → Same (G A B f) (G A B f'))
    (e : ∀ {A B f}, AllArrows A B f → Same (G A B (rootRetract hMGU A B f)) (F A B f))
    {A B : Formula} {f : RawConstellation signature} (hf : AdmissibleArrows A B f) :
    Same (G A B f) (F A B f) :=
  L.trans (hG hf (rootRetract_isAdmissible hMGU hf.morphism)
    ((rootRetract_fixed_iff hMGU hf.morphism).mpr hf).symm) (e hf.morphism)

/-- **And every map of the admissible morphisms factors so**: after `N`, it is a map of all
morphisms. -/
theorem MapLaws.extend (L : CategoryLaws Hom Same comp ident)
    (M : MapLaws hMGU AdmissibleArrows Hom Same comp ident O G) :
    MapLaws hMGU AllArrows Hom Same comp ident O
      (fun A B f => G A B (rootRetract hMGU A B f)) where
  typing hf := M.typing (rootRetract_isAdmissible hMGU hf)
  congr hf hf' e := M.congr (rootRetract_isAdmissible hMGU hf) (rootRetract_isAdmissible hMGU hf')
    (rootRetract_congr hMGU e)
  respects_comp hf hg := L.trans
    (M.congr (rootRetract_isAdmissible hMGU (rootComp_isMorphism hMGU hf hg))
      (rootComp_mem hMGU (rootRetract_isAdmissible hMGU hf) (rootRetract_isAdmissible hMGU hg))
      (rootRetract_comp hMGU hf hg))
    (M.respects_comp (rootRetract_isAdmissible hMGU hf) (rootRetract_isAdmissible hMGU hg))
  respects_ident B := L.trans
    (M.congr (rootRetract_isAdmissible hMGU (rootIdent_isAdmissible B).morphism)
      (rootIdent_isAdmissible B)
      ((rootRetract_fixed_iff hMGU (rootIdent_isAdmissible B).morphism).mpr
        (rootIdent_isAdmissible B)))
    (M.respects_ident B)

end Factor

end TranscendentalSyntax.MLL.ProbeFrozenCut
