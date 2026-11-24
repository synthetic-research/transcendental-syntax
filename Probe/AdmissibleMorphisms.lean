import Probe.NoIdentity

/-!
# Probe (research only, #58 C3): admissible morphisms are closed under composition (I1)

**The notion** (`AdmissibleAt`, `IsAdmissible`). A morphism `f : A → B` is *admissible* when, at
each leaf of its input `A^⊥` and of its output `B`, it has the designated ray, of the members' sign,
and no active ray of the other sign, the tests'. Plain rays are allowed. The condition says which
signs the active rays have at each leaf, and nothing about their number, their payloads or their
stars. It is not the `Admissible` of the composites of
`TranscendentalSyntax/LocatedComposition.lean`.

The definition is by the leaf routes of the formulas, as for `leafCoverage`, so it does not depend
on the addresses. In other terms:
- by the *sign profile* (`signProfile C w Φ`): the leaf routes of `C`, each with the signs of the
  active rays of `Φ` at the leaf. `Φ` is admissible at `C` exactly when its profile is the
  designated one (`admissibleAt_iff_signProfile`). `leafCoverage` is the part of the profile with
  the members' signs (`leafCoverage_iff_signProfile`);
- by the signs of the placement (`isAdmissible_iff_placedSign`): at each site `ℓ` of `⊢ A^⊥, B`, `f`
  has an active ray of sign `s` exactly when `s` is `placedSign … ℓ`.

It respects the equality of morphisms (`IsAdmissible.congr`) and relocations
(`IsAdmissible.relocate`).

**The closure** (`IsAdmissible.comp`). For admissible `f : A → B` and `g : B → C`, the wired
composite `A → C` is admissible. It is X1 for each sign (`signProfile_output`, `signProfile_input`),
with no further argument on the execution: at the leaves of `C` the composite has active rays of the
signs that `g` has, and at those of `A^⊥` of the signs that `f` has. In particular the composite has
a ray of the tests' sign at a leaf of `C` exactly when `g` has one there. More precisely
(`isAdmissible_wiredCut_iff`), the composite of two morphisms is admissible exactly when the first
is admissible at its input and the second at its output. Nothing is needed at the interface `B`.

`hMGU` appears through the composite only. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (litNeg)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves)

/-! ## The sign profile of a formula -/

section Profile

variable {C : Formula} {w w' : SequentVertex} {Φ Φ' : RawConstellation signature}

/-- **The leaf sites of a formula** are the addresses of its leaf routes. -/
theorem formulaSites_iff_route : ∀ (C : Formula) (w : SequentVertex) {ℓ : StableSite},
    formulaSites C w ℓ ↔ ∃ π ∈ C.leafRoutes, ℓ = .address (w.1, w.2 ++ π)
  | .atom _, w, ℓ => ⟨fun (h : ℓ = _) => ⟨[], List.mem_singleton.mpr rfl, by simpa using h⟩,
      fun ⟨π, hπ, e⟩ => by
        rw [List.mem_singleton.mp hπ] at e
        show ℓ = _
        simpa using e⟩
  | .negAtom _, w, ℓ => ⟨fun (h : ℓ = _) => ⟨[], List.mem_singleton.mpr rfl, by simpa using h⟩,
      fun ⟨π, hπ, e⟩ => by
        rw [List.mem_singleton.mp hπ] at e
        show ℓ = _
        simpa using e⟩
  | .tensor a b, w, ℓ => by
      show (formulaSites a _ ℓ ∨ formulaSites b _ ℓ) ↔ _
      rw [formulaSites_iff_route a, formulaSites_iff_route b]
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨π, hπ, e⟩ | ⟨π, hπ, e⟩)
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, by simpa [child] using e⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, by simpa [child] using e⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, e⟩
        · exact .inl ⟨π', hπ', by simpa [child] using e⟩
        · exact .inr ⟨π', hπ', by simpa [child] using e⟩
  | .par a b, w, ℓ => by
      show (formulaSites a _ ℓ ∨ formulaSites b _ ℓ) ↔ _
      rw [formulaSites_iff_route a, formulaSites_iff_route b]
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨π, hπ, e⟩ | ⟨π, hπ, e⟩)
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, by simpa [child] using e⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, by simpa [child] using e⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, e⟩
        · exact .inl ⟨π', hπ', by simpa [child] using e⟩
        · exact .inr ⟨π', hπ', by simpa [child] using e⟩

/-- **The sign profile** of the formula `C` at `w` in `Φ`: the leaf routes of `C`, each with the
signs of the active rays of `Φ` at the leaf. A relation between routes of `C` and signs, so
independent of the address. -/
def signProfile (C : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    List Branch → Bool → Prop :=
  fun π s => π ∈ C.leafRoutes ∧ HasSiteRay Φ s (.address (w.1, w.2 ++ π))

/-- **The coverage is the part of the profile with the members' signs.** -/
theorem leafCoverage_iff_signProfile {π : List Branch} :
    leafCoverage C w Φ π ↔ signProfile C w Φ π (!litNeg C π) := Iff.rfl

/-- **The sign profile respects the equality of morphisms.** -/
theorem signProfile_plainSite (h : PlainSiteEquivalent Φ Φ') :
    signProfile C w Φ = signProfile C w Φ' :=
  funext fun _ => funext fun _ => propext (and_congr_right fun _ => hasSiteRay_plainSite h)

/-- **The sign profile does not see a relocation of the formula's subtree.** -/
theorem signProfile_relocate {ρ : SiteRelocation} {S : StableSite → Prop} (hΦ : Located S Φ)
    (hρ : ρ.MovesBelow w w') : signProfile C w' (ρ.relocate Φ) = signProfile C w Φ :=
  funext fun π => funext fun _ => propext (and_congr_right fun _ => by
    rw [← hρ π]
    exact hasSiteRay_relocate ρ hΦ)

end Profile

/-! ## The sign profile of a composite (X1, for both signs) -/

section Composite

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a b b' c : SequentVertex} {f g : RawConstellation signature}

/-- **X1, the output, for each sign**: at the leaves of `C`, the composite `A → C` of `f : A → B`
and `g : B → C` has rays of the signs that `g` has. -/
theorem signProfile_output (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    signProfile C c (wiredCut hMGU B b b' f g) = signProfile C c g := by
  have hap' : PlacedApart ((B, b) :: (B, b') :: ([(A.dual, a)] ++ [(C, c)])) :=
    placedApart_of_snd_perm hap
      ((List.Perm.swap b a [b', c]).trans ((List.Perm.swap b' a [c]).cons b))
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  exact funext fun π => funext fun _ => propext (and_congr_right fun hπ =>
    hasSiteRay_wiredCut_right hMGU hap' hf' hg.mem
      ⟨(C, c), List.mem_singleton.mpr rfl, formulaSites_of_route C c hπ⟩)

/-- **X1, the input, for each sign**: at the leaves of `A^⊥`, it has rays of the signs that `f`
has. -/
theorem signProfile_input (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    signProfile A.dual a (wiredCut hMGU B b b' f g) = signProfile A.dual a f := by
  have hap' : PlacedApart ((B, b) :: (B, b') :: ([(A.dual, a)] ++ [(C, c)])) :=
    placedApart_of_snd_perm hap
      ((List.Perm.swap b a [b', c]).trans ((List.Perm.swap b' a [c]).cons b))
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  exact funext fun π => funext fun _ => propext (and_congr_right fun hπ =>
    hasSiteRay_wiredCut_left hMGU hap' hf' hg.mem
      ⟨(A.dual, a), List.mem_singleton.mpr rfl, formulaSites_of_route A.dual a hπ⟩)

end Composite

/-! ## Admissibility at a formula -/

section At

variable {C : Formula} {w w' : SequentVertex} {Φ Φ' : RawConstellation signature}

/-- **The designated profile** of `C`: at each leaf, the members' sign, and it only. -/
def designatedProfile (C : Formula) : List Branch → Bool → Prop :=
  fun π s => π ∈ C.leafRoutes ∧ s = !litNeg C π

/-- **`Φ` is admissible at the formula `C` at `w`**: it has the designated ray, of the members'
sign, at every leaf of `C`, and no active ray of the other sign, the tests', at any. Plain rays are
allowed, and nothing is said about the number of rays. -/
structure AdmissibleAt (C : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    Prop where
  /-- Every leaf has its designated ray. -/
  complete : ∀ π ∈ C.leafRoutes, leafCoverage C w Φ π
  /-- No leaf has an active ray of the tests' sign. -/
  rightSigns : ∀ π ∈ C.leafRoutes, ¬ HasSiteRay Φ (litNeg C π) (.address (w.1, w.2 ++ π))

/-- **Admissible means that the sign profile is the designated one.** -/
theorem admissibleAt_iff_signProfile :
    AdmissibleAt C w Φ ↔ signProfile C w Φ = designatedProfile C := by
  constructor
  · intro h
    refine funext fun π => funext fun s => propext (and_congr_right fun hπ => ⟨fun hs => ?_, ?_⟩)
    · exact Bool.eq_not.mpr fun e => h.rightSigns π hπ (e ▸ hs)
    · rintro rfl
      exact (h.complete π hπ).2
  · intro h
    have key : ∀ π s, signProfile C w Φ π s ↔ designatedProfile C π s := fun π s => by rw [h]
    exact ⟨fun π hπ => (key π _).mpr ⟨hπ, rfl⟩,
      fun π hπ hs => Bool.eq_not.mp ((key π _).mp ⟨hπ, hs⟩).2 rfl⟩

/-- **In terms of the sites**: at each leaf site of `C`, `Φ` has active rays of the leaf's sign, and
of no other. -/
theorem admissibleAt_iff_leafSign :
    AdmissibleAt C w Φ ↔
      ∀ ℓ, formulaSites C w ℓ → ∀ s, (HasSiteRay Φ s ℓ ↔ s = leafSign C w ℓ) := by
  rw [admissibleAt_iff_signProfile]
  constructor
  · intro h ℓ hℓ s
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route C w).mp hℓ
    rw [leafSign_route C w hπ]
    have key : signProfile C w Φ π s ↔ designatedProfile C π s := by rw [h]
    exact ⟨fun hs => (key.mp ⟨hπ, hs⟩).2, fun hs => (key.mpr ⟨hπ, hs⟩).2⟩
  · intro h
    refine funext fun π => funext fun s => propext (and_congr_right fun hπ => ?_)
    rw [h _ (formulaSites_of_route C w hπ) s, leafSign_route C w hπ]

/-- **Admissibility respects the equality of morphisms.** -/
theorem admissibleAt_plainSite (h : PlainSiteEquivalent Φ Φ') :
    AdmissibleAt C w Φ ↔ AdmissibleAt C w Φ' := by
  rw [admissibleAt_iff_signProfile, admissibleAt_iff_signProfile, signProfile_plainSite h]

/-- **Admissibility does not see a relocation of the formula's subtree.** -/
theorem admissibleAt_relocate {ρ : SiteRelocation} {S : StableSite → Prop} (hΦ : Located S Φ)
    (hρ : ρ.MovesBelow w w') : AdmissibleAt C w' (ρ.relocate Φ) ↔ AdmissibleAt C w Φ := by
  rw [admissibleAt_iff_signProfile, admissibleAt_iff_signProfile, signProfile_relocate hΦ hρ]

end At

/-! ## Admissible morphisms, and their composition (I1) -/

section Morphisms

variable {A B C : Formula} {a b b' c a₁ b₁ : SequentVertex} {f f' g : RawConstellation signature}

/-- **An admissible morphism** `A → B`: a morphism that is admissible at its input `A^⊥` and at its
output `B`. -/
structure IsAdmissible (A B : Formula) (a b : SequentVertex)
    (f : RawConstellation signature) : Prop where
  morphism : IsMorphism A B a b f
  input : AdmissibleAt A.dual a f
  output : AdmissibleAt B b f

/-- **In terms of the placement's signs**: at each site of `⊢ A^⊥, B`, an admissible morphism has
active rays of the members' sign, and of no other. -/
theorem isAdmissible_iff_placedSign :
    IsAdmissible A B a b f ↔ IsMorphism A B a b f ∧
      ∀ ℓ, placedSites [(A.dual, a), (B, b)] ℓ →
        ∀ s, (HasSiteRay f s ℓ ↔ s = placedSign [(A.dual, a), (B, b)] ℓ) := by
  constructor
  · rintro ⟨hf, hi, ho⟩
    refine ⟨hf, fun ℓ ⟨d, hd, hℓ⟩ s => ?_⟩
    rw [placedSign_eq_leafSign hf.apart hd hℓ]
    rcases List.mem_cons.mp hd with rfl | hd
    · exact admissibleAt_iff_leafSign.mp hi ℓ hℓ s
    · rw [List.mem_singleton] at hd
      subst hd
      exact admissibleAt_iff_leafSign.mp ho ℓ hℓ s
  · rintro ⟨hf, h⟩
    refine ⟨hf, admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => ?_,
      admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => ?_⟩
    · have hd : ((A.dual, a) : Formula × SequentVertex) ∈ [(A.dual, a), (B, b)] :=
        List.mem_cons_self
      rw [h ℓ ⟨_, hd, hℓ⟩ s, placedSign_eq_leafSign hf.apart hd hℓ]
    · have hd : ((B, b) : Formula × SequentVertex) ∈ [(A.dual, a), (B, b)] :=
        List.mem_cons_of_mem _ List.mem_cons_self
      rw [h ℓ ⟨_, hd, hℓ⟩ s, placedSign_eq_leafSign hf.apart hd hℓ]

/-- **Being admissible respects the equality of morphisms.** -/
theorem IsAdmissible.congr (h : PlainSiteEquivalent f f') :
    IsAdmissible A B a b f ↔ IsAdmissible A B a b f' :=
  ⟨fun hf => ⟨(IsMorphism.congr h).mp hf.morphism, (admissibleAt_plainSite h).mp hf.input,
      (admissibleAt_plainSite h).mp hf.output⟩,
    fun hf => ⟨(IsMorphism.congr h).mpr hf.morphism, (admissibleAt_plainSite h).mpr hf.input,
      (admissibleAt_plainSite h).mpr hf.output⟩⟩

/-- **And relocations.** -/
theorem IsAdmissible.relocate {ρ : SiteRelocation}
    (h : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a₁), (B, b₁)]) (hf : IsAdmissible A B a b f) :
    IsAdmissible A B a₁ b₁ (ρ.relocate f) where
  morphism := ⟨h.placedApart hf.morphism.apart, h.placed_iff.mpr hf.morphism.mem⟩
  input := (admissibleAt_relocate hf.morphism.mem.1.2 (movesBelow_of_moves_pair h).1).mpr hf.input
  output := (admissibleAt_relocate hf.morphism.mem.1.2 (movesBelow_of_moves_pair h).2).mpr hf.output

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The composite is admissible at its output exactly when the second morphism is.** -/
theorem admissibleAt_output (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    AdmissibleAt C c (wiredCut hMGU B b b' f g) ↔ AdmissibleAt C c g := by
  rw [admissibleAt_iff_signProfile, admissibleAt_iff_signProfile,
    signProfile_output hMGU hap hf hg]

/-- **And at its input exactly when the first is.** -/
theorem admissibleAt_input (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    AdmissibleAt A.dual a (wiredCut hMGU B b b' f g) ↔ AdmissibleAt A.dual a f := by
  rw [admissibleAt_iff_signProfile, admissibleAt_iff_signProfile, signProfile_input hMGU hap hf hg]

/-- **The composite is admissible exactly when the first morphism is at its input and the second at
its output.** Nothing is needed at the interface `B`. -/
theorem isAdmissible_wiredCut_iff (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    IsAdmissible A C a c (wiredCut hMGU B b b' f g) ↔
      AdmissibleAt A.dual a f ∧ AdmissibleAt C c g :=
  ⟨fun h => ⟨(admissibleAt_input hMGU hap hf hg).mp h.input,
      (admissibleAt_output hMGU hap hf hg).mp h.output⟩,
    fun h => ⟨comp_closure hMGU hap hf hg, (admissibleAt_input hMGU hap hf hg).mpr h.1,
      (admissibleAt_output hMGU hap hf hg).mpr h.2⟩⟩

/-- **I1: the admissible morphisms are closed under composition.** -/
theorem IsAdmissible.comp (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsAdmissible A B a b f) (hg : IsAdmissible B C b' c g) :
    IsAdmissible A C a c (wiredCut hMGU B b b' f g) :=
  (isAdmissible_wiredCut_iff hMGU hap hf.morphism hg.morphism).mpr ⟨hf.input, hg.output⟩

end Morphisms

end TranscendentalSyntax.MLL.ProbeFrozenCut
