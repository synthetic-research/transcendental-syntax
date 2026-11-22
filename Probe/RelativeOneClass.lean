import TranscendentalSyntax.LocatedStrictMLL

/-!
# Probe: `StrictOne` is already a relative behaviour, and associativity without an empty test

Study probe for #58's C3 MLL-laws question; not library code.

1. `StrictOne Γ` is the orthogonal of the located switching tests relative to `𝒰_L`, for ES2022's
   `⊥^1` counting classes (`OrthogonalOneClasses`), so it is a behaviour relative to `𝒰_L`
   and equals its own bi-orthogonal: candidate (a)'s "closing" is free.
2. The inner-closure step of #288's associativity, `(X ⊙ W^⊥⊥)^⊥ = (X ⊙ W)^⊥`, with the empty
   test replaced by: `W` nonempty, and `O X (Y ⊎ Z) → U (X ⊎ Y)` (the universe is closed under
   the sub-unions that a related pair contains). Then associativity of the relative tensor for
   such a relation, with nonempty pre-tensors in place of `∅ ∈ A, B, C`.
3. The relative one-class relation `O¹_L X Y := X ⊎ Y ∈ 𝒰_L ∧ SingleClass (X ⊎ Y)` is symmetric,
   presentation invariant and union invariant; `∅` is not related to `∅`.
-/

namespace TranscendentalSyntax.MLL.Probe

open SourceStellar

/-! ## 1. `StrictOne` as a relative behaviour -/

/-- The located switching tests of `⊢ Γ`, as a pre-behaviour. -/
def Tests (Γ : List Formula) : PreBehaviour signature := fun T => ∃ ϕ, T = switchingTest Γ ϕ

abbrev UL (Γ : List Formula) : PreBehaviour signature :=
  stableLocations.LinearAt selectStable (leafSites Γ)

theorem orthogonalOneClasses_symm {X Y : RawConstellation signature}
    (h : OrthogonalOneClasses selectStable X Y) : OrthogonalOneClasses selectStable Y X :=
  RawConstellation.SingleClass.of_presentationEquiv (RawConstellation.disjointUnion_comm X Y) h

/-- **`StrictOne Γ = Tests(⊢ Γ)^{⊥¹}` relative to `𝒰_L`.** -/
theorem strictOne_eq_orthogonalIn (Γ : List Formula) :
    StrictOne Γ = PreBehaviour.orthogonalIn (UL Γ) (OrthogonalOneClasses selectStable) (Tests Γ) :=
  funext fun _ => propext
    ⟨fun ⟨hV, h⟩ => ⟨hV, fun _ ⟨ϕ, hT⟩ => hT ▸ orthogonalOneClasses_symm (h ϕ)⟩,
      fun ⟨hV, h⟩ => ⟨hV, fun ϕ => orthogonalOneClasses_symm (h _ ⟨ϕ, rfl⟩)⟩⟩

/-- **`StrictOne Γ` is a behaviour relative to `𝒰_L`**, for `⊥^1` counting classes. -/
theorem strictOne_isBehaviourIn (Γ : List Formula) :
    PreBehaviour.IsBehaviourIn (UL Γ) (OrthogonalOneClasses selectStable) (StrictOne Γ) :=
  ⟨Tests Γ, fun _ ⟨ϕ, hT⟩ => hT ▸ switchingTest_linearAt Γ ϕ, strictOne_eq_orthogonalIn Γ⟩

/-- **And its own bi-orthogonal**: closing `Tests^{⊥¹}` adds nothing. -/
theorem strictOne_biorthogonal (Γ : List Formula) :
    StrictOne Γ = PreBehaviour.orthogonalIn (UL Γ) (OrthogonalOneClasses selectStable)
      (PreBehaviour.orthogonalIn (UL Γ) (OrthogonalOneClasses selectStable) (StrictOne Γ)) :=
  (PreBehaviour.isBehaviourIn_iff (fun _ _ => orthogonalOneClasses_symm) _).mp
    (strictOne_isBehaviourIn Γ)

/-! ## 2. Inner closure and associativity without an empty test -/

section Generic

variable {σ : Signature} {U : PreBehaviour σ} {O : RawConstellation σ → RawConstellation σ → Prop}

/-- **Inner closure from nonemptiness and sub-union closure**: `(X ⊙ W^⊥⊥)^⊥ = (X ⊙ W)^⊥`
relative to `U`, for a symmetric, union-invariant relation whose related pairs have their
sub-unions in `U`, and a nonempty `W` in `U`. No member of `W` need present `∅`. -/
theorem orthogonalIn_pretensor_biorthogonalIn_of_nonempty (hS : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ)
    (hunion : UnionInvariant O) (hdown : ∀ X Y Z, O X (Y.disjointUnion Z) → U (X.disjointUnion Y))
    {X W : PreBehaviour σ} (hWU : ∀ Φ, W Φ → U Φ) (hW : ∃ w, W w) :
    PreBehaviour.orthogonalIn U O
        (X.pretensor (PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O W))) =
      PreBehaviour.orthogonalIn U O (X.pretensor W) := by
  funext Φ
  refine propext ⟨PreBehaviour.orthogonalIn_antitone ?_ Φ, ?_⟩
  · rintro _ ⟨x, w, hx, hw, rfl⟩
    exact ⟨x, w, hx, PreBehaviour.subset_biorthogonalIn hS hWU w hw, rfl⟩
  · rintro ⟨hΦ, h⟩
    refine ⟨hΦ, ?_⟩
    rintro _ ⟨x, w', hx, hw', rfl⟩
    obtain ⟨w, hw⟩ := hW
    have hxw : ∀ w, W w → O (Φ.disjointUnion x) w := fun w hw =>
      (hunion Φ x w).mpr (hS _ _ (h _ ⟨x, w, hx, hw, rfl⟩))
    have hperp : PreBehaviour.orthogonalIn U O W (Φ.disjointUnion x) :=
      ⟨hdown Φ x w ((hunion Φ x w).mp (hxw w hw)), fun w hw => hS _ _ (hxw w hw)⟩
    exact hS _ _ ((hunion Φ x w').mp (hw'.2 _ hperp))

/-- **Associativity of the relative tensor without an empty test**: for a symmetric,
presentation- and union-invariant relation with sub-union closure, and nonempty pre-tensors
`A ⊙ B`, `B ⊙ C` lying in `U`. -/
theorem tensorIn_assoc_of_nonempty (hS : ∀ Φ Ψ, O Φ Ψ → O Ψ Φ) (hO : PresentationInvariant O)
    (hunion : UnionInvariant O) (hdown : ∀ X Y Z, O X (Y.disjointUnion Z) → U (X.disjointUnion Y))
    {A B C : PreBehaviour σ} (hAB : ∀ Φ, A.pretensor B Φ → U Φ) (hBC : ∀ Φ, B.pretensor C Φ → U Φ)
    (hAB' : ∃ w, A.pretensor B w) (hBC' : ∃ w, B.pretensor C w) :
    PreBehaviour.tensorIn U O A (PreBehaviour.tensorIn U O B C) =
      PreBehaviour.tensorIn U O (PreBehaviour.tensorIn U O A B) C := by
  unfold PreBehaviour.tensorIn
  rw [orthogonalIn_pretensor_biorthogonalIn_of_nonempty hS hunion hdown hBC hBC',
    PreBehaviour.orthogonalIn_pretensor_comm hO
      (PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O (A.pretensor B))) C,
    orthogonalIn_pretensor_biorthogonalIn_of_nonempty hS hunion hdown hAB hAB',
    PreBehaviour.orthogonalIn_pretensor_comm hO C (A.pretensor B),
    PreBehaviour.orthogonalIn_pretensor_assoc hO]

end Generic

/-! ## 3. The relative one-class relation on `𝒰_L` -/

/-- **`O¹_L`**: the union lies in `𝒰_L` and has exactly one correct saturated class. -/
def OneAt (L : StableSite → Prop) (X Y : RawConstellation signature) : Prop :=
  stableLocations.LinearAt selectStable L (X.disjointUnion Y) ∧
    (X.disjointUnion Y).SingleClass selectStable

theorem linearAt_congr {L : StableSite → Prop} {X Y : RawConstellation signature}
    (e : X.PresentationEquiv Y) (h : stableLocations.LinearAt selectStable L X) :
    stableLocations.LinearAt selectStable L Y :=
  ⟨((baseUniverse_linearConstellations selectStable).congr e).mp h.1,
    Locations.LocatedAt.of_presentationEquiv e h.2⟩

theorem oneAt_symm {L : StableSite → Prop} {X Y : RawConstellation signature} (h : OneAt L X Y) :
    OneAt L Y X :=
  ⟨linearAt_congr (RawConstellation.disjointUnion_comm X Y) h.1,
    RawConstellation.SingleClass.of_presentationEquiv (RawConstellation.disjointUnion_comm X Y) h.2⟩

theorem presentationInvariant_oneAt (L : StableSite → Prop) : PresentationInvariant (OneAt L) :=
  fun e Ψ =>
    ⟨fun h => ⟨linearAt_congr (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)) h.1,
        RawConstellation.SingleClass.of_presentationEquiv
          (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)) h.2⟩,
      fun h => ⟨linearAt_congr (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)).symm h.1,
        RawConstellation.SingleClass.of_presentationEquiv
          (e.disjointUnion (RawConstellation.PresentationEquiv.refl Ψ)).symm h.2⟩⟩

theorem unionInvariant_oneAt (L : StableSite → Prop) : UnionInvariant (OneAt L) := fun X Y Z =>
  ⟨fun h => ⟨linearAt_congr (RawConstellation.disjointUnion_assoc X Y Z) h.1,
      RawConstellation.SingleClass.of_presentationEquiv (RawConstellation.disjointUnion_assoc X Y Z) h.2⟩,
    fun h => ⟨linearAt_congr (RawConstellation.disjointUnion_assoc X Y Z).symm h.1,
      RawConstellation.SingleClass.of_presentationEquiv
        (RawConstellation.disjointUnion_assoc X Y Z).symm h.2⟩⟩

/-- **`∅` is not `O¹_L`-related to `∅`**: no empty test, so `O¹_L` has no pole (#334). -/
theorem not_oneAt_empty (L : StableSite → Prop) :
    ¬ OneAt L (emptyConstellation signature) (emptyConstellation signature) := fun h => by
  obtain ⟨d, -⟩ := RawConstellation.SingleClass.of_presentationEquiv
    (RawConstellation.disjointUnion_empty_right _) h.2
  exact not_class_empty _ d

end TranscendentalSyntax.MLL.Probe

#print axioms TranscendentalSyntax.MLL.Probe.strictOne_biorthogonal
#print axioms TranscendentalSyntax.MLL.Probe.tensorIn_assoc_of_nonempty
#print axioms TranscendentalSyntax.MLL.Probe.unionInvariant_oneAt
#print axioms TranscendentalSyntax.MLL.Probe.not_oneAt_empty
