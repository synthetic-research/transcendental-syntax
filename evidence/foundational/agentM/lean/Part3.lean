import Probe.ErasedSeparation

namespace TranscendentalSyntax.MLL.ProbeLinear

open SourceStellar
open LocalisedStellar

open Classical

/-! ## Case 2: different class partitions, and M2.9 -/

section M29

variable {Θ : Placement} {Φ₁ Φ₂ : RawConstellation signature}

/-- **Case 2: different class partitions are separated** by a colour test of the research branch:
with `x` and `y` in one class of `Φ₂` and not of `Φ₁`, colour `x`'s class in `Φ₁` alone. Every
class of `Φ₁` is then one colour, and `Φ₁` fails; the class of `x` and `y` in `Φ₂` has both, and
`Φ₂` passes (`orthogonal_colourTreeTest_iff_split`). -/
theorem exists_test_of_pairPart (hΘ : PlacedApart Θ) (h₁ : SignTested Θ Φ₁)
    (h₂ : SignTested Θ Φ₂) {x y : StableSite} (h₂xy : pairPart (erasePlain Φ₂) x y)
    (h₁xy : ¬ pairPart (erasePlain Φ₁) x y) :
    ∃ T, Universe (placedSites Θ) T ∧ ¬ Orthogonal (placedSites Θ) T Φ₁ ∧
      Orthogonal (placedSites Θ) T Φ₂ := by
  obtain ⟨hv₁, -⟩ := variableSide_of_signTested hΘ h₁
  obtain ⟨hv₂, -⟩ := variableSide_of_signTested hΘ h₂
  obtain ⟨W, hW⟩ := SitePartition.exists_dualWitFamily Θ
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  obtain ⟨k₂, p, p', b, b', z₂, hx₂, hy₂⟩ := h₂xy
  obtain ⟨k, q, t, hk⟩ := hv₁.cover x (hv₂.side.rayRef_siteRay hx₂).2.1
  obtain ⟨z, rfl⟩ := hv₁.vars hk
  refine ⟨blank.disjointUnion (colourTree Θ W N (classColouring (erasePlain Φ₁) k z)),
    colourTreeTest_universe hΘ hW hN, ?_, ?_⟩
  · rw [orthogonal_colourTreeTest_iff_split hΘ hW hN h₁]
    exact not_split_classColouring hv₁ k z
  · rw [orthogonal_colourTreeTest_iff_split hΘ hW hN h₂]
    refine ⟨k₂, p, p', b, b', x, y, z₂, hx₂, hy₂, fun e => ?_⟩
    have cx : classColouring (erasePlain Φ₁) k z x = .left := classColouring_eq_left.mpr ⟨q, _, hk⟩
    obtain ⟨q', b'', hy₁⟩ := classColouring_eq_left.mp (e ▸ cx)
    exact h₁xy ⟨k, q, q', _, b'', z, hk, hy₁⟩

/-- **Two relations that differ differ at a pair.** -/
theorem exists_ne_of_rel_ne {R R' : StableSite → StableSite → Prop} (h : R ≠ R') :
    ∃ x y, (R' x y ∧ ¬ R x y) ∨ (R x y ∧ ¬ R' x y) := by
  refine Classical.byContradiction fun hn => h (funext fun x => funext fun y => propext ?_)
  constructor
  · intro hr
    exact Classical.byContradiction fun hr' => hn ⟨x, y, .inr ⟨hr, hr'⟩⟩
  · intro hr'
    exact Classical.byContradiction fun hr => hn ⟨x, y, .inl ⟨hr', hr⟩⟩

/-- **M2.9**: for a nonempty apart placement `Θ`, two sign-tested members of `Θ` are equal up to
`~E` exactly when every test in the universe of the leaves is orthogonal to both or to neither.
`(⇒)` is main's `orthogonal_erasedEquivalent_iff`. `(⇐)`: by Lemma 2.1 the members' erased forms,
G-nets, differ in their star partitions or in their class partitions; the first case has the test of
`exists_test_of_starPartition`, the second that of `exists_test_of_pairPart`. The hypothesis
`Θ ≠ []` follows from sign-testedness (`not_signTested_nil`); it is kept to state M2.9 as fixed. -/
theorem erasedEquivalent_iff_orthogonal (hΘ : PlacedApart Θ) (_hne : Θ ≠ [])
    (h₁ : SignTested Θ Φ₁) (h₂ : SignTested Θ Φ₂) :
    ErasedEquivalent Φ₁ Φ₂ ↔ ∀ T, Universe (placedSites Θ) T →
      (Orthogonal (placedSites Θ) T Φ₁ ↔ Orthogonal (placedSites Θ) T Φ₂) := by
  constructor
  · exact fun h T _ => orthogonal_erasedEquivalent_iff h _ T
  · intro hT
    refine Classical.byContradiction fun hE => ?_
    have hpc : ¬ (starPartition (erasePlain Φ₁) (placedSign Θ) =
        starPartition (erasePlain Φ₂) (placedSign Θ) ∧
          pairPart (erasePlain Φ₁) = pairPart (erasePlain Φ₂)) := fun hpc =>
      hE ((erasedEquivalent_erasePlain Φ₁).trans
        (((erasedEquivalent_iff_partitions (GNet.ofSignTested hΘ h₁)
          (GNet.ofSignTested hΘ h₂)).mpr hpc).trans (erasedEquivalent_erasePlain Φ₂).symm))
    by_cases hP : starPartition (erasePlain Φ₁) (placedSign Θ) =
        starPartition (erasePlain Φ₂) (placedSign Θ)
    · obtain ⟨x, y, H⟩ := exists_ne_of_rel_ne fun hC => hpc ⟨hP, hC⟩
      rcases H with ⟨h₂xy, h₁xy⟩ | ⟨h₁xy, h₂xy⟩
      · obtain ⟨T, hU, h₁T, h₂T⟩ := exists_test_of_pairPart hΘ h₁ h₂ h₂xy h₁xy
        exact h₁T ((hT T hU).mpr h₂T)
      · obtain ⟨T, hU, h₂T, h₁T⟩ := exists_test_of_pairPart hΘ h₂ h₁ h₁xy h₂xy
        exact h₂T ((hT T hU).mp h₁T)
    · obtain ⟨a, b, H⟩ := exists_ne_of_rel_ne hP
      rcases H with ⟨h₂ab, h₁ab⟩ | ⟨h₁ab, h₂ab⟩
      · obtain ⟨T, hU, h₁T, h₂T⟩ := exists_test_of_starPartition hΘ h₁ h₂ h₂ab h₁ab
        exact h₂T ((hT T hU).mp h₁T)
      · obtain ⟨T, hU, h₂T, h₁T⟩ := exists_test_of_starPartition hΘ h₂ h₁ h₁ab h₂ab
        exact h₁T ((hT T hU).mpr h₂T)

end M29

end TranscendentalSyntax.MLL.ProbeLinear
