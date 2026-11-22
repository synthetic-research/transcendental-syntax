import Calibration.MismatchedLiteralExamples
import TranscendentalSyntax.LocatedStrictMLL
import TranscendentalSyntax.Certifiability
import TranscendentalSyntax.SplittingTensor

/-!
# Probe: the located completeness theorems for proof-like constellations (study, not for merge)

Checked with `lake env lean`. A reconstruction (#58's evidence label 6) in #292's linear base at
the stable sites, counting classes. See `c3-proof-like-completeness-study.md`.

- `typed_candidate_false`: an MLL-provable `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` whose crossed linking's
  vehicle is in `⟦⊢ Γ⟧` over `oneRayBasis` and in `StrictOne Γ`, with no derivation of `⊢ Γ`
  having that linking up to orientation and order.
- `Lx_strictOne_p`, `Lx_untyped_p`: `StrictOne` accepts a linking joining `X₀` to `X₀`.
- `Γm_not_provable`, `Γm_strictOne`: #318's `⊢ X₀, X₁^⊥` has no derivation of #321's calculus,
  yet `ξ` is in `StrictOne`.
- `located_6_11_certifiable`, `located_6_14_certifiable`, `located_6_14_typed`: the true forms.

Not claimed: ES2022 Def 6.9, Thms 6.11 or 6.14 as printed; vehicle-level non-typability (that a
presentation of the crossed vehicle determines the linking up to `LinkEquiv` is by hand); polarity
blindness of `⟦⊢ Γ⟧`.
-/

namespace TranscendentalSyntax.MLL.ProofLikeCompletenessProbe

open SourceStellar ProofLikeStructure LocatedStructuralCompletenessExamples

/-! ## A provable sequent with an accepted crossed linking -/

/-- `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`. -/
def Γx : List Formula := [.tensor (.atom 0) (.atom 1), .par (.negAtom 0) (.negAtom 1)]

def a : SequentVertex := (0, [.left])
def b : SequentVertex := (0, [.right])
def c : SequentVertex := (1, [.left])
def d : SequentVertex := (1, [.right])

/-- The typed (η) linking: `X₀–X₀^⊥`, `X₁–X₁^⊥`. -/
def Lη : Links := [(a, c), (b, d)]
/-- The crossed linking: `X₀–X₁^⊥`, `X₁–X₀^⊥`. -/
def Lx : Links := [(a, d), (b, c)]

theorem Lη_linking : IsLinking Γx Lη := by unfold IsLinking; decide
theorem Lx_linking : IsLinking Γx Lx := by unfold IsLinking; decide

theorem Lη_joinsDual : JoinsDual Γx Lη := by
  intro e he
  simp only [Lη, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨.atom 0, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.atom 1, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

theorem Lη_correctMLL : (structureOf Γx Lη).CorrectMLL = true := by decide
theorem Lx_correctMLL : (structureOf Γx Lx).CorrectMLL = true := by decide

/-- **`⊢ Γx` is MLL-provable** (a MIX-free derivation, with the η linking). -/
theorem Γx_provable : ∃ dv : Derivation Γx, dv.MixFree ∧ LinkEquiv dv.linking Lη :=
  (correctMLL_iff_mixFree_derivable (by simp [Γx]) Lη_linking Lη_joinsDual).mp Lη_correctMLL

/-- **No reorientation or reordering of the crossed linking joins dual atoms of `Γx`.** -/
theorem Lx_untyped {L' : Links} (h : LinkEquiv Lx L') : ¬ JoinsDual Γx L' := by
  intro hd
  obtain ⟨L₀, hr, hp⟩ := h
  cases hr with
  | @cons e f L L'' h1 _ =>
    have hf : f ∈ L' := hp.subset (List.mem_cons_self ..)
    obtain ⟨C, ⟨B, hB, hC⟩, _, ⟨B', hB', hC'⟩⟩ := hd f hf
    rcases h1 with rfl | rfl
    · cases hB; cases hB'; cases hC; cases hC'
    · cases hB; cases hB'; cases hC; cases hC'

/-- **So no derivation of `⊢ Γx` has the crossed linking.** -/
theorem Lx_not_derivable : ¬ ∃ dv : Derivation Γx, LinkEquiv dv.linking Lx :=
  fun ⟨dv, h⟩ => Lx_untyped h.symm dv.joinsDual

/-- The crossed vehicle is in the located strict interpretation (`StrictOne` is skeleton-only). -/
theorem Lx_strictOne : StrictOne Γx (linkingVehicle Lx) :=
  (correctMLL_iff_strictOne_of_linking Lx_linking ⟨.refl _⟩).mp Lx_correctMLL

theorem typedSequent_Lx :
    typedSequent Γx Lx = [.tensor (.atom 0) (.atom 1), .par (.negAtom 1) (.negAtom 0)] := by
  decide

/-- The crossed vehicle is in `⟦⊢ Γx⟧` over `oneRayBasis`: soundness for the typed sequent, and
`oneRayBasis` ignores atom indices. -/
theorem Lx_mem : (oneRayBasis.sequent Γx).carrier (linkingVehicle Lx) := by
  have hL : IsLinking (typedSequent Γx Lx) Lx := by rw [typedSequent_Lx]; unfold IsLinking; decide
  have hc : (structureOf (typedSequent Γx Lx) Lx).CorrectMIX = true := by
    rw [typedSequent_Lx]; decide
  have h := oneRayBasis.linkingVehicle_mem_of_correctMIX oneRayBasis_axiom
    (by rw [typedSequent_Lx]; simp) hL (joinsDual_typedSequent Lx_linking) hc
  rw [typedSequent_Lx] at h
  exact h


/-! ## The typed candidates fail, even for provable sequents -/

/-- **Typed located 6.11/6.14, linking form, is false over `oneRayBasis`**: an MLL-provable sequent,
a linking whose vehicle is in `⟦⊢ Γ⟧` and in `StrictOne Γ`, and no derivation of `⊢ Γ` with that
linking (up to orientation and order). -/
theorem typed_candidate_false :
    ¬ ∀ (Γ : List Formula) (L : Links) (Φ : RawConstellation signature),
        (∃ dv : Derivation Γ, dv.MixFree) → IsLinking Γ L →
        Φ.PresentationEquivalent (linkingVehicle L) →
        (oneRayBasis.sequent Γ).carrier Φ → StrictOne Γ Φ →
        ∃ dv : Derivation Γ, LinkEquiv dv.linking L := fun h =>
  Lx_not_derivable (h Γx Lx _ (let ⟨dv, hm, _⟩ := Γx_provable; ⟨dv, hm⟩) Lx_linking ⟨.refl _⟩
    Lx_mem Lx_strictOne)

/-! ## Polarity is not seen by `StrictOne` either -/

/-- `⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀`, MLL-provable (η of `X₀ ⊗ X₀^⊥`). -/
def Γp : List Formula := [.tensor (.atom 0) (.negAtom 0), .par (.negAtom 0) (.atom 0)]

theorem Lη_linking_p : IsLinking Γp Lη := by unfold IsLinking; decide
theorem Lx_linking_p : IsLinking Γp Lx := by unfold IsLinking; decide

theorem Γp_provable : ∃ dv : Derivation Γp, dv.MixFree ∧ LinkEquiv dv.linking Lη := by
  refine (correctMLL_iff_mixFree_derivable (by simp [Γp]) Lη_linking_p ?_).mp (by decide)
  intro e he
  simp only [Lη, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨.atom 0, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩
  · exact ⟨.negAtom 0, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

/-- The crossed linking of `Γp` joins `X₀` to `X₀` and `X₀^⊥` to `X₀^⊥`, yet its vehicle is in
`StrictOne Γp`. -/
theorem Lx_strictOne_p : StrictOne Γp (linkingVehicle Lx) :=
  (correctMLL_iff_strictOne_of_linking Lx_linking_p ⟨.refl _⟩).mp (by decide)

theorem Lx_untyped_p {L' : Links} (h : LinkEquiv Lx L') : ¬ JoinsDual Γp L' := by
  intro hd
  obtain ⟨L₀, hr, hp⟩ := h
  cases hr with
  | @cons e f L L'' h1 _ =>
    have hf : f ∈ L' := hp.subset (List.mem_cons_self ..)
    obtain ⟨C, ⟨B, hB, hC⟩, _, ⟨B', hB', hC'⟩⟩ := hd f hf
    rcases h1 with rfl | rfl
    · cases hB; cases hB'; cases hC; cases hC'
    · cases hB; cases hB'; cases hC; cases hC'

/-! ## `⊢ X₀, X₁^⊥` is not provable -/

/-- **#318's mismatched literal sequent has no derivation**, MIX or not. -/
theorem Γm_not_provable : ¬ Nonempty (Derivation MismatchedLiteralExamples.Γm) := fun ⟨dv⟩ => by
  rcases MismatchedLiteralExamples.linking_cases dv.isLinking with h | h
  · exact MismatchedLiteralExamples.not_joinsDual.1 (h ▸ dv.joinsDual)
  · exact MismatchedLiteralExamples.not_joinsDual.2 (h ▸ dv.joinsDual)

/-- **But its vehicle `ξ` is in `StrictOne`**: the strict interpretation is skeleton-only, so
Thm 6.14's "provable" hypothesis is what excludes this sequent, not the interpretation. -/
theorem Γm_strictOne : StrictOne MismatchedLiteralExamples.Γm axiomVehicle :=
  (correctMLL_iff_strictOne_of_linking MismatchedLiteralExamples.Lm_linking ⟨.refl _⟩).mp
    (by decide)

/-! ## The true located statements: certifiable, with a sequent of `Γ`'s skeleton -/

theorem live_ne_nil {Γ : List Formula} (hne : Γ ≠ []) (L : Links) :
    (structureOf Γ L).live ≠ [] := by
  match Γ, hne with
  | A :: Γ', _ =>
    have h0 : 0 < total (A :: Γ') := by
      have : 0 < A.size := by cases A <;> simp [Formula.size] <;> omega
      simp only [total]; omega
    exact List.ne_nil_of_mem (mem_live (L := L) h0)

/-- **Located Thm 6.11, certifiable form** (Lean): a located-proof-like member of `⟦⊢ Γ⟧`, over a
basis with the atomic test condition, is the stable vehicle (up to presentation) of a structure
that is MLL+MIX-certifiable (Def 4.24 as read in #336), with some sequent. -/
theorem located_6_11_certifiable (Ω : LocatedBasis linearBase) (hΩ : Ω.AtomicTestCondition)
    {Γ : List Formula} (hne : Γ ≠ []) {Φ : RawConstellation signature}
    (hΦ : LocatedProofLike Γ Φ) (hmem : (Ω.sequent Γ).carrier Φ) :
    ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (linkingVehicle L) ∧
      MIXCertifiable (structureOf Γ L) := by
  obtain ⟨L, hL, hΦL⟩ := hΦ
  refine ⟨L, hL, hΦL, (ProofStructure.thm4_25 (wellFormed hL) cuts_eq).mpr
    ⟨(Ω.correctMIX_of_proofLike hΩ hL hΦL hmem).2.2.1, live_ne_nil hne L⟩⟩

/-- **Located Thm 6.14, certifiable form** (Lean): a located-proof-like `Φ` in `StrictOne Γ` is the
stable vehicle (up to presentation) of an MLL-certifiable structure. No basis, no provability. -/
theorem located_6_14_certifiable {Γ : List Formula} {Φ : RawConstellation signature}
    (hΦ : LocatedProofLike Γ Φ) (h1 : StrictOne Γ Φ) :
    ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (linkingVehicle L) ∧
      MLLCertifiable (structureOf Γ L) := by
  obtain ⟨L, hL, hΦL⟩ := hΦ
  exact ⟨L, hL, hΦL, (ProofStructure.thm4_26 (wellFormed hL) cuts_eq).mpr
    ((correctMLL_iff_strictOne_of_linking hL hΦL).mpr h1)⟩

/-- **Typed, under `JoinsDual`** (Lean, from #337 and #329): a MIX-free derivation of `⊢ Γ` itself. -/
theorem located_6_14_typed {Γ : List Formula} (hne : Γ ≠ []) {L : Links} (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) (h1 : StrictOne Γ Φ) :
    ∃ dv : Derivation Γ, dv.MixFree ∧ LinkEquiv dv.linking L :=
  (strictOne_iff_mixFree_derivable hne hL hd hΦ).mp h1

end TranscendentalSyntax.MLL.ProofLikeCompletenessProbe
