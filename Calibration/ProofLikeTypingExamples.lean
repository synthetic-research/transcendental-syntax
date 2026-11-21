import Calibration.DerivationConnectednessExamples
import Calibration.MismatchedLiteralExamples
import TranscendentalSyntax.LocatedProofLikeCertification
import TranscendentalSyntax.LinkingVehicleInjectivity

/-!
# Proof-like members are certifiable, but provability does not give typing

A calibration of `LocatedProofLikeCertification` (#58, C3, §6 of the proof-like completeness
study). A reconstruction (#58's evidence label 6), in #292's linear base at the stable sites
(counting classes), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask
for; membership is over #310's `oneRayBasis` only, and the calculus is #321's (cut-free, atomic
axioms, list sequents). Proof-likeness is #315's `LocatedProofLike`, the bijection reading of
ES2022 Def 6.9, and vehicles are equal up to presentation. Not ES2022 Def 6.9 or Thms 6.11 and
6.14 as printed.

- **An MLL-provable sequent with an accepted crossed linking.** `Γx = ⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` is
  MLL-provable (`Γx_provable`, by the η linking `Lη`). Its crossed linking `Lx`
  (`X₀–X₁^⊥`, `X₁–X₀^⊥`) has its vehicle in `⟦⊢ Γx⟧` over `oneRayBasis` (`Lx_mem`) and in
  `StrictOne Γx` (`Lx_strictOne`), yet no derivation of `⊢ Γx` has it up to orientation and order
  (`Lx_not_derivable`): no `LinkEquiv`-variant joins dual atoms (`Lx_untyped`). So the typed
  candidate, with MIX-free provability, membership and `StrictOne` as hypotheses, is false over
  `oneRayBasis` (`typed_candidate_false`). By vehicle injectivity (`linkingVehicle_injective`),
  this holds for vehicles too: no derivation of `⊢ Γx` has a vehicle presentation-equivalent to
  `linkingVehicle Lx` (`Lx_vehicle_not_derivable`), so the candidate stated for proof-like
  vehicles is false over `oneRayBasis` (`typed_candidate_vehicle_false`). The located Thms 6.11
  and 6.14 hold for it in
  certifiable form, with `⊢ typedSequent Γx Lx = ⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥`
  (`Lx_mixCertifiable`, `Lx_mllCertifiable`).
- **Polarity.** For `Γp = ⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀`, also MLL-provable (`Γp_provable`), the
  crossed linking joins `X₀` to `X₀` and `X₀^⊥` to `X₀^⊥`; its vehicle is in `StrictOne Γp`
  (`Lx_strictOne_p`), and it is untyped (`Lx_untyped_p`). Whether it lies in `⟦⊢ Γp⟧` (whether
  `⟦⊢ Γ⟧` is blind to polarity) is open.
- **An unprovable sequent.** #318's `Γm = ⊢ X₀, X₁^⊥` has no derivation, with or without MIX
  (`Γm_not_provable`), yet its vehicle `ξ` is in `StrictOne Γm` (`Γm_strictOne`) and certifiable
  with `⊢ X₀, X₀^⊥` (`Γm_mixCertifiable`). ES2022 Thm 6.14's "provable" hypothesis excludes this
  case; Thm 6.11 has no such hypothesis.
- **The η linking is accepted and typed.** `Lη`'s vehicle is in `⟦⊢ Γx⟧` over `oneRayBasis`
  (`Lη_mem`) and in `StrictOne Γx` (`Lη_strictOne`), and `structureOf Γx Lη` is MLL+MIX- and
  MLL-certifiable with `⊢ Γx` itself (`Lη_mixCertifiable`, `Lη_mllCertifiable`).
- **Certification with `⊢ Γ` is weaker than typing in place.** On `Γmix = ⊢ X₀, X₀^⊥, X₁, X₁^⊥`
  the crossed linking `Lc` (`X₀–X₁^⊥`, `X₀^⊥–X₁`) is MLL+MIX-certifiable with `⊢ Γmix`
  (`permuted_certifiable`): the isomorphism onto `mixAxioms`' translation permutes the
  conclusions. Yet no `LinkEquiv`-variant of `Lc` joins dual atoms of `Γmix` (`Lc_untyped`), so
  the converse of `mixCertifiableWith_of_linkEquiv_joinsDual` is false
  (`not_joinsDual_of_certifiable`).

**Not claimed.** The refutation over every basis realising the atomic axioms (only `oneRayBasis`);
polarity blindness of `⟦⊢ Γ⟧`; the printed theorems.
-/

namespace TranscendentalSyntax.MLL.ProofLikeTypingExamples

open SourceStellar ProofLikeStructure LocatedStructuralCompletenessExamples
  DerivationConnectednessExamples

/-! ## A provable sequent with an accepted crossed linking -/

/-- `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`. -/
def Γx : List Formula := [.tensor (.atom 0) (.atom 1), .par (.negAtom 0) (.negAtom 1)]

/-- The leaves of `Γx`, of `Γp` too: the left and right premises of each conclusion. -/
def a : SequentVertex := (0, [.left])
def b : SequentVertex := (0, [.right])
def c : SequentVertex := (1, [.left])
def d : SequentVertex := (1, [.right])

/-- The η linking: `X₀–X₀^⊥`, `X₁–X₁^⊥` on `Γx`. -/
def Lη : Links := [(a, c), (b, d)]

/-- The crossed linking: `X₀–X₁^⊥`, `X₁–X₀^⊥` on `Γx`. -/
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

/-- **`⊢ Γx` is MLL-provable**: a MIX-free derivation, with the η linking. -/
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

/-- **So no derivation of `⊢ Γx` has the crossed linking**, up to orientation and order. -/
theorem Lx_not_derivable : ¬ ∃ dv : Derivation Γx, LinkEquiv dv.linking Lx :=
  fun ⟨dv, h⟩ => Lx_untyped h.symm dv.joinsDual

/-- **The crossed vehicle is in the located strict interpretation**: `StrictOne` sees only the
skeleton. -/
theorem Lx_strictOne : StrictOne Γx (linkingVehicle Lx) :=
  (correctMLL_iff_strictOne_of_linking Lx_linking ⟨.refl _⟩).mp Lx_correctMLL

theorem typedSequent_Lx :
    typedSequent Γx Lx = [.tensor (.atom 0) (.atom 1), .par (.negAtom 1) (.negAtom 0)] := by
  decide

/-- **The crossed vehicle is in `⟦⊢ Γx⟧` over `oneRayBasis`**: soundness for the typed sequent
`⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥`, and `oneRayBasis.sequent` does not depend on the atoms' indices, by
definition. -/
theorem Lx_mem : (oneRayBasis.sequent Γx).carrier (linkingVehicle Lx) := by
  have hL : IsLinking (typedSequent Γx Lx) Lx := by rw [typedSequent_Lx]; unfold IsLinking; decide
  have hc : (structureOf (typedSequent Γx Lx) Lx).CorrectMIX = true := by
    rw [typedSequent_Lx]; decide
  have h := oneRayBasis.linkingVehicle_mem_of_correctMIX oneRayBasis_axiom
    (by rw [typedSequent_Lx]; simp) hL (joinsDual_typedSequent Lx_linking) hc
  rw [typedSequent_Lx] at h
  exact h

/-- **The typed candidate is false over `oneRayBasis`**: an MLL-provable sequent, a linking whose
vehicle is in `⟦⊢ Γ⟧` and in `StrictOne Γ`, and no derivation of `⊢ Γ` with that linking up to
orientation and order. At the level of linkings; `typed_candidate_vehicle_false` is the form for
vehicles. -/
theorem typed_candidate_false :
    ¬ ∀ (Γ : List Formula) (L : Links) (Φ : RawConstellation signature),
        (∃ dv : Derivation Γ, dv.MixFree) → IsLinking Γ L →
        Φ.PresentationEquivalent (linkingVehicle L) →
        (oneRayBasis.sequent Γ).carrier Φ → StrictOne Γ Φ →
        ∃ dv : Derivation Γ, LinkEquiv dv.linking L := fun h =>
  Lx_not_derivable (h Γx Lx _ (let ⟨dv, hm, _⟩ := Γx_provable; ⟨dv, hm⟩) Lx_linking ⟨.refl _⟩
    Lx_mem Lx_strictOne)

/-- **No derivation of `⊢ Γx` has the crossed vehicle**, up to presentation (counting
presentations, multiplicities included, at the stable sites): its linking would be `Lx` up to
orientation and order, by vehicle injectivity (`linkingVehicle_injective`). -/
theorem Lx_vehicle_not_derivable :
    ¬ ∃ dv : Derivation Γx, dv.vehicle.PresentationEquivalent (linkingVehicle Lx) :=
  fun ⟨dv, h⟩ => Lx_not_derivable ⟨dv, linkingVehicle_injective dv.isLinking Lx_linking h⟩

/-- **The typed candidate is false for vehicles, over `oneRayBasis`**: an MLL-provable sequent and
a proof-like `Φ` (#315's `LocatedProofLike`) in `⟦⊢ Γ⟧` and in `StrictOne Γ`, with no derivation of
`⊢ Γ` whose vehicle presents `Φ`. Over `oneRayBasis` only; over every basis realising the atomic
axioms it is open. -/
theorem typed_candidate_vehicle_false :
    ¬ ∀ (Γ : List Formula) (Φ : RawConstellation signature),
        (∃ dv : Derivation Γ, dv.MixFree) → LocatedProofLike Γ Φ →
        (oneRayBasis.sequent Γ).carrier Φ → StrictOne Γ Φ →
        ∃ dv : Derivation Γ, dv.vehicle.PresentationEquivalent Φ := fun h =>
  Lx_vehicle_not_derivable (h Γx (linkingVehicle Lx) (let ⟨dv, hm, _⟩ := Γx_provable; ⟨dv, hm⟩)
    ⟨Lx, Lx_linking, ⟨.refl _⟩⟩ Lx_mem Lx_strictOne)

/-- **The located Thm 6.11, certifiable form, for the crossed linking**: with
`⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥`. -/
theorem Lx_mixCertifiable : MIXCertifiableWith (structureOf Γx Lx) (typedSequent Γx Lx) :=
  oneRayBasis.mixCertifiableWith_typedSequent_of_proofLike oneRayBasis_condition (by simp [Γx])
    Lx_linking ⟨.refl _⟩ Lx_mem

/-- **The located Thm 6.14, certifiable form, for the crossed linking.** -/
theorem Lx_mllCertifiable : MLLCertifiableWith (structureOf Γx Lx) (typedSequent Γx Lx) :=
  mllCertifiableWith_typedSequent_of_strictOne Lx_linking ⟨.refl _⟩ Lx_strictOne

/-! ## Polarity -/

/-- `⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀`, MLL-provable (the η-expansion of `X₀ ⊗ X₀^⊥`). -/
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

/-- **`StrictOne` does not see polarity**: the crossed linking of `Γp` joins `X₀` to `X₀` and
`X₀^⊥` to `X₀^⊥`, yet its vehicle is in `StrictOne Γp`. -/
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

/-! ## An unprovable sequent -/

/-- **#318's mismatched literal sequent `⊢ X₀, X₁^⊥` has no derivation**, with or without MIX:
every derivation's linking is a linking of `Γm` joining dual atoms, and neither linking of `Γm`
does. -/
theorem Γm_not_provable : ¬ Nonempty (Derivation MismatchedLiteralExamples.Γm) := fun ⟨dv⟩ => by
  rcases MismatchedLiteralExamples.linking_cases dv.isLinking with h | h
  · exact MismatchedLiteralExamples.not_joinsDual.1 (h ▸ dv.joinsDual)
  · exact MismatchedLiteralExamples.not_joinsDual.2 (h ▸ dv.joinsDual)

/-- **Yet its vehicle `ξ` is in `StrictOne`**: Thm 6.14's "provable" hypothesis, not the strict
interpretation, is what excludes this sequent. -/
theorem Γm_strictOne : StrictOne MismatchedLiteralExamples.Γm axiomVehicle :=
  (correctMLL_iff_strictOne_of_linking MismatchedLiteralExamples.Lm_linking ⟨.refl _⟩).mp
    (by decide)

/-- **And it is certifiable with `⊢ X₀, X₀^⊥`** (the located Thm 6.11, certifiable form, over
`oneRayBasis`), while `⊢ X₀, X₁^⊥` has no derivation. -/
theorem Γm_mixCertifiable :
    MIXCertifiableWith (structureOf MismatchedLiteralExamples.Γm MismatchedLiteralExamples.Lm)
      [.atom 0, .negAtom 0] := by
  rw [← MismatchedLiteralExamples.typedSequent_eq]
  exact oneRayBasis.mixCertifiableWith_typedSequent_of_proofLike oneRayBasis_condition
    (by simp [MismatchedLiteralExamples.Γm]) MismatchedLiteralExamples.Lm_linking ⟨.refl _⟩
    MismatchedLiteralExamples.mem

/-! ## The η linking, accepted and typed -/

/-- **The η vehicle is in `⟦⊢ Γx⟧` over `oneRayBasis`** (#327's soundness). -/
theorem Lη_mem : (oneRayBasis.sequent Γx).carrier (linkingVehicle Lη) :=
  oneRayBasis.linkingVehicle_mem_of_correctMIX oneRayBasis_axiom (by simp [Γx]) Lη_linking
    Lη_joinsDual (by decide)

theorem Lη_strictOne : StrictOne Γx (linkingVehicle Lη) :=
  (correctMLL_iff_strictOne_of_linking Lη_linking ⟨.refl _⟩).mp Lη_correctMLL

/-- **Certifiable with `⊢ Γx` itself**, MLL+MIX. -/
theorem Lη_mixCertifiable : MIXCertifiableWith (structureOf Γx Lη) Γx :=
  oneRayBasis.mixCertifiableWith_of_proofLike_joinsDual oneRayBasis_condition (by simp [Γx])
    Lη_linking Lη_joinsDual ⟨.refl _⟩ Lη_mem

/-- **Certifiable with `⊢ Γx` itself**, MLL. -/
theorem Lη_mllCertifiable : MLLCertifiableWith (structureOf Γx Lη) Γx :=
  mllCertifiableWith_of_strictOne_joinsDual Lη_linking Lη_joinsDual ⟨.refl _⟩ Lη_strictOne

/-! ## Certification with `⊢ Γ` is weaker than typing in place -/

/-- The crossed linking of `⊢ X₀, X₀^⊥, X₁, X₁^⊥`: `X₀–X₁^⊥`, `X₀^⊥–X₁`. -/
def Lc : Links := [((0, []), (3, [])), ((1, []), (2, []))]

theorem Lc_linking : IsLinking Γmix Lc := by unfold IsLinking; decide

/-- The positions of `structureOf Γmix Lc` sent to those of `mixAxioms`' translation: `X₀` and
`X₁^⊥` to the first axiom, `X₀^⊥` and `X₁` to the second. -/
def permutingMap (v : Fin (total Γmix + 1)) : Fin 4 :=
  if v.val = 1 then 2 else if v.val = 2 then 3 else if v.val = 3 then 1 else 0

theorem permutingMap_isoVia :
    ProofStructure.IsoVia permutingMap (structureOf Γmix Lc) mixAxioms.translate.p where
  inj := by decide
  live := by decide
  axioms := ⟨_, .refl _, by decide⟩
  tensors := by decide
  pars := by decide
  cuts := ⟨[], .nil, by decide⟩

/-- **The crossed linking is MLL+MIX-certifiable with `⊢ Γmix`**: labelled through the
isomorphism, which permutes the conclusions, it is `mixAxioms`' translation. -/
theorem permuted_certifiable : MIXCertifiableWith (structureOf Γmix Lc) Γmix :=
  ⟨_, mixAxioms, permutingMap, permutingMap_isoVia, fun _ _ => rfl⟩

/-- **Yet no reorientation or reordering of it joins dual atoms of `Γmix`.** -/
theorem Lc_untyped : ¬ ∃ L', LinkEquiv Lc L' ∧ JoinsDual Γmix L' := by
  rintro ⟨L', ⟨L₀, hr, hp⟩, hd⟩
  cases hr with
  | @cons e f L L'' h1 _ =>
    have hf : f ∈ L' := hp.subset (List.mem_cons_self ..)
    obtain ⟨C, ⟨B, hB, hC⟩, _, ⟨B', hB', hC'⟩⟩ := hd f hf
    rcases h1 with rfl | rfl
    · cases hB; cases hB'; cases hC; cases hC'
    · cases hB; cases hB'; cases hC; cases hC'

/-- **Certification with `⊢ Γ` does not give `JoinsDual` up to `LinkEquiv`**, even for `CorrectMIX`
linkings: the converse of `mixCertifiableWith_of_linkEquiv_joinsDual` is false. -/
theorem not_joinsDual_of_certifiable :
    ¬ ∀ (Γ : List Formula) (L : Links), IsLinking Γ L → (structureOf Γ L).CorrectMIX = true →
        MIXCertifiableWith (structureOf Γ L) Γ → ∃ L', LinkEquiv L L' ∧ JoinsDual Γ L' :=
  fun h => Lc_untyped (h Γmix Lc Lc_linking (by decide) permuted_certifiable)

end TranscendentalSyntax.MLL.ProofLikeTypingExamples
