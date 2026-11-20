import TranscendentalSyntax.LocatedStrictMLL
import TranscendentalSyntax.Certifiability

/-!
# The located Thms 6.11 and 6.14, certifiable form

Item (§6) of #58's C3 proof-like completeness study: the located forms of ES2022 Thm 6.11
(MLL+MIX) and Thm 6.14 (MLL, strict interpretation) that hold in the located linear semantics,
stated with #336's certification (ES2022 Def 4.24, read for #321's calculus). A reconstruction
(#58's evidence label 6), not ES2022 Def 6.9 or Thms 6.11 and 6.14 as printed.

**The setting.** #292's linear base, counting classes, on the library's ray-injective execution
at the stable sites (`selectStable`); #302's located bases and #307's atomic test condition for
`⟦⊢ Γ⟧`; #337's `StrictOne` (no basis) for the strict interpretation; #321's cut-free calculus,
with atomic axioms and list sequents (with exchange). Proof-likeness is #315's
`LocatedProofLike`, the bijection reading of Def 6.9 (each leaf used exactly once, binary
positive stars on the leaves' address sites), not the printed set equality `IdRays(Φ) = ♯Γ`.
Vehicles are equal up to presentation (`RawConstellation.PresentationEquivalent`: reindexing
occurrences, rays and variables), and `Φ = Φ^ax_S` is read as that equivalence with the stable
vehicle of `structureOf Γ L`.

**What is proved.**
- `LocatedBasis.mixCertifiableWith_typedSequent_of_proofLike` (located Thm 6.11, certifiable
  form): over a located basis with the atomic test condition, if `Φ` presents the vehicle of a
  linking `L` of the leaves of a nonempty `Γ` and `Φ ∈ ⟦⊢ Γ⟧`, then `structureOf Γ L` is
  MLL+MIX-certifiable with `⊢ typedSequent Γ L`, a sequent with `Γ`'s skeleton.
  `LocatedBasis.exists_mixCertifiableWith_of_proofLike` is the existential corollary.
- `mllCertifiableWith_typedSequent_of_strictOne` (located Thm 6.14, certifiable form): if `Φ`
  presents the vehicle of a linking `L` of the leaves of `Γ` and `StrictOne Γ Φ`, then
  `structureOf Γ L` is MLL-certifiable with `⊢ typedSequent Γ L`. No basis and no provability.
  `exists_mllCertifiableWith_of_strictOne` is the existential corollary.
- The typed forms, under `JoinsDual Γ L`: certification with `⊢ Γ` itself
  (`LocatedBasis.mixCertifiableWith_of_proofLike_joinsDual`,
  `mllCertifiableWith_of_strictOne_joinsDual`).
- Typing in place is exactly `JoinsDual` up to `LinkEquiv`: for a `CorrectMIX` linking of a
  nonempty `Γ`, a derivation of `⊢ Γ` has the linking `L` (up to orientation and order) exactly
  when some `L'` with `LinkEquiv L L'` joins dual atoms of `Γ` (`exists_derivation_iff_joinsDual`);
  and such an `L'` gives certification with `⊢ Γ` (`mixCertifiableWith_of_linkEquiv_joinsDual`).

**What the theorems do not give: typing by `Γ`.** Certification is for a sequent with `Γ`'s
skeleton. Typing by `Γ`, a derivation of `⊢ Γ` whose linking is `L` up to `LinkEquiv`, holds
exactly under `JoinsDual`, and neither membership nor provability of `⊢ Γ` supplies it: over
`oneRayBasis`, the MLL-provable `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` has a crossed linking whose vehicle is
in `⟦⊢ Γ⟧` and in `StrictOne Γ`, with no derivation of `⊢ Γ` having that linking
(`ProofLikeTypingExamples`, `Calibration`). Certification with `⊢ Γ` itself is weaker than typing
in place: `IsoVia` may permute the conclusions, so `ProofLikeTypingExamples` also has a crossed
linking of `⊢ X₀, X₀^⊥, X₁, X₁^⊥` that is MLL+MIX-certifiable with `⊢ Γ` but joins no dual atoms
up to `LinkEquiv`; the converse of `mixCertifiableWith_of_linkEquiv_joinsDual` is false.

**Not claimed.**
- ES2022 Def 6.9 and Thms 6.11 and 6.14 as printed: `⊥^fin`, `⊥^R`, Def 6.1's bases, source
  terms (`♯Γ`, `Φ^ax_S`, colours), compound axioms, set sequents, cut.
- A refutation of the typed candidates over every basis realising the atomic axioms: the
  calibration's refutation is over `oneRayBasis` only.
- Polarity blindness of `⟦⊢ Γ⟧`: `StrictOne` is blind to polarity (`strictOne_skeleton`), but
  whether `⟦⊢ Γ⟧` is, over `oneRayBasis` or any basis, is open.
- That a presentation of a linking's vehicle determines the linking up to `LinkEquiv` (vehicle
  injectivity); the calibration's refutation is at the level of linkings.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

namespace ProofLikeStructure

variable {Γ Δ : List Formula} {L : Links}

/-- **The structure of a linking of a nonempty sequent has a live position.** -/
theorem live_ne_nil (hne : Γ ≠ []) (L : Links) : (structureOf Γ L).live ≠ [] := by
  match Γ, hne with
  | A :: Γ', _ =>
    have h0 : 0 < total (A :: Γ') := by
      have : 0 < A.size := by cases A <;> simp [Formula.size]
      simp only [total]; omega
    exact List.ne_nil_of_mem (mem_live (L := L) h0)

private theorem joinsDual_of_reorient : ∀ {L L' : Links}, Reorient L L' → JoinsDual Δ L →
    JoinsDual Δ L'
  | _, _, .nil, _ => fun _ h => by cases h
  | _, _, .cons (e := e) h rest, hd => by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨C, h₁, hC, h₂⟩ := hd e (List.mem_cons_self ..)
      rcases h with rfl | rfl
      · exact ⟨C, h₁, hC, h₂⟩
      · exact ⟨C.dual, h₂, isAtomic_dual hC, by rw [Formula.dual_dual]; exact h₁⟩
    · exact joinsDual_of_reorient rest (fun e he => hd e (List.mem_cons_of_mem _ he)) g hg

/-- **Joining dual atoms does not depend on the orientation or the order of the pairs.** -/
theorem JoinsDual.of_linkEquiv {L' : Links} (hd : JoinsDual Δ L) (h : LinkEquiv L L') :
    JoinsDual Δ L' := by
  obtain ⟨L₀, hr, hp⟩ := h
  have h₀ := joinsDual_of_reorient hr hd
  exact fun e he => h₀ e (hp.mem_iff.mpr he)

/-- **A `CorrectMIX` linking is MLL+MIX-certifiable with any sequent of its skeleton whose atoms
it joins dually** (ES2022 Def 4.24, read as in #336). As `thm4_25`'s converse half, with the
labelling `seqLabel Δ` in place of fresh atoms. -/
theorem mixCertifiableWith_of_skeleton (hL : IsLinking Γ L)
    (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton) (hd : JoinsDual Δ L) (hne : Γ ≠ [])
    (hc : (structureOf Γ L).CorrectMIX = true) : MIXCertifiableWith (structureOf Γ L) Δ := by
  have hwf := wellFormed hL
  have hty := wellTyped hL hsk hd
  have hΓ : (structureOf Γ L).conclusions.map (seqLabel Δ) = Δ := conclusions_label hsk
  have hΔ : Δ ≠ [] := by
    rintro rfl
    exact hne (List.map_eq_nil_iff.mp hsk)
  obtain ⟨d, hdL⟩ :=
    (ProofStructure.correctMIX_iff_derivable_of_names hwf hty cuts_eq hΓ hΔ).mp hc
  obtain ⟨f, hiso, hl⟩ := ProofStructure.exists_isoVia_of_names hwf hty cuts_eq hΓ
    d.translate_wellFormed d.translate_wellTyped d.translate_cuts d.translate_conclusions
    (by rw [d.axiomLinking_translate]
        exact (LinkEquiv.of_reorient (ProofStructure.reorient_linkingOf _)).trans hdL.symm)
    (live_ne_nil hne L)
  exact ⟨_, d, f, hiso, hl⟩

/-- **A `CorrectMLL` linking is MLL-certifiable with any sequent of its skeleton whose atoms it
joins dually** (ES2022 Def 4.24, read as in #336). As `thm4_26`'s converse half, with the
labelling `seqLabel Δ`. -/
theorem mllCertifiableWith_of_skeleton (hL : IsLinking Γ L)
    (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton) (hd : JoinsDual Δ L)
    (hc : (structureOf Γ L).CorrectMLL = true) : MLLCertifiableWith (structureOf Γ L) Δ := by
  have hwf := wellFormed hL
  have hty := wellTyped hL hsk hd
  have hΓ : (structureOf Γ L).conclusions.map (seqLabel Δ) = Δ := conclusions_label hsk
  have hne := ((ProofStructure.correctMLL_iff (p := structureOf Γ L)).mp hc).2.1
  have hΔ : Δ ≠ [] := by
    rw [← hΓ]
    simpa using ProofStructure.conclusions_ne_nil hwf cuts_eq hty hne
  obtain ⟨d, hmf, hdL⟩ :=
    (ProofStructure.correctMLL_iff_mixFree_derivable hwf hty cuts_eq hΓ hΔ).mp hc
  obtain ⟨f, hiso, hl⟩ := ProofStructure.exists_isoVia_of_names hwf hty cuts_eq hΓ
    d.translate_wellFormed d.translate_wellTyped d.translate_cuts d.translate_conclusions
    (by rw [d.axiomLinking_translate]
        exact (LinkEquiv.of_reorient (ProofStructure.reorient_linkingOf _)).trans hdL.symm) hne
  exact ⟨_, d, hmf, f, hiso, hl⟩

end ProofLikeStructure

/-! ## Typing in place is `JoinsDual` -/

/-- **A `CorrectMIX` linking is a derivation's linking exactly when it joins dual atoms**, up to
the orientation and the order of its pairs: for a linking `L` of the leaves of a nonempty `Γ` with
`structureOf Γ L` `CorrectMIX`, some derivation of `⊢ Γ` (#321's calculus) has the linking `L` up
to `LinkEquiv` exactly when some `L'` with `LinkEquiv L L'` joins dual atoms of `Γ`. -/
theorem exists_derivation_iff_joinsDual {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hc : (structureOf Γ L).CorrectMIX = true) :
    (∃ d : Derivation Γ, LinkEquiv d.linking L) ↔ ∃ L', LinkEquiv L L' ∧ JoinsDual Γ L' :=
  ⟨fun ⟨d, hdL⟩ => ⟨d.linking, hdL.symm, d.joinsDual⟩,
    fun ⟨_, hLL', hd⟩ =>
      exists_derivation_of_correctMIX hne hL (hd.of_linkEquiv hLL'.symm) hc⟩

/-- **A `CorrectMIX` linking joining dual atoms up to `LinkEquiv` is MLL+MIX-certifiable with
`⊢ Γ` itself** (ES2022 Def 4.24, read as in #336). The converse is false: certification lets the
isomorphism permute the conclusions (`ProofLikeTypingExamples.permuted_certifiable`). -/
theorem mixCertifiableWith_of_linkEquiv_joinsDual {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hc : (structureOf Γ L).CorrectMIX = true)
    (h : ∃ L', LinkEquiv L L' ∧ JoinsDual Γ L') : MIXCertifiableWith (structureOf Γ L) Γ :=
  let ⟨_, hLL', hd⟩ := h
  mixCertifiableWith_of_skeleton hL rfl (hd.of_linkEquiv hLL'.symm) hne hc

/-! ## The located Thm 6.11, certifiable form -/

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **The located Thm 6.11, certifiable form** (a reconstruction, not ES2022 Thm 6.11 as printed,
and with #315's `LocatedProofLike`, the bijection reading of Def 6.9, unfolded): over a located
basis of the linear base with #307's atomic test condition, if `Φ` presents (up to presentation)
the vehicle of a linking `L` of the leaves of a nonempty `Γ` and `Φ ∈ ⟦⊢ Γ⟧` (counting classes,
stable sites), then `structureOf Γ L`, whose stable vehicle is `linkingVehicle L`, is
MLL+MIX-certifiable (Def 4.24 as read in #336: #321's cut-free calculus, atomic axioms, list
sequents) with `⊢ typedSequent Γ L`, a sequent with `Γ`'s skeleton. Not with `⊢ Γ`: typing by `Γ`
needs `JoinsDual Γ L`, which neither membership nor provability of `⊢ Γ` supplies
(`ProofLikeTypingExamples`, over `oneRayBasis`). -/
theorem mixCertifiableWith_typedSequent_of_proofLike (hΩ : Ω.AtomicTestCondition)
    {Γ : List Formula} (hne : Γ ≠ []) {L : Links} (hL : IsLinking Γ L)
    {Φ : RawConstellation signature} (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hmem : (Ω.sequent Γ).carrier Φ) :
    MIXCertifiableWith (structureOf Γ L) (typedSequent Γ L) :=
  mixCertifiableWith_of_skeleton hL skeleton_typedSequent.symm (joinsDual_typedSequent hL) hne
    (Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl hΦ hmem)

/-- **The located Thm 6.11, certifiable form, existentially**: a `LocatedProofLike` member of
`⟦⊢ Γ⟧`, `Γ` nonempty, over a basis with the atomic test condition, is up to presentation the
vehicle of a linking of the leaves of `Γ` whose structure is MLL+MIX-certifiable with a sequent
of `Γ`'s skeleton. -/
theorem exists_mixCertifiableWith_of_proofLike (hΩ : Ω.AtomicTestCondition) {Γ : List Formula}
    (hne : Γ ≠ []) {Φ : RawConstellation signature} (hΦ : LocatedProofLike Γ Φ)
    (hmem : (Ω.sequent Γ).carrier Φ) :
    ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (linkingVehicle L) ∧
      MIXCertifiableWith (structureOf Γ L) (typedSequent Γ L) :=
  let ⟨L, hL, hΦL⟩ := hΦ
  ⟨L, hL, hΦL, Ω.mixCertifiableWith_typedSequent_of_proofLike hΩ hne hL hΦL hmem⟩

/-- **Typed, under `JoinsDual Γ L`**: then the structure is MLL+MIX-certifiable with `⊢ Γ`
itself. -/
theorem mixCertifiableWith_of_proofLike_joinsDual (hΩ : Ω.AtomicTestCondition)
    {Γ : List Formula} (hne : Γ ≠ []) {L : Links} (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    {Φ : RawConstellation signature} (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hmem : (Ω.sequent Γ).carrier Φ) : MIXCertifiableWith (structureOf Γ L) Γ :=
  mixCertifiableWith_of_skeleton hL rfl hd hne
    (Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl hΦ hmem)

end LocatedBasis

/-! ## The located Thm 6.14, certifiable form -/

/-- **The located Thm 6.14, certifiable form** (a reconstruction, not ES2022 Thm 6.14 as printed,
which uses `⊥^R` or `⊥^1` among all constellations, Def 6.1's bases and a provable sequent): if
`Φ` presents the vehicle of a linking `L` of the leaves of `Γ` and lies in #337's located strict
interpretation `StrictOne Γ` (counting classes, stable sites), then `structureOf Γ L` is
MLL-certifiable (Def 4.24 as read in #336: #321's cut-free calculus, atomic axioms, list sequents)
with `⊢ typedSequent Γ L`, a sequent with `Γ`'s skeleton. No basis and no provability are needed;
proof-likeness (the linking) is a hypothesis, since `StrictOne` alone does not make `Φ` a linking
vehicle. -/
theorem mllCertifiableWith_typedSequent_of_strictOne {Γ : List Formula} {L : Links}
    (hL : IsLinking Γ L) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) (h1 : StrictOne Γ Φ) :
    MLLCertifiableWith (structureOf Γ L) (typedSequent Γ L) :=
  mllCertifiableWith_of_skeleton hL skeleton_typedSequent.symm (joinsDual_typedSequent hL)
    ((correctMLL_iff_strictOne_of_linking hL hΦ).mpr h1)

/-- **The located Thm 6.14, certifiable form, existentially**: a `LocatedProofLike` `Φ` in
`StrictOne Γ` is up to presentation the vehicle of a linking of the leaves of `Γ` whose structure
is MLL-certifiable with a sequent of `Γ`'s skeleton. -/
theorem exists_mllCertifiableWith_of_strictOne {Γ : List Formula}
    {Φ : RawConstellation signature} (hΦ : LocatedProofLike Γ Φ) (h1 : StrictOne Γ Φ) :
    ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (linkingVehicle L) ∧
      MLLCertifiableWith (structureOf Γ L) (typedSequent Γ L) :=
  let ⟨L, hL, hΦL⟩ := hΦ
  ⟨L, hL, hΦL, mllCertifiableWith_typedSequent_of_strictOne hL hΦL h1⟩

/-- **Typed, under `JoinsDual Γ L`**: then the structure is MLL-certifiable with `⊢ Γ` itself. -/
theorem mllCertifiableWith_of_strictOne_joinsDual {Γ : List Formula} {L : Links}
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) (h1 : StrictOne Γ Φ) :
    MLLCertifiableWith (structureOf Γ L) Γ :=
  mllCertifiableWith_of_skeleton hL rfl hd ((correctMLL_iff_strictOne_of_linking hL hΦ).mpr h1)

end TranscendentalSyntax.MLL
