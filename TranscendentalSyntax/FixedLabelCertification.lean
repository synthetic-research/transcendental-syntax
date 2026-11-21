import TranscendentalSyntax.LocatedProofLikeCertification
import TranscendentalSyntax.LinkingVehicleInjectivity

/-!
# Certification with a fixed labelling

Item (T3) of #58's C3 proof-like completeness study, after #339. #336's
`MIXCertifiableWith p Γ` is `∃ label d, LabelledIso p label d.translate`: the labelling of `p`
is chosen existentially, and the isomorphism may permute the conclusions, so it certifies the
unlabelled structure against some typing of `⊢ Γ`. #339's `permuted_certifiable` shows that it
does not give typing in place. This module fixes the labelling.

**The reading.** ES2022 Def 4.24 (p. 39) does *not* fix a labelling: `S` is MLL (MLL+MIX)
certifiable with a sequent when *there exists* a vertex labelling `ℓ_V` making the labelled
structure a proof-net. Def 4.5 (p. 32) separately treats an already labelled structure and writes
`⊢ S : Γ` for the *set* `Γ` of its conclusions' labels. `MIXCertifiedAs p label Γ`
(`MLLCertifiedAs`, with a derivation without MIX) is a **fixed-labelling refinement** of Def 4.24,
using Def 4.5's labelled-object notion: a derivation of `⊢ Γ` in #321's cut-free calculus (atomic
axioms, list sequents, exchange) whose translation is isomorphic to `p` (#333's `IsoVia`, from
`p`), carrying `label` on the live positions to the translation's labels. Def 4.24 itself is
recovered, under this library's cut-free, atomic-axiom, list-sequent and isomorphism reading, by
quantifying `label` existentially (`mixCertifiableWith_iff_exists`). `Γ` is a list here, not the
source's set, so multiplicities are tracked by `List.Perm`; this is not source-literal set-sequent
certification.

**The order convention.** Labels are fixed; the order of the conclusions is free. The
isomorphism need not send the `i`-th conclusion of `p` to the `i`-th conclusion of the
translation, as for #336's predicates and as for the source's set sequents up to exchange. Since
the labels are carried along, the isomorphism may reorder the conclusions, but each conclusion of
`p` must go to a conclusion of the translation carrying the same formula
(`MIXCertifiedAs.conclusions_perm` records the consequence: the conclusions' labels are `Γ` up to
order, `List.Perm`, not equal in order). For the labelled structure of a
linking, `structureOf Γ L` with `seqLabel Γ` (`LabelledStructure.ofLinking`), the conclusions are
labelled by `Γ` in order already (`ProofLikeStructure.conclusions_label`).

**What is proved.**
- The existential predicates are the `∃ label` of the fixed-label ones
  (`mixCertifiableWith_iff_exists`, `mllCertifiableWith_iff_exists`, and
  `mixCertifiable_iff_exists`, `mllCertifiable_iff_exists` for `LabelledStructure`).
- Pulling the typing back along the isomorphism: the labelled structure of a linking `L` is
  certified with its own labels only if `L` joins dual atoms
  (`ProofLikeStructure.joinsDual_of_mixCertifiedAs`, `ProofLikeStructure.joinsDual_of_mllCertifiedAs`;
  no correctness hypothesis), through `ProofLikeStructure.joinsDual_of_wellTyped`, the converse of
  `ProofLikeStructure.wellTyped`.
- The converse that fails for #336's predicate: for a `CorrectMIX` linking `L` of a nonempty
  `Γ`, `MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔ ∃ L', LinkEquiv L L' ∧ JoinsDual Γ L'`
  (`mixCertifiedAs_iff`), equivalently `JoinsDual Γ L`, equivalently some derivation of `⊢ Γ` has
  the linking `L` up to `LinkEquiv` (`mixCertifiedAs_iff_exists_derivation`); and for a
  `CorrectMLL` linking, the MLL form (`mllCertifiedAs_iff`).
- The located Thms 6.11 and 6.14 of #339, certified form with fixed labels: with the labels of
  `typedSequent Γ L`, and with `seqLabel Γ` exactly when `JoinsDual Γ L`
  (`LocatedBasis.mixCertifiedAs_iff_joinsDual_of_proofLike`,
  `mllCertifiedAs_iff_joinsDual_of_strictOne`).

- **Independence of the linking.** Certification as `seqLabel Γ` with `⊢ Γ`, MLL+MIX or MLL,
  is invariant under `LinkEquiv` (`mixCertifiedAs_iff_of_linkEquiv`,
  `mllCertifiedAs_iff_of_linkEquiv`; certification supplies the correctness, through
  `correctMIX_of_mixCertifiedAs`, `correctMLL_of_mllCertifiedAs`), so for a proof-like `Φ` it does
  not depend on the witnessing linking (`LocatedProofLike.mixCertifiedAs_iff`,
  `LocatedProofLike.mllCertifiedAs_iff`, with #348's `LocatedProofLike.linkEquiv`; vehicles up to
  presentation).

**Not claimed.** ES2022 Thms 6.11 and 6.14 as printed (nor Thms 4.25 and 4.26 in fixed-label
form for arbitrary labellings); set sequents, compound axioms and cut; Def 4.6's equality
`S = ⟦π⟧` on the nose; that the conclusions can be matched in order.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## A fixed-labelling refinement of Def 4.24 -/

/-- **MLL+MIX-certified as `label` with `⊢ Γ`** (a fixed-labelling refinement of ES2022 Def 4.24, using Def 4.5's labelled structures,
read for #321's cut-free calculus with atomic axioms and list sequents): a derivation of `⊢ Γ`
whose translation is isomorphic to `p`, carrying `label` to the translation's labels. The order
of the conclusions is free: the isomorphism may permute them. -/
def MIXCertifiedAs {n : Nat} (p : ProofStructure n) (label : Fin n → Formula)
    (Γ : List Formula) : Prop :=
  ∃ d : Derivation Γ, LabelledIso p label d.translate

/-- **MLL-certified as `label` with `⊢ Γ`** (same reading): as `MIXCertifiedAs`, with a
derivation without MIX. -/
def MLLCertifiedAs {n : Nat} (p : ProofStructure n) (label : Fin n → Formula)
    (Γ : List Formula) : Prop :=
  ∃ d : Derivation Γ, d.MixFree ∧ LabelledIso p label d.translate

namespace LabelledStructure

/-- **A labelled structure is MLL+MIX-certified with `⊢ Γ`**: with its own labels. -/
def MIXCertified (T : LabelledStructure) (Γ : List Formula) : Prop :=
  MIXCertifiedAs T.p T.label Γ

/-- **A labelled structure is MLL-certified with `⊢ Γ`**: with its own labels. -/
def MLLCertified (T : LabelledStructure) (Γ : List Formula) : Prop :=
  MLLCertifiedAs T.p T.label Γ

/-- **The labelled structure of a linking** `L` of the leaves of `⊢ Γ`: `structureOf Γ L`, each
position labelled by its subformula of `Γ`. -/
def ofLinking (Γ : List Formula) (L : Links) : LabelledStructure :=
  ⟨_, structureOf Γ L, seqLabel Γ⟩

end LabelledStructure

variable {n : Nat} {p : ProofStructure n} {label : Fin n → Formula} {Γ : List Formula}

theorem MLLCertifiedAs.mixCertifiedAs (h : MLLCertifiedAs p label Γ) : MIXCertifiedAs p label Γ :=
  let ⟨d, _, hd⟩ := h
  ⟨d, hd⟩

/-- **#336's certification with `⊢ Γ` is the fixed-label one for some labelling.** -/
theorem mixCertifiableWith_iff_exists :
    MIXCertifiableWith p Γ ↔ ∃ label, MIXCertifiedAs p label Γ := Iff.rfl

/-- **#336's MLL-certification with `⊢ Γ` is the fixed-label one for some labelling.** -/
theorem mllCertifiableWith_iff_exists :
    MLLCertifiableWith p Γ ↔ ∃ label, MLLCertifiedAs p label Γ := Iff.rfl

/-- **MLL+MIX-certifiability (ES2022 Def 4.24) is some labelling's certification**, with some
sequent. -/
theorem mixCertifiable_iff_exists :
    MIXCertifiable p ↔ ∃ (label : Fin n → Formula) (Γ : List Formula),
      LabelledStructure.MIXCertified ⟨n, p, label⟩ Γ :=
  ⟨fun ⟨Γ, label, h⟩ => ⟨label, Γ, h⟩, fun ⟨label, Γ, h⟩ => ⟨Γ, label, h⟩⟩

/-- **MLL-certifiability (ES2022 Def 4.24) is some labelling's certification**, with some
sequent. -/
theorem mllCertifiable_iff_exists :
    MLLCertifiable p ↔ ∃ (label : Fin n → Formula) (Γ : List Formula),
      LabelledStructure.MLLCertified ⟨n, p, label⟩ Γ :=
  ⟨fun ⟨Γ, label, h⟩ => ⟨label, Γ, h⟩, fun ⟨label, Γ, h⟩ => ⟨Γ, label, h⟩⟩

/-- **The conclusions are labelled `Γ`**, up to order: the order convention. -/
theorem MIXCertifiedAs.conclusions_perm (hwf : p.WellFormed = true)
    (h : MIXCertifiedAs p label Γ) : (p.conclusions.map label).Perm Γ := by
  obtain ⟨d, f, hiso, hl⟩ := h
  have := hiso.conclusions_label_perm hwf hl
  rwa [d.translate_conclusions] at this

/-! ## Pulling the typing back -/

namespace ProofLikeStructure

variable {Γ Δ : List Formula} {L : Links}

/-- **A linking whose structure is typed by the labels of `Δ` joins dual atoms of `Δ`**, for `Δ`
with the skeleton of `Γ`: the converse of `wellTyped`. -/
theorem joinsDual_of_wellTyped (hL : IsLinking Γ L)
    (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton)
    (hty : (structureOf Γ L).WellTyped (seqLabel Δ) = true) : JoinsDual Δ L := by
  obtain ⟨-, -, lv, vp, -⟩ := layout_skeleton hsk
  have hlab : ∀ {x}, x ∈ leafVertices Γ 0 →
      ∃ C, IsVertex Δ x C ∧ seqLabel Δ (pos Γ (vertexPos Γ 0 0 x)) = C := fun {x} hx => by
    have hx' : x ∈ leafVertices Δ 0 := by rw [← lv 0]; exact hx
    obtain ⟨B, hB, C, hC, -⟩ := isLeaf_of_mem_leafVertices Δ 0 x hx'
    rw [Nat.sub_zero] at hB
    refine ⟨C, ⟨B, hB, hC⟩, ?_⟩
    have := vertexPos_lt' hx
    simp only [seqLabel, pos_val (Γ := Γ) (show vertexPos Γ 0 0 x < total Γ + 1 by omega)]
    rw [vp]
    exact (subAtSeq_vertexPos Δ 0 0 x (Nat.zero_le _) (by rw [Nat.sub_zero]; exact hB) hC).2
  intro e he
  obtain ⟨h₁, h₂⟩ := mem_leafVertices hL he
  obtain ⟨C₁, hC₁, e₁⟩ := hlab h₁
  obtain ⟨C₂, hC₂, e₂⟩ := hlab h₂
  have hax := ((ProofStructure.wellTyped_iff _ _).mp hty).1 (axiomOf Γ e)
    (List.mem_map_of_mem (f := axiomOf Γ) he)
  simp only [axiomOf, e₁, e₂] at hax
  exact ⟨C₁, hC₁, hax.1, hax.2 ▸ hC₂⟩

/-- **Certified with its own labels only if it joins dual atoms**: the typing of the
translation (`Derivation.translate_wellTyped`) pulled back along the labelled isomorphism. No
correctness hypothesis. -/
theorem joinsDual_of_mixCertifiedAs (hL : IsLinking Γ L)
    (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton)
    (h : MIXCertifiedAs (structureOf Γ L) (seqLabel Δ) Δ) : JoinsDual Δ L := by
  obtain ⟨d, f, hiso, hl⟩ := h
  have := hiso.wellTyped_eq (wellFormed hL) hl
  rw [d.translate_wellTyped] at this
  exact joinsDual_of_wellTyped hL hsk this.symm

/-- **Certified with its own labels, MLL, only if it joins dual atoms.** -/
theorem joinsDual_of_mllCertifiedAs (hL : IsLinking Γ L)
    (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton)
    (h : MLLCertifiedAs (structureOf Γ L) (seqLabel Δ) Δ) : JoinsDual Δ L :=
  joinsDual_of_mixCertifiedAs hL hsk h.mixCertifiedAs

/-- **A `CorrectMIX` linking is MLL+MIX-certified as the labels of any sequent of its skeleton
whose atoms it joins dually**: `mixCertifiableWith_of_skeleton` with the labelling `seqLabel Δ`
kept. -/
theorem mixCertifiedAs_of_skeleton (hL : IsLinking Γ L)
    (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton) (hd : JoinsDual Δ L) (hne : Γ ≠ [])
    (hc : (structureOf Γ L).CorrectMIX = true) :
    MIXCertifiedAs (structureOf Γ L) (seqLabel Δ) Δ := by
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
  exact ⟨d, f, hiso, hl⟩

/-- **A `CorrectMLL` linking is MLL-certified as the labels of any sequent of its skeleton whose
atoms it joins dually**: `mllCertifiableWith_of_skeleton` with the labelling `seqLabel Δ`
kept. -/
theorem mllCertifiedAs_of_skeleton (hL : IsLinking Γ L)
    (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton) (hd : JoinsDual Δ L)
    (hc : (structureOf Γ L).CorrectMLL = true) :
    MLLCertifiedAs (structureOf Γ L) (seqLabel Δ) Δ := by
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
  exact ⟨d, hmf, f, hiso, hl⟩

end ProofLikeStructure

/-! ## Certified in place exactly when typed in place -/

section InPlace

variable {Γ : List Formula} {L : Links}

/-- **A `CorrectMIX` linking of a nonempty `⊢ Γ` is MLL+MIX-certified with its own labels
exactly when it joins dual atoms of `Γ`** (a fixed-labelling refinement of ES2022 Def 4.24, read
for #321's calculus; conclusions up to order). -/
theorem mixCertifiedAs_iff_joinsDual (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hc : (structureOf Γ L).CorrectMIX = true) :
    MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔ JoinsDual Γ L :=
  ⟨joinsDual_of_mixCertifiedAs hL rfl, fun hd => mixCertifiedAs_of_skeleton hL rfl hd hne hc⟩

/-- **The converse that fails for #336's predicate holds with fixed labels**: a `CorrectMIX`
linking of a nonempty `⊢ Γ` is MLL+MIX-certified as `seqLabel Γ` with `⊢ Γ` exactly when some
`LinkEquiv`-variant of it joins dual atoms of `Γ`. Compare
`ProofLikeTypingExamples.not_joinsDual_of_certifiable` (`Calibration`), for
`MIXCertifiableWith`. -/
theorem mixCertifiedAs_iff (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hc : (structureOf Γ L).CorrectMIX = true) :
    MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔ ∃ L', LinkEquiv L L' ∧ JoinsDual Γ L' :=
  (mixCertifiedAs_iff_joinsDual hne hL hc).trans
    ⟨fun hd => ⟨L, LinkEquiv.refl _, hd⟩, fun ⟨_, hLL', hd⟩ => hd.of_linkEquiv hLL'.symm⟩

/-- **Certified in place exactly when typed in place**: for a `CorrectMIX` linking of a nonempty
`⊢ Γ`, certification as `seqLabel Γ` with `⊢ Γ` holds exactly when some derivation of `⊢ Γ`
has the linking up to orientation and order. -/
theorem mixCertifiedAs_iff_exists_derivation (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hc : (structureOf Γ L).CorrectMIX = true) :
    MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔ ∃ d : Derivation Γ, LinkEquiv d.linking L :=
  (mixCertifiedAs_iff hne hL hc).trans (exists_derivation_iff_joinsDual hne hL hc).symm

/-- **The MLL form**: a `CorrectMLL` linking of `⊢ Γ` is MLL-certified as `seqLabel Γ` with
`⊢ Γ` exactly when some `LinkEquiv`-variant of it joins dual atoms of `Γ`. -/
theorem mllCertifiedAs_iff (hL : IsLinking Γ L) (hc : (structureOf Γ L).CorrectMLL = true) :
    MLLCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔ ∃ L', LinkEquiv L L' ∧ JoinsDual Γ L' :=
  ⟨fun h => ⟨L, LinkEquiv.refl _, joinsDual_of_mllCertifiedAs hL rfl h⟩,
    fun ⟨_, hLL', hd⟩ => mllCertifiedAs_of_skeleton hL rfl (hd.of_linkEquiv hLL'.symm) hc⟩

/-- **The labelled structure of a linking**, in the form of `mixCertifiedAs_iff`. -/
theorem LabelledStructure.mixCertified_ofLinking_iff (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hc : (structureOf Γ L).CorrectMIX = true) :
    (LabelledStructure.ofLinking Γ L).MIXCertified Γ ↔ ∃ L', LinkEquiv L L' ∧ JoinsDual Γ L' :=
  mixCertifiedAs_iff hne hL hc

end InPlace

/-! ## Independence of the linking up to `LinkEquiv` -/

namespace ProofLikeStructure

variable {Γ : List Formula} {L L' : Links}

/-- **Certified with its own labels only if `CorrectMIX`**: the translation's structure is
`CorrectMIX` (`Derivation.correctMIX`, along `Derivation.translate_iso`), and the isomorphism
carries it back. -/
theorem correctMIX_of_mixCertifiedAs (hL : IsLinking Γ L)
    (h : MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ) :
    (structureOf Γ L).CorrectMIX = true := by
  obtain ⟨d, f, hiso, -⟩ := h
  obtain ⟨g, hg, -⟩ := d.translate_iso
  rw [← hiso.correctMIX_eq (wellFormed hL), ← hg.correctMIX_eq d.translate_wellFormed]
  exact d.correctMIX

/-- **MLL-certified with its own labels only if `CorrectMLL`**: as
`correctMIX_of_mixCertifiedAs`, with `Derivation.correctMLL`. -/
theorem correctMLL_of_mllCertifiedAs (hL : IsLinking Γ L)
    (h : MLLCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ) :
    (structureOf Γ L).CorrectMLL = true := by
  obtain ⟨d, hm, f, hiso, -⟩ := h
  obtain ⟨g, hg, -⟩ := d.translate_iso
  rw [← hiso.correctMLL_eq (wellFormed hL), ← hg.correctMLL_eq d.translate_wellFormed]
  exact d.correctMLL hm

/-- **Certification as `seqLabel Γ` with `⊢ Γ` is invariant under `LinkEquiv`**: two linkings of
`⊢ Γ` equal up to the order and the orientation of their pairs are MLL+MIX-certified with their
own labels together. No correctness hypothesis: certification supplies `CorrectMIX` and
`JoinsDual`. -/
theorem mixCertifiedAs_of_linkEquiv (hL : IsLinking Γ L) (hL' : IsLinking Γ L')
    (h : LinkEquiv L L') (hc : MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ) :
    MIXCertifiedAs (structureOf Γ L') (seqLabel Γ) Γ := by
  have hmix : (structureOf Γ L').CorrectMIX = true := by
    rw [(isoVia_id_of_linkEquiv h).correctMIX_eq (wellFormed hL)]
    exact correctMIX_of_mixCertifiedAs hL hc
  exact mixCertifiedAs_of_skeleton hL' rfl ((joinsDual_of_mixCertifiedAs hL rfl hc).of_linkEquiv h)
    (let ⟨d, _⟩ := hc; d.ne_nil) hmix

/-- **MLL-certification as `seqLabel Γ` with `⊢ Γ` is invariant under `LinkEquiv`.** -/
theorem mllCertifiedAs_of_linkEquiv (hL : IsLinking Γ L) (hL' : IsLinking Γ L')
    (h : LinkEquiv L L') (hc : MLLCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ) :
    MLLCertifiedAs (structureOf Γ L') (seqLabel Γ) Γ := by
  have hmll : (structureOf Γ L').CorrectMLL = true := by
    rw [(isoVia_id_of_linkEquiv h).correctMLL_eq (wellFormed hL)]
    exact correctMLL_of_mllCertifiedAs hL hc
  exact mllCertifiedAs_of_skeleton hL' rfl ((joinsDual_of_mllCertifiedAs hL rfl hc).of_linkEquiv h)
    hmll

theorem mixCertifiedAs_iff_of_linkEquiv (hL : IsLinking Γ L) (hL' : IsLinking Γ L')
    (h : LinkEquiv L L') :
    MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔
      MIXCertifiedAs (structureOf Γ L') (seqLabel Γ) Γ :=
  ⟨mixCertifiedAs_of_linkEquiv hL hL' h, mixCertifiedAs_of_linkEquiv hL' hL h.symm⟩

theorem mllCertifiedAs_iff_of_linkEquiv (hL : IsLinking Γ L) (hL' : IsLinking Γ L')
    (h : LinkEquiv L L') :
    MLLCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔
      MLLCertifiedAs (structureOf Γ L') (seqLabel Γ) Γ :=
  ⟨mllCertifiedAs_of_linkEquiv hL hL' h, mllCertifiedAs_of_linkEquiv hL' hL h.symm⟩

end ProofLikeStructure

/-- **For a proof-like `Φ`, certification does not depend on the witnessing linking**: if the
vehicles of two linkings `L`, `L'` of `⊢ Γ` both present `Φ` (#315's `LocatedProofLike`, ES2022
Def 6.9 read at the stable sites; a reading, not the source's definition; vehicles up to
presentation), then `structureOf Γ L` is MLL+MIX-certified as `seqLabel Γ` with `⊢ Γ` exactly
when `structureOf Γ L'` is. By `LocatedProofLike.linkEquiv` and `mixCertifiedAs_iff_of_linkEquiv`;
no basis, membership or correctness hypothesis. -/
theorem LocatedProofLike.mixCertifiedAs_iff {Γ : List Formula} {Φ : RawConstellation signature}
    {L L' : Links} (hL : IsLinking Γ L) (hL' : IsLinking Γ L')
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hΦ' : Φ.PresentationEquivalent (linkingVehicle L')) :
    MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔
      MIXCertifiedAs (structureOf Γ L') (seqLabel Γ) Γ :=
  mixCertifiedAs_iff_of_linkEquiv hL hL' (LocatedProofLike.linkEquiv hL hL' hΦ hΦ')

/-- **The MLL form**: for a proof-like `Φ`, MLL-certification as `seqLabel Γ` does not depend on
the witnessing linking. -/
theorem LocatedProofLike.mllCertifiedAs_iff {Γ : List Formula} {Φ : RawConstellation signature}
    {L L' : Links} (hL : IsLinking Γ L) (hL' : IsLinking Γ L')
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hΦ' : Φ.PresentationEquivalent (linkingVehicle L')) :
    MLLCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔
      MLLCertifiedAs (structureOf Γ L') (seqLabel Γ) Γ :=
  mllCertifiedAs_iff_of_linkEquiv hL hL' (LocatedProofLike.linkEquiv hL hL' hΦ hΦ')

/-! ## The located Thms 6.11 and 6.14, with fixed labels -/

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **The located Thm 6.11, certified form with fixed labels** (a reconstruction, not ES2022
Thm 6.11 as printed; #339's `mixCertifiableWith_typedSequent_of_proofLike` with the labelling
kept): over a located basis of the linear base with #307's atomic test condition, if `Φ`
presents the vehicle of a linking `L` of the leaves of a nonempty `Γ` and `Φ ∈ ⟦⊢ Γ⟧` (counting
classes, stable sites), then `structureOf Γ L` is MLL+MIX-certified as the labels of
`typedSequent Γ L` with that sequent. -/
theorem mixCertifiedAs_typedSequent_of_proofLike (hΩ : Ω.AtomicTestCondition)
    {Γ : List Formula} (hne : Γ ≠ []) {L : Links} (hL : IsLinking Γ L)
    {Φ : RawConstellation signature} (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hmem : (Ω.sequent Γ).carrier Φ) :
    MIXCertifiedAs (structureOf Γ L) (seqLabel (typedSequent Γ L)) (typedSequent Γ L) :=
  mixCertifiedAs_of_skeleton hL skeleton_typedSequent.symm (joinsDual_typedSequent hL) hne
    (Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl hΦ hmem)

/-- **The located Thm 6.11 with `Γ`'s own labels holds exactly under `JoinsDual Γ L`**: under
the hypotheses of `mixCertifiedAs_typedSequent_of_proofLike`, `structureOf Γ L` is
MLL+MIX-certified as `seqLabel Γ` with `⊢ Γ` exactly when `L` joins dual atoms of `Γ`. Membership
does not supply `JoinsDual` (`FixedLabelCertificationExamples`, over `oneRayBasis`). -/
theorem mixCertifiedAs_iff_joinsDual_of_proofLike (hΩ : Ω.AtomicTestCondition)
    {Γ : List Formula} (hne : Γ ≠ []) {L : Links} (hL : IsLinking Γ L)
    {Φ : RawConstellation signature} (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hmem : (Ω.sequent Γ).carrier Φ) :
    MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔ JoinsDual Γ L :=
  mixCertifiedAs_iff_joinsDual hne hL (Ω.correctMIX_of_proofLike_skeleton hΩ hL rfl hΦ hmem)

/-- **Typed, under `JoinsDual Γ L`**: certified as `seqLabel Γ` with `⊢ Γ` itself. -/
theorem mixCertifiedAs_of_proofLike_joinsDual (hΩ : Ω.AtomicTestCondition)
    {Γ : List Formula} (hne : Γ ≠ []) {L : Links} (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    {Φ : RawConstellation signature} (hΦ : Φ.PresentationEquivalent (linkingVehicle L))
    (hmem : (Ω.sequent Γ).carrier Φ) : MIXCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ :=
  (Ω.mixCertifiedAs_iff_joinsDual_of_proofLike hΩ hne hL hΦ hmem).mpr hd

end LocatedBasis

/-- **The located Thm 6.14, certified form with fixed labels** (a reconstruction, not ES2022
Thm 6.14 as printed; #339's `mllCertifiableWith_typedSequent_of_strictOne` with the labelling
kept): if `Φ` presents the vehicle of a linking `L` of the leaves of `Γ` and lies in #337's
`StrictOne Γ` (counting classes, stable sites), then `structureOf Γ L` is MLL-certified as the
labels of `typedSequent Γ L` with that sequent. -/
theorem mllCertifiedAs_typedSequent_of_strictOne {Γ : List Formula} {L : Links}
    (hL : IsLinking Γ L) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) (h1 : StrictOne Γ Φ) :
    MLLCertifiedAs (structureOf Γ L) (seqLabel (typedSequent Γ L)) (typedSequent Γ L) :=
  mllCertifiedAs_of_skeleton hL skeleton_typedSequent.symm (joinsDual_typedSequent hL)
    ((correctMLL_iff_strictOne_of_linking hL hΦ).mpr h1)

/-- **The located Thm 6.14 with `Γ`'s own labels holds exactly under `JoinsDual Γ L`**: under
the hypotheses of `mllCertifiedAs_typedSequent_of_strictOne`, `structureOf Γ L` is MLL-certified
as `seqLabel Γ` with `⊢ Γ` exactly when `L` joins dual atoms of `Γ`. -/
theorem mllCertifiedAs_iff_joinsDual_of_strictOne {Γ : List Formula} {L : Links}
    (hL : IsLinking Γ L) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) (h1 : StrictOne Γ Φ) :
    MLLCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔ JoinsDual Γ L :=
  ⟨joinsDual_of_mllCertifiedAs hL rfl, fun hd => mllCertifiedAs_of_skeleton hL rfl hd
    ((correctMLL_iff_strictOne_of_linking hL hΦ).mpr h1)⟩

/-- **Typed, under `JoinsDual Γ L`**: MLL-certified as `seqLabel Γ` with `⊢ Γ` itself. -/
theorem mllCertifiedAs_of_strictOne_joinsDual {Γ : List Formula} {L : Links}
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) (h1 : StrictOne Γ Φ) :
    MLLCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ :=
  (mllCertifiedAs_iff_joinsDual_of_strictOne hL hΦ h1).mpr hd

end TranscendentalSyntax.MLL
