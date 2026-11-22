import TranscendentalSyntax.FixedLabelCertification
import TranscendentalSyntax.LocatedOneClassCompleteness

/-!
# One-class certification with fixed labels: typing exactly under `JoinsDual`

#58 (C3), the PR proposed by the atom-index study (posted on #58, issue comment 7075458421): the
one-class companion of #344's `mllCertifiedAs_iff_joinsDual_of_strictOne`. Each item is a
reconstruction (#58's evidence label 6), counting classes, on the library's ray-injective
execution, which ES2022 Def 2.16 does not ask for, at the stable sites (`stableLocations`,
`selectStable`), in #292's linear universe `𝒰_L`, with #342's `O¹_L` (`OneAt`) for #350's
one-class semantics `⟦⊢ Γ⟧¹`. Certification is #344's fixed-labelling refinement of ES2022
Def 4.24, for #321's cut-free calculus (atomic axioms, list sequents), conclusions up to order.

**The reading: (c) of the study.** Atom typing is syntactic, the condition `JoinsDual Γ L`, and
the one-class semantics is read as a *skeleton-and-polarity* semantics: for a linking `L`
that is assumed `IsLinking Γ L` and `PolarityOriented Γ L` (the linking shape and the polarity of
each link are inputs), membership of its polarised vehicle in `⟦⊢ Γ⟧¹` under `AtomicTests` supplies
switching correctness, not the atom indices. The counterexamples are for `atomBasis`; the
study's argument that no nondegenerate basis discriminates indices is partly by hand, so no
universal index-blindness is claimed, and payload-coupled semantics (the study's (b2)) are not
excluded. The study's reason is that the wire factorises: located rays at the stable sites are
`±s_ℓ(x)` with variable payloads, so every diagram unifies and classes are graph components; a
link star `[+s_u(X), −s_v(X)]` is then a cut vertex between the test pieces at `u` and at `v`,
which meet it independently, so realising `(i, i)` and `(j, j)` realises `(i, j)` (proved for MIX
as #304's `LocatedBasis.not_separates`; for one class by hand in the study, §2). Index-labelled
sites ((a)) and index-carrying locations ((b1)) only rename sites for a fixed `Γ`; the study
records that index sensitivity would need payload instances ((b2)), at the cost of a parallel
universe under the one-class stack. Here nothing in the semantics changes; the theorems state
what it does certify.

**Polarity orientation** (`PolarityOriented`). `PolarityOriented Γ L`: each pair of `L` goes from
a leaf labelled by a positive atom `Xᵢ` to a leaf labelled by a negative atom `Xⱼ^⊥`, the indices
free. It is what #356's flip needs and all that membership can see.
- Under `JoinsDual`, #353's orientation is polarity-oriented (`polarityOriented_orient`), and a
  polarity-oriented linking is its own orientation (`PolarityOriented.orient_eq`).
- For a polarity-oriented linking, `JoinsDual` is exactly equality of the two indices of each
  pair (`PolarityOriented.joinsDual_iff`): the part membership does not supply.

**What is proved** (Lean).
- **The vehicles correspond** (`flipAt_oneLinkingVehicle_of_oriented`): for a polarity-oriented
  linking, the flip at the negative leaves of #315's vehicle is #350's polarised vehicle; #356's
  `flipAt_orient` is the case `orient Γ L` under `JoinsDual` (`flipAt_orient_of_joinsDual`).
- **Membership gives `CorrectMLL` without `JoinsDual`**
  (`OneClassBasis.correctMLL_of_mem_of_oriented`): over a one-class basis with #357's
  `AtomicTests`, for a polarity-oriented linking `L` of the leaves of `⊢ Γ` whose polarised vehicle
  lies in `⟦⊢ Γ⟧¹`, the structure is `CorrectMLL`. Route: #357's `sequent_subset_strictOneP`,
  #356's `strictOneP_iff`, the flip above, and #337's `correctMLL_iff_strictOne_of_linking`.
- **Certified with its typed sequent** (`OneClassBasis.mllCertifiedAs_typedSequent_of_mem`): under
  the same hypotheses, `structureOf Γ L` is MLL-certified as the labels of `typedSequent Γ L`
  with that sequent, by #344's `mllCertifiedAs_typedSequent_of_strictOne`.
- **Typing is exactly `JoinsDual`** (`OneClassBasis.mllCertifiedAs_iff_joinsDual_of_mem`): under
  the same hypotheses, it is MLL-certified as `seqLabel Γ` with `⊢ Γ` exactly when `JoinsDual Γ L`.
  The one-class counterpart of #344's `mixCertifiedAs_iff_joinsDual`.

**Not claimed.**
- ES2022 Thm 6.14 or Def 6.1 as printed (nor Def 6.13 or Lemma 6.8).
- Typing recovered from interaction: `JoinsDual` is exactly what membership does not supply
  (`LocatedOneClassCertificationExamples`).
- Index-sensitive sites or payloads; the study's §§3 and 5 record why (a) and (b1) cannot help and
  what (b2) would cost.
- The refutations beyond `atomBasis`: the calibration's are over `atomBasis` only, and whether a
  basis with `AtomicTests` and different atom behaviours rejects the crossed linking is open (the
  study's §5, item 5).
- Cut, units, the reading on sets of entries, set sequents.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## Polarity orientation -/

/-- **A linking oriented by polarity**: each pair goes from a leaf labelled `Xᵢ` to a leaf labelled
`Xⱼ^⊥`, the indices free. Weaker than #353's typed orientation, which asks `i = j`. -/
def PolarityOriented (Γ : List Formula) (L : Links) : Prop :=
  ∀ e ∈ L, (∃ i, IsVertex Γ e.1 (.atom i)) ∧ ∃ j, IsVertex Γ e.2 (.negAtom j)

/-- **Under `JoinsDual`, #353's orientation is polarity-oriented** (`orient_typed`). -/
theorem polarityOriented_orient {Γ : List Formula} {L : Links} (hd : JoinsDual Γ L) :
    PolarityOriented Γ (orient Γ L) := fun e he =>
  let ⟨i, h₁, h₂⟩ := orient_typed hd e he
  ⟨⟨i, h₁⟩, ⟨i, h₂⟩⟩

/-- **A polarity-oriented linking is its own orientation.** -/
theorem PolarityOriented.orient_eq {Γ : List Formula} {L : Links} (ho : PolarityOriented Γ L) :
    orient Γ L = L :=
  orient_eq_self fun e he => (ho e he).1

/-- **For a polarity-oriented linking, `JoinsDual` is equality of the indices**: what membership
does not supply. -/
theorem PolarityOriented.joinsDual_iff {Γ : List Formula} {L : Links}
    (ho : PolarityOriented Γ L) :
    JoinsDual Γ L ↔ ∀ e ∈ L, ∃ i, IsVertex Γ e.1 (.atom i) ∧ IsVertex Γ e.2 (.negAtom i) := by
  refine ⟨fun hd => ?_, fun h e he => ?_⟩
  · have h := orient_typed hd
    rwa [ho.orient_eq] at h
  · obtain ⟨i, h₁, h₂⟩ := h e he
    exact ⟨.atom i, h₁, rfl, h₂⟩

/-! ## The vehicles correspond -/

/-- **For a polarity-oriented linking, the flip at the negative leaves turns #315's vehicle into
the polarised one**: #356's `flipAt_linkingVehicle`, which asks only for the signs of the ends. -/
theorem flipAt_oneLinkingVehicle_of_oriented {Γ : List Formula} {L : Links}
    (ho : PolarityOriented Γ L) :
    flipAt (negLeafSites Γ) (linkingVehicle L) = oneLinkingVehicle L :=
  flipAt_linkingVehicle fun e he => by
    obtain ⟨⟨i, h₁⟩, ⟨j, h₂⟩⟩ := ho e he
    refine ⟨fun ⟨x, k, hx, hxe⟩ => ?_, ⟨e.2, j, h₂, rfl⟩⟩
    cases StableSite.address.inj hxe
    cases isVertex_functional h₁ hx

/-- **#356's `flipAt_orient` is the case `orient Γ L` under `JoinsDual`.** -/
theorem flipAt_orient_of_joinsDual {Γ : List Formula} {L : Links} (hd : JoinsDual Γ L) :
    flipAt (negLeafSites Γ) (linkingVehicle (orient Γ L)) = oneLinkingVehicle (orient Γ L) :=
  flipAt_oneLinkingVehicle_of_oriented (polarityOriented_orient hd)

/-! ## Certification from membership -/

namespace OneClassBasis

variable {Ω : OneClassBasis} {Γ : List Formula} {L : Links}

/-- **Membership in `⟦⊢ Γ⟧¹` puts #315's vehicle in #337's `StrictOne Γ`**, for a
polarity-oriented linking, under `AtomicTests` (#357's `sequent_subset_strictOneP`, #356's
`strictOneP_iff`, then the flip). No `JoinsDual`. -/
theorem strictOne_of_mem_of_oriented (hA : Ω.AtomicTests) (ho : PolarityOriented Γ L)
    (hV : Ω.sequent Γ (oneLinkingVehicle L)) : StrictOne Γ (linkingVehicle L) := by
  have h := (strictOneP_iff Γ _).mp (sequent_subset_strictOneP hA hV)
  rwa [← flipAt_oneLinkingVehicle_of_oriented ho, flipAt_flipAt] at h

/-- **Membership gives `CorrectMLL` without `JoinsDual`**: over a one-class basis with
`AtomicTests`, for a polarity-oriented linking `L` of the leaves of `⊢ Γ` whose polarised vehicle
lies in `⟦⊢ Γ⟧¹`, the structure is `CorrectMLL` (#337's `correctMLL_iff_strictOne_of_linking`).
#357's `correctMLL_of_mem` is the case `orient Γ L` under `JoinsDual`. -/
theorem correctMLL_of_mem_of_oriented (hA : Ω.AtomicTests) (hL : IsLinking Γ L)
    (ho : PolarityOriented Γ L) (hV : Ω.sequent Γ (oneLinkingVehicle L)) :
    (structureOf Γ L).CorrectMLL = true :=
  (correctMLL_iff_strictOne_of_linking hL ⟨.refl _⟩).mpr (strictOne_of_mem_of_oriented hA ho hV)

/-- **Certified with its typed sequent** (the skeleton-and-polarity reading; a reconstruction, not
ES2022 Thm 6.14 as printed): over a one-class basis with `AtomicTests`, for a polarity-oriented
linking `L` of the leaves of `⊢ Γ` whose polarised vehicle lies in `⟦⊢ Γ⟧¹` (counting classes,
stable sites), `structureOf Γ L` is MLL-certified as the labels of `typedSequent Γ L` with that
sequent (#344's `mllCertifiedAs_typedSequent_of_strictOne`). No `JoinsDual`: the typed sequent has
`Γ`'s skeleton and polarities, its indices read off the links. -/
theorem mllCertifiedAs_typedSequent_of_mem (hA : Ω.AtomicTests) (hL : IsLinking Γ L)
    (ho : PolarityOriented Γ L) (hV : Ω.sequent Γ (oneLinkingVehicle L)) :
    MLLCertifiedAs (structureOf Γ L) (seqLabel (typedSequent Γ L)) (typedSequent Γ L) :=
  mllCertifiedAs_typedSequent_of_strictOne hL ⟨.refl _⟩ (strictOne_of_mem_of_oriented hA ho hV)

/-- **Typing is exactly `JoinsDual`** (the skeleton-and-polarity reading; a reconstruction, not
ES2022 Thm 6.14 as printed): under the hypotheses of `mllCertifiedAs_typedSequent_of_mem`,
`structureOf Γ L` is MLL-certified as `seqLabel Γ` with `⊢ Γ` exactly when `L` joins dual atoms of
`Γ`. The one-class counterpart of #344's `mixCertifiedAs_iff_joinsDual`; membership does not
supply `JoinsDual` (`LocatedOneClassCertificationExamples`, over `atomBasis`). -/
theorem mllCertifiedAs_iff_joinsDual_of_mem (hA : Ω.AtomicTests) (hL : IsLinking Γ L)
    (ho : PolarityOriented Γ L) (hV : Ω.sequent Γ (oneLinkingVehicle L)) :
    MLLCertifiedAs (structureOf Γ L) (seqLabel Γ) Γ ↔ JoinsDual Γ L :=
  mllCertifiedAs_iff_joinsDual_of_strictOne hL ⟨.refl _⟩ (strictOne_of_mem_of_oriented hA ho hV)

end OneClassBasis

end TranscendentalSyntax.MLL
