import Experiments.CaseTyped.LiteralCopyLaw
import Experiments.CaseTyped.DeterminacyCalibration

/-!
# R_c⁺: the literal copy law's calibration

(Module docstring: to be completed.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## VDT's padded identity -/

section PaddedIdentity

/-- **VDT's padded identity is #492's** (calibration; ledger G1.D4): `idArrowPadded`, the
`Fixtures` statement's datum, is `calPaddedIdentity`, `CaseTyped.DeterminacyCalibration`'s. -/
theorem idArrowPadded_eq : Fixtures.idArrowPadded = calPaddedIdentity := by
  funext k
  match k with
  | 0 =>
    exact congrArg some (Sigma.ext rfl (heq_of_eq (funext fun j => match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl)))
  | k + 1 => rfl

/-- **The padded identity has a pad** (calibration; ledger G1.D4): its third ray, `l`. -/
theorem not_padFree_idArrowPadded : ¬ PadFree Fixtures.idArrowPadded :=
  fun h => h 0 2 Fixtures.lTerm rfl (plainTerm_branchTerm _)

/-- **The padded identity is R_c-admissible, exhaustive and a member, at every assignment of `2` to
the arrow's atoms** (calibration; ledger G1.D4; VDT report l. 199: "It is a typed, determinate,
exhaustive member"): `calPaddedIdentity_caseArrow`'s argument, at any `κ`, `a`, `b`. -/
theorem idArrowPadded_admissible {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    RcAdmissible κ (arrowPlacement a b) Fixtures.idArrowPadded ∧
      ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) Fixtures.two
        Fixtures.idArrowPadded ∧
      arrowSequent κ a b Fixtures.idArrowPadded := by
  rw [idArrowPadded_eq]
  have hpads : ∀ r ∈ [branchTerm Branch.left],
      R00Payload genSignature (calCtx Fixtures.two Fixtures.two) r := fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨plainTerm_branchTerm _, fun y hy => absurd hy
      (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _) y), noGenCtor_branchTerm _⟩
  have hsh : RcShaped κ (arrowPlacement a b) calPaddedIdentity :=
    rcShaped_calOneStar (Γ := calCtx Fixtures.two Fixtures.two) ha hb
      (.var ⟨rfl, sortInhabited_gen _⟩) (.var ⟨rfl, sortInhabited_gen _⟩) hpads
  have hadm : RcAdmissible κ (arrowPlacement a b) calPaddedIdentity := by
    refine ⟨hsh, fun k s hs Γ _ x τ j _ hx => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_of_calOneStar hs
    refine ⟨⟨0, by decide⟩, rootSite 0, .var 0, inputSite_arrow_iff.mpr rfl, rfl, ?_⟩
    match j, hx with
    | ⟨0, _⟩, hx => exact hasVar_of_hasVar_siteRay hx
    | ⟨1, _⟩, hx => exact hasVar_of_hasVar_siteRay hx
    | ⟨2, _⟩, hx =>
      exact (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm .left) x hx).elim
    | ⟨n + 3, hn⟩, _ => exact absurd hn (by simp [calArrowStar])
  have hex : ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) Fixtures.two
      calPaddedIdentity := fun v hv =>
    ⟨0, _, calCtx Fixtures.two Fixtures.two, ⟨0, by decide⟩, .var 0, rfl,
      calArrowStar_typed ha hb (.var ⟨rfl, sortInhabited_gen _⟩)
        (.var ⟨rfl, sortInhabited_gen _⟩) hpads, rfl, fun _ => v, (fun x s hx => by
          unfold calCtx at hx
          split at hx
          · cases hx
            exact hv
          · split at hx
            · cases hx
              exact hv
            · cases hx), rfl⟩
  exact ⟨hadm, hex, (arrowSequent_iff_exhaustiveAt ha hb hsh).mpr hex⟩

/-- **VDT's padded identity, in `⅋` form: its copy composites are `≃_c` and `~E`, but not `~ps`**
(calibration; ledger G1.D4; VDT report ll. 198–205: "(f⅋f)∘δ carries pad(l) twice, δ∘f once";
"The two sides are not ~ps. They are equal up to ~E and ≃_c"): the `⅋` clause of
`Fixtures.fixturePaddedIdentity`. Both composites have executions (`parPair_executions`); every two
are `≃_c`, `R_f` being functional (`copy_law`), `~E`, `f` being literally determinate
(`parPair_erasedEquivalent_iff`), and not `~ps`, `f` having a pad
(`parPair_plainSiteEquivalent_iff`): each pair, not only the composites. -/
theorem idArrowPadded_par (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.idArrowPadded
        (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
      (∃ E₂, WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
        (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
        (parTwice ρ₀ ρ₁ Fixtures.idArrowPadded) E₂) ∧
      ∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.idArrowPadded
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ Fixtures.idArrowPadded) E₂ →
        EquivC ((Location.single (rootSite 0) Fixtures.two).union
            ((Location.single (leafSite 3 .left) Fixtures.two).union
              (Location.single (leafSite 3 .right) Fixtures.two))) E₁ E₂ ∧
          LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂ := by
  have ha : calKappa Fixtures.two Fixtures.two 0 = some Fixtures.two := rfl
  have hb : calKappa Fixtures.two Fixtures.two 1 = some Fixtures.two := rfl
  obtain ⟨hadm, -, -⟩ := idArrowPadded_admissible ha hb
  have hne : ∃ k, (Fixtures.idArrowPadded k).isSome = true := ⟨0, rfl⟩
  obtain ⟨hE₁, hE₂⟩ := parPair_executions hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb
    hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i hρ₁o
  refine ⟨hE₁, hE₂, fun E₁ E₂ h₁ h₂ => ⟨?_, ?_, fun h => ?_⟩⟩
  · exact (copy_law hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb hadm.toRcShaped hne
      hρ₀i hρ₀o hρ₁i hρ₁o).mpr (functional_of_rcAdmissible ha hb hadm) E₁ E₂ h₁ h₂
  · exact (parPair_erasedEquivalent_iff ha hb hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mpr
      hadm.determinate
  · exact not_padFree_idArrowPadded
      ((parPair_plainSiteEquivalent_iff ha hb hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mp h).1

end PaddedIdentity

end TranscendentalSyntax.MLL.CaseTyped
