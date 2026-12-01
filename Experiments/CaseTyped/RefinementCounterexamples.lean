import Experiments.CaseTyped.Targets

/-!
# R_c⁺: VH's counterexamples to η-ref, and what each breaks

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration of F2, relational invariance
(`CaseTyped.RelationalInvariance`; plan issuecomment-7284732686, §3, F2): it proves what VH's
counterexamples A1, A1b, A2 and A3 (VH report ll. 59–70; the fixtures `Fixtures.fixtureA1`,
`fixtureA1b`, `fixtureA2` and `fixtureA3` of `CaseTyped.Targets`) break, each a hypothesis of RIT or
of the repaired η-ref.

**What it proves.**
- `Fixtures.not_psh_a1Refined` (A1): the refinement `{[+d1(â), +d2(â)], [+d1(b̂), +d2(b̂)]}` of
  `σ = [+d1(u), +d2(u)]` fails every test, `[−d1(â)] ⊎ [−d2(â)]` included: each copy is an
  alternative of two splits, so H3_c's clause (i) fails (`Fixtures.not_splitsWellShaped_a1Refined`).
  The source pair corresponds to the refined one ray for ray (one star for two, the same partners
  and ground tuples, the labels kept apart; `Fixtures.a1Correspondence`, in
  `CaseTyped.TreeCalibration`), so A1 shows that RIT needs the target pair in `𝒰_c`
  (`RelationalCorrespondence.psh_of`), and the repaired η-ref its `NewSplit.onlyGuard`.
- `Fixtures.fixtureA1b_holds` (A1b): the refinement of `[+d1(u), +d2(v)]` at `u` fails every test,
  by H3_c (i) again; it breaks the same clause of `NewSplit` (`σ` has `+` rays at two case-typed
  sites).
- `Fixtures.not_psh_a2Refined` (A2): the refinement of `σ = [+i(u), −y(l), −y(r)]` fails
  `[−i(â)] ⊎ [+y(l)] ⊎ [+y(r)]`: its two `−y` rays fall in one bundle `(i, y, −)`, whose partners
  lie in two skeleton keys, so H3_c (ii) fails (`Fixtures.not_h3c_a2Refined`). The two rays' keys
  in the source, two positions of one star, become one key: no correspondence keeps the end labels
  apart (`RelationalCorrespondence.endLabel`), which is the skeleton-preserving bijection that RIT
  asks, and the repaired η-ref's `NewSplit.keys`.
- `Fixtures.not_psh_a3Star` (A3): the ill-sorted `σ = [+i(u), −y(u)]` fails every test, since `u` is
  at a case-typed and at an R00 position (`Fixtures.not_typed_a3Star`). Its refinement is typed and
  passes `[−i(â)] ⊎ [+y(q)]` (VH), so `≃_c` needs `Φ` typed: the repaired η-ref's hypothesis
  `Typed S L Φ`, and RIT's typing, through the sorted ground instances (`StarGround`), of which the
  ill-sorted star has none.

**What is not proved here.** The positive halves of the fixtures: that `σ` passes `T` in A1 and A2,
and that A3's refinement passes its test. `CaseTyped.TreeCalibration` proves them through F3's
tree lemma (each skeleton is a tree), and with them the fixtures `Fixtures.fixtureA1`, `fixtureA2`
and `fixtureA3` (`Fixtures.fixtureA1_holds` and its twins); `fixtureA1b`, which is negative only,
is proved here.

**Choices made here.** None: these are proofs about the definitions of `CaseTyped.Targets`,
unchanged.

**Axioms.** No `Classical.choice`.

**Ledger** (plan §4). Scope: base. Calibration: every declaration here, on S0.H3c (A1, A1b, A2) and
S0.universe (A3), as the fixtures' rows. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.Targets`, for the fixtures and their constellations, and through it
`payload_of_rayTyped` (`CaseTyped.Constellations`). This module imported `CaseTyped.Grounding` for
that lemma alone until the layering follow-up after D4 moved it to the owner of `RayTyped` (the
review of #481, §4). The proofs use nothing of `CaseTyped.RelationalInvariance`, whose hypotheses
they calibrate, and that foundation module imports neither `Targets` nor this module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace Fixtures

/-- **`d1 = (0, [])` and `d2 = (1, [])` are distinct sites** (calibration; ledger S0.interface). -/
theorem rootSite_zero_ne_one : rootSite 0 ≠ rootSite 1 := by decide

/-- **A pair with a malformed member split fails every test** (calibration; ledger S0.H3c). -/
theorem not_psh_of_not_splits {S : SortSignature} {L : Location S}
    {M T : RawConstellation signature} (h : ¬ SplitsWellShaped L M) : ¬ PSh L M T :=
  fun hp => h hp.1.core.h3c.splitsMember

/-- **A1's and A1b's shape**: a two-star member whose stars both hold `+` rays at `d1` and at `d2`,
both case-typed, has a star that is an alternative of two splits (calibration; ledger S0.H3c). -/
theorem not_splitsWellShaped_two_splits {M : RawConstellation signature}
    (h₀₀ : ∃ t, M.rayRef 0 0 = some (plusRay (rootSite 0) t))
    (h₀₁ : ∃ t, M.rayRef 0 1 = some (plusRay (rootSite 1) t))
    (h₁₀ : ∃ t, M.rayRef 1 0 = some (plusRay (rootSite 0) t))
    (h₁₁ : ∃ t, M.rayRef 1 1 = some (plusRay (rootSite 1) t)) :
    ¬ SplitsWellShaped (locIO sortB sortB : Location b4Signature) M := by
  intro h
  have ct : ∀ ℓ, ℓ = rootSite 0 ∨ ℓ = rootSite 1 →
      (locIO sortB sortB : Location b4Signature).IsCaseTyped ℓ := by
    rintro ℓ (rfl | rfl)
    · exact ⟨sortB, .inl rfl, rfl⟩
    · exact ⟨sortB, .inr rfl, rfl⟩
  have a₀ : IsAlternative (locIO sortB sortB) M 0 (rootSite 0) :=
    ⟨ct _ (.inl rfl), let ⟨t, ht⟩ := h₀₀; ⟨0, t, ht⟩, 1, by decide,
      let ⟨t, ht⟩ := h₁₀; ⟨0, t, ht⟩⟩
  have a₁ : IsAlternative (locIO sortB sortB) M 0 (rootSite 1) :=
    ⟨ct _ (.inr rfl), let ⟨t, ht⟩ := h₀₁; ⟨1, t, ht⟩, 1, by decide,
      let ⟨t, ht⟩ := h₁₁; ⟨1, t, ht⟩⟩
  exact rootSite_zero_ne_one (h.oneSplit 0 _ _ a₀ a₁)

/-- **A1's refinement has a star that is an alternative of two splits** (calibration; ledger
S0.H3c; VH report l. 62: "each copy is an alternative of two splits"). -/
theorem not_splitsWellShaped_a1Refined :
    ¬ SplitsWellShaped (locIO sortB sortB : Location b4Signature) a1Refined :=
  not_splitsWellShaped_two_splits ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩

/-- **A1: the refinement fails `T`** (calibration; ledger S0.H3c; VH report ll. 60–62), the second
half of `fixtureA1`. RIT's target-universe hypothesis and `NewSplit.onlyGuard` are what it breaks.
-/
theorem not_psh_a1Refined :
    ¬ PSh (locIO sortB sortB : Location b4Signature) a1Refined a1Test :=
  not_psh_of_not_splits not_splitsWellShaped_a1Refined

/-- **A1b: the refinement fails every test** (calibration; ledger S0.H3c; VH report l. 63):
`fixtureA1b`, proved. Its stars hold `+` rays at `d1` and at `d2`, and its split at `d2` has the
unifiable guards `v` and `v`. -/
theorem fixtureA1b_holds : fixtureA1b := fun _ =>
  not_psh_of_not_splits (not_splitsWellShaped_two_splits ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩)

/-- **A2's refinement breaks H3_c's skeleton clause** (calibration; ledger S0.H3c; VH report
ll. 64–66: "both −y rays fall into one bundle (S, y, −). That bundle has two skeleton partners"). -/
theorem not_h3c_a2Refined : ¬ H3c locBR00 a2Refined a2Test := by
  intro h
  have hct : locBR00.IsCaseTyped (rootSite 0) := ⟨sortB, .inl rfl, rfl⟩
  have hnct : ¬ locBR00.IsCaseTyped (rootSite 1) := by
    rintro ⟨τ, -, hτ⟩
    cases hτ
  have halt : AltIn locBR00 a2Refined a2Test 0 (rootSite 0) :=
    .inl ⟨rfl, hct, ⟨0, _, rfl⟩, 1, by decide, ⟨0, _, rfl⟩⟩
  -- the test's `+y` stars are no alternatives: `y` is an R00 site
  have noAlt : ∀ k, (∀ p t ℓ, (pairUnion a2Refined a2Test).rayRef k p =
      some (plusRay ℓ t) → ℓ = rootSite 1) → k % 2 = 1 →
        ¬ ∃ d, AltIn locBR00 a2Refined a2Test k d := by
    rintro k hk hodd ⟨d, ⟨h0, -⟩ | ⟨-, hd, ⟨p, t, hp⟩, -⟩⟩
    · omega
    · have e : (pairUnion a2Refined a2Test).rayRef k p = a2Test.rayRef (k / 2) p := by
        unfold RawConstellation.rayRef pairUnion RawConstellation.disjointUnion
        rw [ite_eq_right (by omega)]
      have := hk p t d (e.trans hp)
      subst this
      exact hnct hd
  have hk3 : SkelOf locBR00 a2Refined a2Test 3 0 (.ray 3 0) := by
    refine .inr ⟨noAlt 3 (fun p t ℓ hp => ?_) rfl, rfl⟩
    match p, hp with
    | 0, hp =>
      obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hp).symm
      rfl
  have hk5 : SkelOf locBR00 a2Refined a2Test 5 0 (.ray 5 0) := by
    refine .inr ⟨noAlt 5 (fun p t ℓ hp => ?_) rfl, rfl⟩
    match p, hp with
    | 0, hp =>
      obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hp).symm
      rfl
  have unl : LocalisedStellar.Unifiable lTerm lTerm := ⟨fun x => .var x, fun x => .var x, rfl⟩
  have unr : LocalisedStellar.Unifiable rTerm rTerm := ⟨fun x => .var x, fun x => .var x, rfl⟩
  have pl : PlainTerm lTerm := plainTerm_branchTerm _
  have pr : PlainTerm rTerm := plainTerm_branchTerm _
  have := h.skeleton 0 1 0 2 3 0 5 0 (.bundle false (rootSite 0) (rootSite 1) false) (.ray 3 0)
    (.ray 5 0) (.inl ⟨_, halt, false, rootSite 1, lTerm, rfl, rfl⟩)
    (.inl ⟨_, halt, false, rootSite 1, rTerm, rfl, rfl⟩)
    ⟨_, _, rfl, rfl, false, rootSite 1, lTerm, lTerm, rfl, rfl, pl, pl, .inr unl⟩
    ⟨_, _, rfl, rfl, false, rootSite 1, rTerm, rTerm, rfl, rfl, pr, pr, .inr unr⟩ hk3 hk5
  injection this with h₁
  omega

/-- **A2: the refinement fails `T`** (calibration; ledger S0.H3c; VH report ll. 64–66), the second
half of `fixtureA2`. It breaks the skeleton-preserving bijection (two keys become one) and
`NewSplit.keys`. -/
theorem not_psh_a2Refined : ¬ PSh locBR00 a2Refined a2Test :=
  fun h => not_h3c_a2Refined h.1.core.h3c

/-- **A3's star is ill-sorted** (calibration; ledger S0.universe; VH report ll. 67–70): its variable
sits at the case-typed `i` and at the R00 site `y`, which no sort context allows. -/
theorem not_typed_a3Star : ¬ Typed b4Signature locBR00 a3Star := by
  intro h
  obtain ⟨Γ, hΓ⟩ := h 0 _ rfl
  have h₀ := hΓ ⟨0, by decide⟩
  have h₁ := hΓ ⟨1, by decide⟩
  change RayTyped b4Signature locBR00 Γ (plusRay (rootSite 0) X) at h₀
  change RayTyped b4Signature locBR00 Γ (minusRay (rootSite 1) X) at h₁
  rcases payload_of_rayTyped h₀ with ⟨τ, -, hX⟩ | ⟨hn, -⟩
  · obtain ⟨hs, -⟩ := InTWith.inv_var hX
    rcases payload_of_rayTyped h₁ with ⟨τ', hτ', -⟩ | ⟨-, hR⟩
    · cases hτ'
    · rw [hR.2.1 0 rfl] at hs
      cases hs
  · cases hn

/-- **A3: the ill-sorted star fails every test** (calibration; ledger S0.universe; VH report
ll. 67–70), the first half of `fixtureA3`. It breaks the repaired η-ref's `Typed S L Φ` and, through
the sorted ground instances, RIT's typing. -/
theorem not_psh_a3Star (T : RawConstellation signature) : ¬ PSh locBR00 a3Star T :=
  fun h => not_typed_a3Star h.1.core.member.1

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
