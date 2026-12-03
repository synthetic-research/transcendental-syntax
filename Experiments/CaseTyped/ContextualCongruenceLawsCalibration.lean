import Experiments.CaseTyped.ContextualCongruenceLaws

/-!
# R_c⁺: the contextual congruence of per-star arrows, the laws' calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration that the review of #526 asks
for after the contextual congruence track, beside its follow-ups
(`CaseTyped.ContextualCongruenceLaws`): fixtures on named constellations, each a theorem here,
proved from that module and from the track's (`CaseTyped.ContextualCongruenceProofs`). A fixture
about composites states what holds of every selected execution apart from the existence of one.
Nothing imports this module.

**What it proves.**
- *The track's third fixture, as an instance of the masked-branch lemma*
  (`calContainedBranch_masked`; the review's item 8): at `2 → 1`, `(R, R, T)` and `(R, R)`, `R`
  the generic star and `T` the star at `l`, are per-star arrows with the same capped hitting
  function and are context-equivalent, by `contextEquiv_of_maskedBranch`: every pair of `T` is a
  pair of each `R`.

**Source contract.**
- The review of #526 (review 6164129859), quoted in each docstring. Item 8: "Add a general
  masked-branch lemma (T relation contained in two distinct existing stars), and explicit unit
  0/1/2 and nonempty incompatible selected-join calibration if desired."
- The brief of this step (porter C1B, wave 6 of #58's C3 programme): the fixtures and their
  wording.
- The statement of the track's third fixture, `Fixtures.fixtureContainedBranch`
  (`CaseTyped.ContextualCongruence`).

**What is not claimed.**
- Anything beyond these instances. No identity type, quotient type, higher structure or category,
  and nothing about univalence.
- Anything with pairing in the contexts.
- A new pole, observation or execution; no existing statement changes.

**Choices made here.**
- *The fixtures are theorems of this module*, on constellations that it writes out, with no
  statement module between: the review asks for calibrations of theorems already stated.
- *The third fixture's constellations* are those of `Fixtures.fixtureContainedBranch`, and the
  theorem states that fixture's first four clauses, in its orientation.

**Choice.** `calContainedBranch_masked` uses `Classical.choice`, through
`contextEquiv_of_maskedBranch`; `starRelates_genericStar_iff` and `perStarArrow_constSplit` use
`propext` and `Quot.sound` at most.

**Ledger** (plan §4). Scope: base. Supplied here: nothing. Generated here: nothing.
Calibration, proved: `calContainedBranch_masked` (G1.comp, given S0.* and S1.wire). Support,
proved: `starRelates_genericStar_iff` and `perStarArrow_constSplit` (S0.sequent).

**Imports.** `CaseTyped.ContextualCongruenceLaws`, for the masked-branch lemma and the track's
follow-ups; through it `CaseTyped.ContextualCongruenceProofs` (`perStarArrow_groundSplit`,
`starRelates_groundSplit_iff`, `StarRelates.isValue`) and `CaseTyped.Exactness`
(`inT_genericPoint`, `genericCtx`).
It is a calibration module: it imports no other calibration module, and no module imports it.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Generic stars with a closed output -/

section GenericStars

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {dom : List (Term signature)} {d : Term signature}

/-- **A generic star with a closed output relates every value of its input sort to that output**
(support; ledger S0.sequent): in a split of typed patterns, the star at `k` whose guard is the
variable `X` and whose output `u X` is a closed value of `B` relates `x` to `z` iff `x` is a value
of `A` and `z = u X` (`starRelates_groundSplit_iff`, the variable sorted at `A` by the generic
point's context). At any generated types. -/
theorem starRelates_genericStar_iff (ha : κ a = some A) (hb : κ b = some B)
    {u : Term signature → Term signature} {k : Nat} (hk : dom[k]? = some X)
    (hd : IsValue genSignature B (u X)) (x z : Term signature) :
    StarRelates κ a b (groundSplit dom u) k x z ↔ IsValue genSignature A x ∧ z = u X := by
  rw [starRelates_groundSplit_iff ha hb hk (inT_genericPoint (sortInhabited_gen A))
    (InTWith.mono (fun _ _ h => h.elim) hd)]
  constructor
  · rintro ⟨σ, hσ, rfl, rfl⟩
    exact ⟨hσ 0 A (ite_eq_left rfl),
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) σ⟩
  · rintro ⟨hx, rfl⟩
    refine ⟨fun n => if n = 0 then x else .var n, fun n s hn => ?_, ite_eq_left rfl,
      LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hd) _⟩
    have hn' : (if n = 0 then some A else none) = some s := hn
    by_cases h0 : n = 0
    · rw [ite_eq_left h0] at hn'
      cases hn'
      show IsValue genSignature A (if n = 0 then x else .var n)
      rw [ite_eq_left h0]
      exact hx
    · rw [ite_eq_right h0] at hn'
      cases hn'

/-- **A split of generic and closed guards with one closed output is a per-star arrow** (support;
ledger S0.sequent): each guard the variable `X` or a closed value of `A`, and every output the one
closed value `d` of `B` (`perStarArrow_groundSplit`). Whatever the number of its stars, and with
guards that may repeat or overlap. -/
theorem perStarArrow_constSplit (ha : κ a = some A) (hb : κ b = some B)
    (hdom : ∀ c ∈ dom, c = X ∨ IsValue genSignature A c) (hd : IsValue genSignature B d) :
    PerStarArrow κ a b (groundSplit dom fun _ => d) :=
  perStarArrow_groundSplit ha hb fun c hc => by
    rcases hdom c hc with rfl | hv
    · exact ⟨genericCtx A, inT_genericPoint (sortInhabited_gen A),
        InTWith.mono (fun _ _ h => h.elim) hd⟩
    · exact ⟨fun _ => none, isValue_iff_inT_none.mp hv, isValue_iff_inT_none.mp hd⟩

private theorem mem_twoGeneric : ∀ c ∈ [X, X], c = X := fun c hc => by
  rcases List.mem_cons.mp hc with h | h
  · exact h
  · exact List.mem_singleton.mp h

end GenericStars

/-! ## The track's third fixture, as an instance of the masked-branch lemma -/

section MaskedBranch

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}

/-- **The track's third fixture, as an instance of the masked-branch lemma** (calibration; ledger
G1.comp, given S0.* and S1.wire; the review of #526, item 8: "contained branch (R,R,T) vs (R,R)
same hitting despite different guard sets and actual branch support … Add a general masked-branch
lemma"; the brief of this step: "The third fixture of #526 becomes its instance"): at `2 → 1`,
with `R = [+i(w), −o(⋆)]` the generic star and `T = [+i(l), −o(⋆)]`, the constellations `(R, R, T)`
and `(R, R)` are per-star arrows with the same capped hitting function, and are
context-equivalent: the first four clauses of `Fixtures.fixtureContainedBranch`, from
`contextEquiv_of_maskedBranch`. `(R, R, T)` is `(R, R)` with `T` at the index `2`, and every pair
that `T` relates is a value of `2` with `⋆`, which each of the two stars `R` relates
(`starRelates_genericStar_iff`). The fixture's other clauses, that `T` is a star of the first only
and that the guards differ, are `Fixtures.fixtureContainedBranch_holds`'s. For every selected
execution of each side; that composites exist is `contextCompositesExist_holds`, under `HMGU`
where both factors have a star. -/
theorem calContainedBranch_masked (ha : κ a = some Fixtures.two) (hb : κ b = some .one) :
    PerStarArrow κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm) ∧
      PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) ∧
      SameHitting κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm)
        (groundSplit [X, X] fun _ => unitTerm) ∧
      ContextEquiv κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm)
        (groundSplit [X, X] fun _ => unitTerm) := by
  have hv : IsValue genSignature .one unitTerm := InTWith.unit
  have h2 : PerStarArrow κ a b (groundSplit [X, X] fun _ => unitTerm) :=
    perStarArrow_constSplit ha hb (fun c hc => .inl (mem_twoGeneric c hc)) hv
  have h3 : PerStarArrow κ a b (groundSplit [X, X, inlTerm unitTerm] fun _ => unitTerm) :=
    perStarArrow_constSplit ha hb (fun c hc => by
      rcases List.mem_cons.mp hc with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with h | h
        · exact .inl h
        · rw [List.mem_singleton.mp h]
          exact .inr (.inl .unit)) hv
  obtain ⟨-, h₂, h₃⟩ := contextEquiv_of_maskedBranch ha hb h2 h3
    (t := groundStar (inlTerm unitTerm) unitTerm) (n := 2) (k₁ := 0) (k₂ := 1) rfl
    (fun m => by
      match m with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | m + 3 => rfl)
    (by decide) fun x z h => by
      obtain ⟨hx, hz⟩ := h.isValue ha hb h3.shape
      rw [eq_unitTerm_of_isValue_one hz]
      exact ⟨(starRelates_genericStar_iff ha hb (u := fun _ => unitTerm) rfl hv x unitTerm).mpr
          ⟨hx, rfl⟩,
        (starRelates_genericStar_iff ha hb (u := fun _ => unitTerm) rfl hv x unitTerm).mpr
          ⟨hx, rfl⟩⟩
  exact ⟨h3, h2, h₃.symm, h₂⟩

end MaskedBranch

end TranscendentalSyntax.MLL.CaseTyped
