import Experiments.CaseTyped.Naturals.Constructors
import Experiments.CaseTyped.Exactness

/-!
# R_c⁺ with N: IF's IC5 in Terui's form, the closed points of a biorthogonal

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the target `teruiClosedPoints`, IF's IC5 in
Terui's form at every type of `M_c^N`, one of P3's "base at N, by instance" targets (the review of
#506, issuecomment-7339544419: "generalized grounding/IC").

**What it proves.**
- *Theorem 2's formula at one term* (`theorem2Formula_at_of_complement`): over any signature with
  inhabited bases, a point `[−o(t)]` is a member of `X^⊥⊥` iff `⟦t⟧` contains some `⟦x⟧` and lies in
  their union, as soon as the complement of `⟦t⟧` alone is empty or realisable. The base's
  `theorem2Formula_of_complements` asks it of every term of the sort, though its proof reads it at
  the tested term only. P3's first proof wave restated that proof here with the hypothesis at the
  one term; after the review of #509 (issuecomment-7342955052, item 6 (ii)), the base states it so
  itself, in `CaseTyped.Exactness`, under the same name, and this one is its alias.
- *The complement of a closed value is empty or realisable* (`complement_of_isValue`), over a finite
  signature with inhabited bases, at every sort, `N × N` included: a closed term repeats no
  variable. The base's `complements_of_not_repeatsInfiniteVar` asks for no repeated variable of an
  infinite sort in every term of the sort, which fails at `N × N`; its form at one term,
  `complement_at_of_not_repeatsInfiniteVar` in `CaseTyped.Exactness`, reads it at the tested term
  only, and at a closed value it is vacuous. This is that instance.
- *IF's IC5, Terui's form, at N* (`teruiClosedPoints_holds`): a closed value is in `X^⊥⊥` iff some
  point of `X` has it as its only instance, at every type of `M_c^N` and for every set of points.

**Source contract.** IF report ll. 97–98 and §1.9, ll. 402–403: "For every set X of numerals,
finite or infinite, ClosedPts(X^⊥⊥) = X … More generally, ClosedPts(X^⊥⊥) = ClosedPts(X), up to
≃_c, for every set of points of every sort, N × N included. Closed terms are linear, so the
complement of {c} is realisable"; VIF report l. 37 and l. 214; IF report §1.3, ll. 168–181 (IC7's
two directions, whose proofs the base states at one term). Read-only in the Gate 0 notes
(reports/IF-final-report.md, reports/VIF-final-report.md).

**What is not claimed.** Theorem 2's formula for every term at `N × N`, which fails
(`notExactNatPair`, proved in `CaseTyped.Naturals.Exactness`). The base's statements, which are
unchanged.

**Choices made here.** None beyond the target's: "up to `≃_c`" is read by instance sets. The names
of P3's first proof wave are kept: `theorem2Formula_at_of_complement` as the alias of the base's,
`complement_of_isValue` as the instance of the base's form at one term. Since P3's second proof
wave (the review of #518, item 5 (i)) the target's proof calls the base's canonical form,
`CaseTyped.theorem2Formula_at_of_complement`; the alias is a compatibility wrapper with no caller
in the naturals modules.

**Choice.** `theorem2Formula_at_of_complement`, `complement_of_isValue` and
`teruiClosedPoints_holds` use `Classical.choice`, as the base's exactness proofs do (a chosen value
of each sort, `Classical.byContradiction`, the classical sort oracle through
`unifiable_iff_exists_instanceSet_of_bases`).

**Ledger** (plan §4). Scope: naturals. Generated here: `teruiClosedPoints_holds` (G3.IC, given
S0.* and S3.N). Support, proved: `theorem2Formula_at_of_complement` and `complement_of_isValue`
(G3.exact, given S0.*), the alias and the closed-value instance of the base's pointwise IC7
lemmas.

**Imports.** `CaseTyped.Naturals.Constructors`, for N's values and closed substitutions
(`natValueSubst`, `closedSorted_natValueSubst`); `CaseTyped.Exactness`, for IC7's two proofs at one
term (`theorem2Formula_at_of_complement`, `complement_at_of_not_repeatsInfiniteVar`) and the
instances of a term at inhabited bases (`exists_instanceSet`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

section Pointwise

variable {S : SortSignature} {τ : CaseSort S.Base}

/-- **Theorem 2's formula at one term, from its complement** (support; ledger G3.exact, given S0.*;
IF report §1.3, l. 176): the alias of the base's `theorem2Formula_at_of_complement`, in
`CaseTyped.Exactness`, `theorem2Formula_of_complements` with (ii) at the tested term only, which is
all its proof reads. -/
theorem theorem2Formula_at_of_complement (hB : BasesInhabited S) (o : StableSite)
    (X : SortCtx S → Term signature → Prop) (hX : ∀ Γ x, X Γ x → InT S Γ τ x)
    {Γ : SortCtx S} {t : Term signature} (ht : InT S Γ τ t)
    (hc : ComplementEmptyOrRealisable S Γ τ t) :
    membersOf (Location.single o τ) (testsOf (Location.single o τ) (pointsOf o X)) (point o t) ↔
      (∃ Γ' x, X Γ' x ∧ ∀ v, InstanceSet S Γ' x v → InstanceSet S Γ t v) ∧
        ∀ v, InstanceSet S Γ t v → ∃ Γ' x, X Γ' x ∧ InstanceSet S Γ' x v :=
  CaseTyped.theorem2Formula_at_of_complement hB o X hX ht hc

/-- **The complement of a closed value is empty or realisable** (support; ledger G3.exact, given
S0.*; IF report l. 403, "Closed terms are linear, so the complement of {c} is realisable"): over a
finite signature with inhabited bases, at every sort. The base's
`complement_at_of_not_repeatsInfiniteVar` at the closed value under the empty sort context, where no
term repeats a sorted variable. -/
theorem complement_of_isValue (hB : BasesInhabited S) (hfc : FiniteCtors S) {v : Term signature}
    (hv : IsValue S τ v) : ComplementEmptyOrRealisable S (fun _ => none) τ v :=
  complement_at_of_not_repeatsInfiniteVar hB hfc (isValue_iff_inT_none.mp hv)
    fun h => Exists.elim h fun _ h => Exists.elim h fun _ h => Option.some_ne_none _ h.1.symm

end Pointwise

/-! ## At N -/

/-- **A closed value's instance set is itself, under any sort context of N's signature** (support;
ledger S0.pres): a closed sorted substitution exists (`natValueSubst`) and fixes it. -/
theorem instanceSet_isValue_iff {Γ : SortCtx natSignature} {τ : CaseSort natSignature.Base}
    {v w : Term signature} (hv : IsValue natSignature τ v) :
    InstanceSet natSignature Γ v w ↔ w = v := by
  have hg : Term.Ground v := ground_of_isValue hv
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact Term.subst_of_ground hg θ
  · rintro rfl
    exact ⟨natValueSubst Γ, closedSorted_natValueSubst Γ, Term.subst_of_ground hg _⟩

/-- **`teruiClosedPoints`, proved** (generated; ledger G3.IC, given S0.* and S3.N; IF report ll.
97–98, ll. 402–403; VIF report l. 37): at every type of `M_c^N`, Theorem 2's formula at the closed
point, whose complement is realisable (`complement_of_isValue`), says that `⟦v⟧ = {v}` contains some
`⟦x⟧`, nonempty, and lies in their union: some point of `X` has `v` as its only instance. -/
theorem teruiClosedPoints_holds : teruiClosedPoints := by
  intro τ o X hX Γ v hv
  have hvΓ : InT natSignature Γ τ v := InTWith.mono (fun _ _ h => h.elim) hv
  have hc₀ := complement_of_isValue basesInhabited_nat finiteCtors_nat hv
  have hsame : ∀ w, InstanceSet natSignature Γ v w ↔
      InstanceSet natSignature (fun _ => none) v w := fun w =>
    (instanceSet_isValue_iff hv).trans (instanceSet_isValue_iff hv).symm
  have hc : ComplementEmptyOrRealisable natSignature Γ τ v := by
    rcases hc₀ with hall | ⟨G, hG, hws, hdisj, hGiff⟩
    · exact .inl fun w hw => (hsame w).mpr (hall w hw)
    · exact .inr ⟨G, hG, hws, hdisj, fun w =>
        (and_congr Iff.rfl (not_congr (hsame w))).trans (hGiff w)⟩
  have hformula := CaseTyped.theorem2Formula_at_of_complement basesInhabited_nat o X hX hvΓ hc
  constructor
  · rintro ⟨-, hmem⟩
    obtain ⟨⟨Γ', x, hx, hsub⟩, -⟩ := hformula.mp hmem
    refine ⟨Γ', x, hx, fun w => ⟨fun hw => (instanceSet_isValue_iff hv).mp (hsub w hw), ?_⟩⟩
    rintro rfl
    obtain ⟨u, hu⟩ := exists_instanceSet basesInhabited_nat Γ' x
    have hu' := (instanceSet_isValue_iff hv).mp (hsub u hu)
    exact hu' ▸ hu
  · rintro ⟨Γ', x, hx, hxv⟩
    refine ⟨hvΓ, hformula.mpr ⟨⟨Γ', x, hx, fun w hw => (instanceSet_isValue_iff hv).mpr
      ((hxv w).mp hw)⟩, fun w hw => ⟨Γ', x, hx, (hxv w).mpr ((instanceSet_isValue_iff hv).mp hw)⟩⟩⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
